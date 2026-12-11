/-
WASM Compiler: compiles Clean witness-generation IR to WASM modules
with full snarkjs Circom 2 ABI compatibility.

Produces a typed WASM AST (Ast.lean) and emits a binary WASM module
(Binary.lean). Supports single-word (primes ≤ 2^32, so products fit in
an i64 before modular reduction) and multi-word (BN254 / BLS12-381 / arbitrary
prime) field arithmetic using CIOS Montgomery reduction with 64-bit limbs
(operands and results in Montgomery form).

Memory-backed lowering (modeled after Circom's WASM witness generator):
- All circuit signals (constant 1, outputs, public inputs, private inputs,
  remaining witnesses, intermediates) live in WASM linear memory, not WASM locals.
- Per-op let-steps live in a reusable linear-memory frame (`stepBase`).
- Every compute / intermediate function uses a small, constant number of WASM
  locals (`2 * numWords + 3`, e.g. 11 locals for BN254/BLS12-381) and 0 params,
  staying well below WASM's 50,000-locals-per-function and V8's 1,000-parameter limits.
- Large circuits are automatically chunked across helper functions (`$compute_0`,
  `$compute_1`, ..., `$computeIntermediates_0`, ...) so individual function bodies stay
  compact for fast V8/WASM compilation.
- During witness computation, signal memory holds Montgomery-form values (for
  `numWords > 1`) so variable reads/writes and intermediate linear combinations
  require zero per-access Montgomery conversions; two compact loops convert inputs
  into Montgomery form once at entry and all signals back to normal form once at exit.

All compilation entry points return `Except String _`: inputs the
compiler does not support produce an error with a reason.
-/
module

public import Clean.Circuit.WitnessIR
public import Clean.Circuit.Expression
public import Clean.Circuit.Operations
public import Clean.Backends.Circom.Ast
public import Clean.Backends.Circom.Binary
import Std.Data.HashMap
public import Std.Data.HashSet

open Clean

public section

namespace Backends.Circom

open Ast (ValType Instr Func Module BinOp UnOp RelOp)

variable {F : Type} [FiniteField F]

/-! ## Named constants -/

-- Memory / signal layout
@[expose] def srwmBaseAddress  : ℕ := 4   -- offset past 4-byte computed flag
@[expose] def bytesPerI32      : ℕ := 4   -- 32-bit word width in bytes
@[expose] def bytesPerI64      : ℕ := 8   -- 64-bit word width in bytes
private def alignmentI32     : ℕ := 2   -- i32 alignment exponent (2^2 = 4)
private def alignmentI64     : ℕ := 3   -- i64 alignment exponent (2^3 = 8)
private def wasmPageSize     : ℕ := 65536
private def wasmPageMask     : ℕ := 65535
private def wasmMaxMemBytes  : ℕ := 2^32
private def computedFlagAddr : ℕ := 0   -- byte 0 = "witness computed" flag
private def computedFlagSet  : ℕ := 1
private def constSignalValue : ℕ := 1   -- signal 0 (the constant 1)

-- Multi-word arithmetic layout
@[expose] def i32PerLimb        : ℕ := 2  -- 32-bit words per 64-bit limb
private def accumScratchSlots : ℕ := 4  -- lo, hi, carry, sum in genSchoolbookAccum
@[expose] def minMultiWordWords : ℕ := 2  -- numWords minimum when the prime needs multi-word

-- Limb / word arithmetic
@[expose] def limbBits         : ℕ := 64
private def limbModulus      : ℕ := 2^64
private def low32Mask        : ℕ := 0xFFFFFFFF
private def hiWordShift      : ℕ := 32

-- Validation
@[expose] def singleWordPrimeMax : ℕ := 2^32

-- snarkjs ABI
private def snarkjsProtocolVersion : ℕ := 2
private def snarkjsMinorVersion    : ℕ := 0
private def snarkjsPatchVersion    : ℕ := 0

-- Chunking threshold (instructions per helper function). Keeps every WASM
-- function well below V8/engine size limits and fast to JIT-compile.
private def chunkInstrLimit : ℕ := 8192

-- Fixed WASM locals in every compute chunk function:
--   0 .. 2*nw - 1 : shared expression scratch (`i64`)
--   2*nw          : `listGet` runtime index (`i64`)
--   2*nw + 1      : `mapRange` loop index (`i64`)
--   2*nw + 2      : `mapRange` output byte pointer (`i32`)
private def scratchBaseLocal : ℕ := 0
private def listGetIdxLocal (nw : ℕ) : ℕ := 2 * nw
private def loopIdxLocal (nw : ℕ) : ℕ := 2 * nw + 1
private def outAddrLocal (nw : ℕ) : ℕ := 2 * nw + 2

private def computeChunkLocals (nw : ℕ) : List (String × ValType) :=
  ((List.range (2 * nw)).map fun i => (s!"$s{i}", ValType.i64))
  ++ [("$lg_idx", .i64), ("$loop_idx", .i64), ("$out_addr", .i32)]

-- getInputSignalSize returns -1 (0xFFFFFFFF) for unknown input names.
private def signalNotFound : ℕ := 2^32 - 1

/-- Number of 64-bit words in the snarkjs / r1csfile external ABI encoding of
    `fieldPrime`: `⌈bitLength(fieldPrime) / 64⌉` (at least 1).
    Decoupled from internal `numWords` so 33–64-bit primes (which use 2 internal
    Montgomery limbs) and custom `numWords` overrides match `snarkjs`'s fixed
    `n8 = 8 * abiNumWords fieldPrime`. -/
def abiNumWords (fieldPrime : ℕ) : ℕ :=
  let primeBits := Nat.log2 fieldPrime + 1
  max 1 ((primeBits + limbBits - 1) / limbBits)

/-- Minimum number of 64-bit limbs needed for prime `p`:
    - `1` when `p ≤ 2^32` (single-word fast path, since `(p - 1)^2 < 2^64`),
    - `max 2 ⌈bitLength(p) / 64⌉` otherwise (multi-word Montgomery path). -/
def defaultNumWords (p : ℕ) : ℕ :=
  if p ≤ singleWordPrimeMax then 1
  else
    let primeBits := Nat.log2 p + 1
    max minMultiWordWords ((primeBits + limbBits - 1) / limbBits)

/-! ## Instruction builders -/

structure CodeBuilder where
  instrs : List Instr := []
deriving Inhabited

def CodeBuilder.push (i : Instr) (cb : CodeBuilder) : CodeBuilder :=
  { cb with instrs := i :: cb.instrs }

@[expose] def CodeBuilder.pushList (is : List Instr) (cb : CodeBuilder) : CodeBuilder :=
  { cb with instrs := is.reverse ++ cb.instrs }

@[expose] def CodeBuilder.build (cb : CodeBuilder) : List Instr :=
  cb.instrs.reverse

/-- Accumulates instruction blocks across bounded-size chunks so large circuits
    split cleanly into multiple helper functions (each with empty stack at
    boundaries and constant local count). -/
structure ChunkBuilder where
  chunks : List (List Instr) := []
  cur : CodeBuilder := {}
  curLen : ℕ := 0
deriving Inhabited

def ChunkBuilder.flush (b : ChunkBuilder) : ChunkBuilder :=
  if b.curLen = 0 then b
  else { chunks := b.cur.build :: b.chunks, cur := {}, curLen := 0 }

def ChunkBuilder.addBlock (is : List Instr) (b : ChunkBuilder) : ChunkBuilder :=
  let len := is.length
  if len = 0 then b
  else if b.curLen > 0 ∧ b.curLen + len > chunkInstrLimit then
    let b' := b.flush
    { b' with cur := b'.cur.pushList is, curLen := len }
  else
    { b with cur := b.cur.pushList is, curLen := b.curLen + len }

def ChunkBuilder.finish (b : ChunkBuilder) : List (List Instr) :=
  (b.flush).chunks.reverse

/-! ## Concise AST constructors -/

-- i64 operations
def i64.const (n : ℕ) : Instr := .const .i64 n
def i64.add : Instr := .binop .i64 .add
def i64.sub : Instr := .binop .i64 .sub
def i64.mul : Instr := .binop .i64 .mul
def i64.rem_u : Instr := .binop .i64 .rem_u
def i64.and : Instr := .binop .i64 .and
def i64.or : Instr := .binop .i64 .or
def i64.shl : Instr := .binop .i64 .shl
def i64.shr_u : Instr := .binop .i64 .shr_u
def i64.lt_u : Instr := .relop .i64 .lt_u
def i64.gt_u : Instr := .relop .i64 .gt_u
def i64.ge_u : Instr := .relop .i64 .ge_u
def i64.eq : Instr := .relop .i64 .eq
def i64.eqz : Instr := .relop .i64 .eqz
def i64.extend_i32_u : Instr := .unop .i64 .extend_i32_u

-- i32 operations
def i32.const (n : ℕ) : Instr := .const .i32 n
def i32.load (off : ℕ := 0) : Instr := .memLoad .i32 off alignmentI32
def i32.store (off : ℕ := 0) : Instr := .memStore .i32 off alignmentI32
def i32.wrap_i64 : Instr := .unop .i32 .wrap_i64
def i32.eqz : Instr := .relop .i32 .eqz
def i32.eq : Instr := .relop .i32 .eq
def i32.ge_u : Instr := .relop .i32 .ge_u
def i32.and : Instr := .binop .i32 .and

-- Local access (by index)
def local.get (idx : ℕ) : Instr := .localGet idx
def local.set (idx : ℕ) : Instr := .localSet idx
def local.tee (idx : ℕ) : Instr := .localTee idx

-- Control flow
def call (name : String) : Instr := .call name
def block (label : String) (body : List Instr) : Instr := .block label none body
def loop (label : String) (body : List Instr) : Instr := .loop label none body
def br (label : String) : Instr := .br label
def br_if (label : String) : Instr := .brIf label
def if_ (t : Option ValType) (thenB elseB : List Instr) : Instr := .ifElse "" t thenB elseB

/-! ## Single-word field arithmetic (numWords=1) -/

/-- Generate single-word field arithmetic functions. -/
def genSingleWordArith (p : ℕ) : List Func :=
  let pVal : ℕ := p
  let pm2 : ℕ := p - 2
  [
    { name := "$fadd"
      params := [("", .i64), ("", .i64)]
      results := [.i64]
      body := [local.get 0, local.get 1, i64.add,
               i64.const pVal, i64.rem_u] }
    ,
    { name := "$fmul"
      params := [("", .i64), ("", .i64)]
      results := [.i64]
      body := [local.get 0, local.get 1, i64.mul,
               i64.const pVal, i64.rem_u] }
    ,
    { name := "$fpow"
      params := [("", .i64), ("", .i64)]
      results := [.i64]
      locals := [("$r", .i64), ("$b", .i64), ("$e", .i64)]
      body := [i64.const 1, local.set 2,
               local.get 0, local.set 3,
               local.get 1, local.set 4,
               block "done" [
                 loop "loop" [
                   local.get 4, i64.eqz, br_if "done",
                   local.get 4, i64.const 1, i64.and,
                   i64.eqz,
                   .ifElse "" none [] [local.get 2, local.get 3, call "$fmul", local.set 2],
                   local.get 3, local.get 3, call "$fmul", local.set 3,
                   local.get 4, i64.const 1, i64.shr_u, local.set 4,
                   br "loop"
                 ]
               ],
               local.get 2] }
    ,
    { name := "$finv"
      params := [("", .i64)]
      results := [.i64]
      body :=
        if p = 2 then [local.get 0, i64.const 2, i64.rem_u]
        else [local.get 0, i64.const pm2, call "$fpow"] }
  ]

/-! ## Multi-word field arithmetic (numWords > 1) -/

/-- Split a Nat into numWords 64-bit limbs (little-endian). -/
def toLimbs (n numWords : ℕ) : List ℕ :=
  List.range numWords |>.map fun i => (n >>> (i * limbBits)) % limbModulus

/-- 64×64→128 multiplication helper.
    Locals: a_lo(2), a_hi(3), b_lo(4), b_hi(5), p00(6), p01(7), p10(8), p11(9), lo(10), hi(11), tmp(12) -/
def genMul64x64 : Func :=
  let _a := 0; let _b := 1; let a_lo := 2; let a_hi := 3; let b_lo := 4; let b_hi := 5
  let p00 := 6; let p01 := 7; let p10 := 8; let p11 := 9; let lo := 10; let hi := 11; let tmp := 12
  { name := "$mul64x64"
    params := [("$a", .i64), ("$b", .i64)]
    results := [.i64, .i64]
    locals := [("$a_lo", .i64), ("$a_hi", .i64), ("$b_lo", .i64), ("$b_hi", .i64),
               ("$p00", .i64), ("$p01", .i64), ("$p10", .i64), ("$p11", .i64),
               ("$lo", .i64), ("$hi", .i64), ("$tmp", .i64)]
    body :=
      [ local.get _a, i64.const low32Mask, i64.and, local.set a_lo,
        local.get _a, i64.const hiWordShift, i64.shr_u, local.set a_hi,
        local.get _b, i64.const low32Mask, i64.and, local.set b_lo,
        local.get _b, i64.const hiWordShift, i64.shr_u, local.set b_hi ]
      ++ [ local.get a_lo, local.get b_lo, i64.mul, local.set p00 ]
      ++ [ local.get a_lo, local.get b_hi, i64.mul, local.set p01 ]
      ++ [ local.get a_hi, local.get b_lo, i64.mul, local.set p10 ]
      ++ [ local.get a_hi, local.get b_hi, i64.mul, local.set p11 ]
      -- tmp = (p01<<32) + (p10<<32); detect overflow into hi
      ++ [ local.get p01, i64.const low32Mask, i64.and, i64.const hiWordShift, i64.shl,
           local.get p10, i64.const low32Mask, i64.and, i64.const hiWordShift, i64.shl,
           i64.add, local.tee tmp,
           local.get p01, i64.const low32Mask, i64.and, i64.const hiWordShift, i64.shl,
           i64.lt_u, i64.extend_i32_u, local.set hi ]
      -- lo = p00 + tmp; detect overflow and add it to hi
      ++ [ local.get p00, local.get tmp, i64.add, local.set lo,
           local.get lo, local.get p00, i64.lt_u, i64.extend_i32_u,
           local.get hi, i64.add, local.set hi ]
      -- Add high parts: hi += p11 + (p01>>32) + (p10>>32)
      ++ [ local.get hi, local.get p11, i64.add,
           local.get p01, i64.const hiWordShift, i64.shr_u, i64.add,
           local.get p10, i64.const hiWordShift, i64.shr_u, i64.add,
           local.set hi ]
      ++ [ local.get lo, local.get hi ]
  }

/-- c[k] += a[i]*b[j] with full carry propagation.
    scratchOff (default 0) sets the base for 4 working locals (lo, hi, carry, sum).
    When 0, uses 2*N..2*N+3. Use a non-zero offset to avoid conflicts
    when using genSchoolbook with different N values in the same function. -/
def genSchoolbookAccum (N i j srcAOff srcBOff destOff : ℕ) (scratchOff : ℕ := 0) : List Instr :=
  let base := if scratchOff = 0 then 2*N else scratchOff
  let k := i + j
  let aIdx := srcAOff + i
  let bIdx := srcBOff + j
  let loIdx := base
  let hiIdx := base + 1
  let carryIdx := base + 2
  let sumIdx := base + 3
  let dIdx (x : ℕ) : ℕ := destOff + x
  let dk := dIdx k
  let dk1 := dIdx (k+1)
  let body : List Instr :=
    [ local.get aIdx, local.get bIdx, call "$mul64x64", local.set hiIdx, local.set loIdx,
      local.get dk, local.get loIdx, i64.add, local.tee dk,
      local.get loIdx, i64.lt_u, i64.extend_i32_u, local.set carryIdx,
      local.get hiIdx, local.get carryIdx, i64.add, local.tee sumIdx,
      local.get hiIdx, i64.lt_u, i64.extend_i32_u, local.set carryIdx,
      local.get dk1, local.get sumIdx, i64.add, local.tee dk1,
      local.get sumIdx, i64.lt_u, i64.extend_i32_u,
      local.get carryIdx, i64.or, local.set carryIdx ]
  let propagate : List Instr :=
    (List.range ((2*N) - (k+2))) >>= fun d =>
      let idx := k + 2 + d
      [ local.get (dIdx idx), local.get carryIdx, i64.add, local.tee (dIdx idx),
        local.get carryIdx, i64.lt_u, i64.extend_i32_u, local.set carryIdx ]
  body ++ propagate

/-- Full schoolbook for two N-limb operands. scratchOff is forwarded to genSchoolbookAccum. -/
def genSchoolbook (N srcAOff srcBOff destOff : ℕ) (scratchOff : ℕ := 0) : List Instr :=
  (List.range N) >>= fun i =>
    (List.range N) >>= fun j =>
      genSchoolbookAccum N i j srcAOff srcBOff destOff scratchOff

/-- Push a Nat constant as nw i64 limbs (limb 0 deepest). -/
def pushCoeff (c numWords : ℕ) : List Instr :=
  (List.range numWords).map fun w => i64.const ((c >>> (w * limbBits)) % limbModulus)

/-- Montgomery constant n' = -p⁻¹ mod 2^64, computed via Newton iteration
    (x_{k+1} = x_k·(2 − p·x_k) mod 2^64, 6 iterations double precision to 2^64).
    Requires p odd (true for all field primes used here).
    Returns n' = -p⁻¹ mod 2^64 (i.e. 2^64 − p⁻¹, since p⁻¹ ≠ 0 for odd p). -/
def montNPrime (p : ℕ) : ℕ :=
  let m : ℕ := limbModulus
  let x1 := (1 * (2 - (p : ℤ) * 1)) % m
  let x2 := (x1 * (2 - (p : ℤ) * x1)) % m
  let x3 := (x2 * (2 - (p : ℤ) * x2)) % m
  let x4 := (x3 * (2 - (p : ℤ) * x3)) % m
  let x5 := (x4 * (2 - (p : ℤ) * x4)) % m
  let x6 := (x5 * (2 - (p : ℤ) * x5)) % m
  (m - Int.toNat (x6 % m)) % m

/-- Montgomery radix R = 2^(N*limbBits) mod p (the Montgomery form of 1). -/
def montR (p numWords : ℕ) : ℕ := (2^(numWords * limbBits)) % p

/-- R² mod p — the constant to convert a normal-form value to Montgomery form
    (montMul(x, R²) = x·R²·R⁻¹ = x·R). -/
def montR2 (p numWords : ℕ) : ℕ := (2^(2 * numWords * limbBits)) % p

/--
Generate multi-word modular multiplication AST Func using CIOS Montgomery
reduction with 64-bit limbs (HAC Algorithm 14.36, CIOS variant). Operands are
in Montgomery form (x·R mod p); the result is in Montgomery form.
Works for all odd primes `p < 2^(64 * numWords)` (including 254-bit BN254 and
255-bit BLS12-381 at `numWords = 4`).
-/
def genFmul (p numWords : ℕ) : Func :=
  let N := numWords
  let nPrime := montNPrime p
  let pLimbs := toLimbs p N

  let cBase := 2*N + accumScratchSlots
  let pBase := cBase + 2*N + 1
  let mIdx := pBase + N
  let loIdx := mIdx + 1
  let hiIdx := loIdx + 1
  let carryIdx := hiIdx + 1
  let sumIdx := carryIdx + 1
  let brIdx := sumIdx + 1

  let initP : List Instr :=
    (pLimbs.zip (List.range N)) >>= fun (val, i) => [ i64.const val, local.set (pBase+i) ]

  let zeroC : List Instr :=
    (List.range (2*N+1)) >>= fun i => [ i64.const 0, local.set (cBase+i) ]
  let mainSB := genSchoolbook N 0 N cBase

  let redStep (i : ℕ) : List Instr :=
    [ local.get (cBase+i), i64.const nPrime, i64.mul, local.set mIdx ]
    ++ ((List.range N) >>= fun j =>
      [ local.get mIdx, local.get (pBase+j), call "$mul64x64", local.set hiIdx, local.set loIdx,
        local.get (cBase+i+j), local.get loIdx, i64.add, local.tee (cBase+i+j),
        local.get loIdx, i64.lt_u, i64.extend_i32_u, local.set carryIdx,
        local.get hiIdx, local.get carryIdx, i64.add, local.tee sumIdx,
        local.get hiIdx, i64.lt_u, i64.extend_i32_u, local.set carryIdx,
        local.get (cBase+i+j+1), local.get sumIdx, i64.add, local.tee (cBase+i+j+1),
        local.get sumIdx, i64.lt_u, i64.extend_i32_u,
        local.get carryIdx, i64.or, local.set carryIdx ]
      ++ ((List.range (2*N + 1 - (i+j+2))) >>= fun d =>
        let k := i + j + 2 + d
        [ local.get (cBase+k), local.get carryIdx, i64.add, local.tee (cBase+k),
          local.get carryIdx, i64.lt_u, i64.extend_i32_u, local.set carryIdx ]))
  let redSteps := (List.range N) >>= redStep

  let subOneP : List Instr :=
    [ local.get (cBase+N+0), local.get (pBase+0), i64.sub, local.set (cBase+0),
      local.get (cBase+N+0), local.get (pBase+0), i64.lt_u, i64.extend_i32_u, local.set brIdx ]
    ++ ((List.range (N-1)) >>= fun i =>
      let idx := i + 1
      [ local.get (cBase+N+idx), local.get (pBase+idx), i64.sub, local.get brIdx, i64.sub, local.set (cBase+idx),
        local.get (cBase+N+idx), local.get (pBase+idx), i64.lt_u, i64.extend_i32_u,
        local.get (cBase+N+idx), local.get (pBase+idx), i64.eq, i64.extend_i32_u,
        local.get brIdx, i64.and, i64.or, local.set brIdx ])
    ++ [ local.get (cBase + 2*N), i64.eqz, i32.eqz,
         local.get brIdx, i64.eqz, .binop .i32 .or,
         .ifElse "" none ((List.range N) >>= fun i => [ local.get (cBase+i), local.set (cBase+N+i) ]) [] ]

  let rets : List Instr := (List.range N) >>= fun i => [ local.get (cBase+N+i) ]

  { name := "$fmul"
    params := ((List.range N).map fun i => (s!"$a{i}", ValType.i64))
      ++ ((List.range N).map fun i => (s!"$b{i}", ValType.i64))
    results := List.replicate N ValType.i64
    locals :=
      let totalLocals := (5*N + 11) - (2*N)
      (List.range totalLocals).map fun i => (s!"$l{i}", ValType.i64)
    body := initP ++ zeroC ++ mainSB ++ redSteps ++ subOneP ++ rets
    exportName := none
  }

def genFadd (p numWords : ℕ) : Func :=
  let N := numWords
  let pLimbs := toLimbs p N
  let ri (i : ℕ) : ℕ := 2*N + i
  let cIdx : ℕ := 2*N + N
  let pBase : ℕ := 3*N + 1
  let tmpBase : ℕ := pBase + N
  let brIdx : ℕ := tmpBase + N
  let addLimb0 : List Instr :=
    [ local.get 0, local.get N, i64.add, local.set (ri 0),
      local.get (ri 0), local.get 0, i64.lt_u, i64.extend_i32_u, local.set cIdx ]
  let addRest : List Instr := (List.range (N-1)) >>= fun i =>
    let idx := i + 1
    [ local.get idx, local.get (N + idx), i64.add, local.tee tmpBase,
      local.get idx, i64.lt_u, i64.extend_i32_u,
      local.get tmpBase, local.get cIdx, i64.add, local.set (ri idx),
      local.get (ri idx), local.get tmpBase, i64.lt_u, i64.extend_i32_u,
      i64.or, local.set cIdx ]
  let initP : List Instr := (pLimbs.zip (List.range N)) >>= fun (val, i) =>
    [ i64.const val, local.set (pBase + i) ]
  let subLimb0 : List Instr :=
    [ local.get (ri 0), local.get (pBase), i64.sub, local.set (tmpBase),
      local.get (ri 0), local.get (pBase), i64.lt_u, i64.extend_i32_u, local.set brIdx ]
  let subRest : List Instr := (List.range (N-1)) >>= fun i =>
    let idx := i + 1
    [ local.get (ri idx), local.get (pBase + idx), i64.sub, local.get brIdx, i64.sub, local.set (tmpBase + idx),
      local.get (ri idx), local.get (pBase + idx), i64.lt_u, i64.extend_i32_u,
      local.get (ri idx), local.get (pBase + idx), i64.eq, i64.extend_i32_u,
      local.get brIdx, i64.and, i64.or, local.set brIdx ]
  let condSub : List Instr :=
    [ local.get cIdx, i64.eqz, i32.eqz,
      local.get brIdx, i64.eqz, .binop .i32 .or,
      .ifElse "" none ((List.range N) >>= fun i => [ local.get (tmpBase + i), local.set (ri i) ]) [] ]
  let rets : List Instr := (List.range N) >>= fun i => [ local.get (ri i) ]
  { name := "$fadd"
    params := ((List.range N).map fun i => (s!"$a{i}", .i64)) ++ ((List.range N).map fun i => (s!"$b{i}", .i64))
    results := List.replicate N .i64
    locals := ((List.range N).map fun i => (s!"$r{i}", .i64)) ++ [("$c", .i64)]
      ++ ((List.range N).map fun i => (s!"$pl{i}", .i64))
      ++ ((List.range N).map fun i => (s!"$t{i}", .i64))
      ++ [("$br", .i64)]
    body := initP ++ addLimb0 ++ addRest ++ subLimb0 ++ subRest ++ condSub ++ rets }

/-- Generate multi-word modular inverse as AST Func (Fermat square-and-multiply).
    Operates on Montgomery-form values: starting from mont(1) = R mod p, repeated
    montMul (x·y·R⁻¹) gives mont(a^e), so mont(a^(p-2)) = mont(a⁻¹). -/
def genFinv (p numWords : ℕ) : Func :=
  let N := numWords
  let exp := p - 2
  let bitPositions := List.range (N*limbBits) |>.reverse
  let msb := (bitPositions.find? fun b => (exp >>> b) % 2 = 1).getD (N*limbBits - 1)
  let ri (i : ℕ) : ℕ := N + i
  let pushR : List Instr := (List.range N) >>= fun i => [ local.get (ri i) ]
  let pushA : List Instr := (List.range N) >>= fun i => [ local.get i ]
  let captureR : List Instr := (List.range N).reverse >>= fun i => [ local.set (ri i) ]
  let finvRets : List Instr := (List.range N) >>= fun i => [ local.get (ri i) ]
  let square : List Instr := pushR ++ pushR ++ [ call "$fmul" ] ++ captureR
  let multiply : List Instr := pushR ++ pushA ++ [ call "$fmul" ] ++ captureR
  let init : List Instr := (pushCoeff (montR p N) N) ++ captureR
  let steps : List Instr := (List.range (msb+1) |>.reverse) >>= fun b =>
    if (exp >>> b) % 2 = 1 then square ++ multiply else square
  { name := "$finv"
    params := (List.range N).map fun i => (s!"$a{i}", .i64)
    results := List.replicate N .i64
    locals := (List.range N).map fun i => (s!"$r{i}", .i64)
    body := init ++ steps ++ finvRets }

/-- Generate multi-word arithmetic as AST Func list. -/
def genMultiWordArith (p numWords : ℕ) : List Func :=
  [ genMul64x64, genFmul p numWords, genFadd p numWords, genFinv p numWords ]

/-- Convert an `nw`-limb field element at byte address `addr` in-place from
    normal form to Montgomery form: `mem[addr] := montMul(mem[addr], R²)`. -/
private def genToMontAt (p nw : ℕ) : Func :=
  let addrParam := 0
  let tmpBase := 1
  let loadAll : List Instr := (List.range nw) >>= fun w =>
    [ local.get addrParam, .memLoad .i64 (w * bytesPerI64) alignmentI64 ]
  let capture : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + w)
  let storeAll : List Instr := (List.range nw) >>= fun w =>
    [ local.get addrParam, local.get (tmpBase + w), .memStore .i64 (w * bytesPerI64) alignmentI64 ]
  { name := "$toMontAt"
    params := [("$addr", .i32)]
    results := []
    locals := (List.range nw).map fun w => (s!"$t{w}", .i64)
    body := loadAll ++ pushCoeff (montR2 p nw) nw ++ [call "$fmul"] ++ capture ++ storeAll }

/-- Convert an `nw`-limb field element at byte address `addr` in-place from
    Montgomery form to normal form: `mem[addr] := montMul(mem[addr], 1)`. -/
private def genFromMontAt (nw : ℕ) : Func :=
  let addrParam := 0
  let tmpBase := 1
  let loadAll : List Instr := (List.range nw) >>= fun w =>
    [ local.get addrParam, .memLoad .i64 (w * bytesPerI64) alignmentI64 ]
  let capture : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + w)
  let storeAll : List Instr := (List.range nw) >>= fun w =>
    [ local.get addrParam, local.get (tmpBase + w), .memStore .i64 (w * bytesPerI64) alignmentI64 ]
  { name := "$fromMontAt"
    params := [("$addr", .i32)]
    results := []
    locals := (List.range nw).map fun w => (s!"$t{w}", .i64)
    body := loadAll ++ pushCoeff 1 nw ++ [call "$fmul"] ++ capture ++ storeAll }

/-! ## Signal layout and validation (shared by WASM and R1CS backends) -/

/-- Check in O(n) that every element in `xs` lies in `[lo, hi)` and is distinct. -/
@[expose] def checkDistinctInRangeAux (label : String) (lo hi : ℕ) (seen : Array Bool) :
    List ℕ → Except String Unit
  | [] => pure ()
  | v :: rest =>
    if v < lo then
      .error s!"{label}: index {v} is below minimum {lo}"
    else if v ≥ hi then
      .error s!"{label}: index {v} is outside valid range [{lo}, {hi})"
    else
      let idx := v - lo
      if seen.getD idx false then
        .error s!"{label}: duplicate variable index {v}"
      else
        checkDistinctInRangeAux label lo hi (seen.setIfInBounds idx true) rest

@[expose] def checkDistinctInRange (label : String) (xs : List ℕ) (lo hi : ℕ) : Except String Unit :=
  checkDistinctInRangeAux label lo hi (Array.replicate (hi - lo) false) xs

/-- Check in O(n) whether a list of strings contains duplicates. -/
def hasDuplicateStrings (xs : List String) : Bool :=
  let rec go (seen : Std.HashMap String Unit) : List String → Bool
    | [] => false
    | x :: rest => if seen.contains x then true else go (seen.insert x ()) rest
  go {} xs

/-- Resolve and validate the private-input circuit-variable indices.
    - When `privateInputIdx` is empty, the last `numPrvInputs` inputs
      (`[numInputs - numPrvInputs .. numInputs - 1]`) are private.
    - When `privateInputIdx` is non-empty, those explicit input indices are
      private (if `numPrvInputs ≠ 0`, it must equal `privateInputIdx.length`). -/
@[expose] def resolvePrivateInputs (caller : String) (numInputs numPrvInputs : ℕ)
    (privateInputIdx : List ℕ) : Except String (List ℕ) := do
  if privateInputIdx.isEmpty then
    if numPrvInputs > numInputs then
      throw s!"{caller}: numPrvInputs ({numPrvInputs}) exceeds numInputs ({numInputs})"
    let numPubInputs := numInputs - numPrvInputs
    pure ((List.range numPrvInputs).map fun i => numPubInputs + i)
  else
    if numPrvInputs ≠ 0 ∧ numPrvInputs ≠ privateInputIdx.length then
      throw s!"{caller}: numPrvInputs ({numPrvInputs}) conflicts with privateInputIdx length ({privateInputIdx.length})"
    checkDistinctInRange s!"{caller}: privateInputIdx" privateInputIdx 0 numInputs
    pure privateInputIdx

/-- Mark each index in `vs` as `true` in `flags` (in-place when `flags` is unshared). -/
@[expose] def markFlags (flags : Array Bool) : List ℕ → Array Bool
  | [] => flags
  | v :: vs => markFlags (flags.setIfInBounds v true) vs

/-- Assign consecutive signal indices starting at `nextSig` to circuit variables `vs`. -/
@[expose] def fillSignals (tbl : Array ℕ) (nextSig : ℕ) : List ℕ → Array ℕ
  | [] => tbl
  | v :: vs => fillSignals (tbl.setIfInBounds v nextSig) (nextSig + 1) vs

/-- Circuit variables ordered by their Circom 2 / snarkjs R1CS signal index
    (`1 .. totalVars`): outputs, public inputs, private inputs, remaining witnesses. -/
@[expose] def signalOrder (totalVars numInputs : ℕ) (outputVars prvInputVars : List ℕ) : List ℕ :=
  let isPrv := markFlags (Array.replicate numInputs false) prvInputVars
  let pubInputVars := (List.range numInputs).filter fun v => !isPrv.getD v false
  let isOut := markFlags (Array.replicate totalVars false) outputVars
  let otherWitnessVars :=
    (List.range (totalVars - numInputs)).map (numInputs + ·) |>.filter fun v => !isOut.getD v false
  outputVars ++ pubInputVars ++ prvInputVars ++ otherWitnessVars

/-- Build an O(1) lookup table mapping circuit variable `v ∈ [0, totalVars)` to
    its Circom 2 / snarkjs R1CS signal index in `[1, totalVars]`:
    - signal `0`: constant `1` (not in table)
    - signals `1 .. numOutputs`: `outputVars` in order
    - signals `1 + numOutputs .. numOutputs + numPubInputs`: public inputs
      (input vars `0 .. numInputs - 1` not in `prvInputVars`, ascending)
    - signals `1 + numOutputs + numPubInputs .. numOutputs + numInputs`: private
      inputs (`prvInputVars`, in order)
    - remaining signals: remaining witness vars (`numInputs .. totalVars - 1`
      not in `outputVars`, ascending) -/
@[expose] def buildVarToSignal (totalVars numInputs : ℕ) (outputVars prvInputVars : List ℕ) : Array ℕ :=
  fillSignals (Array.replicate totalVars 0) 1 (signalOrder totalVars numInputs outputVars prvInputVars)

/-- Representation of `U64Expr.idx` inside a `mapRange` body. -/
inductive LoopIdx where
  | none
  | const (i : ℕ)
  | runtime (localIdx : ℕ)
deriving Inhabited

/-- Sort of a defined let-step in the current witness op's step frame. -/
inductive StepSort where
  | field
  | u64
deriving Repr, DecidableEq, Inhabited

/-- Compilation context for memory-backed WASM lowering and R1CS flattening.
    All circuit variables (inputs and witnesses) live in WASM linear memory at
    `signalBase + sig * signalBytes`, and per-op let-steps live in a reusable
    frame at `stepBase + i * signalBytes`. -/
structure VarMap where
  /-- Total number of input signals (public + private). -/
  numInputs : ℕ := 0
  /-- Number of private input signals. -/
  numPrvInputs : ℕ := 0
  /-- Number of internal 64-bit limbs per field element. -/
  numWords : ℕ := 1
  /-- The field prime, for computing Montgomery-form constants. -/
  prime : ℕ := 0
  /-- Base byte address in linear memory of signal 0. -/
  signalBase : ℕ := 0
  /-- Byte width of one internal signal (`numWords * 8`). -/
  signalBytes : ℕ := 8
  /-- Base byte address in linear memory of the reusable let-step frame. -/
  stepBase : ℕ := 0
  /-- Sorts of let-steps defined so far in the current witness op, for
      compile-time bounds and sort checking of `localVar`. -/
  stepSorts : Array StepSort := #[]
  /-- Inside a `mapRange` body, either a compile-time constant or a WASM local index. -/
  loopIdx : LoopIdx := .none
  /-- Number of declared output witnesses (`outputVars.length`). -/
  numOutputs : ℕ := 0
  /-- Circuit-variable indices of declared outputs, in output order. -/
  outputVars : List ℕ := []
  /-- Precomputed O(1) mapping from circuit variable index to R1CS signal index. -/
  varToSignal : Array ℕ := #[]
deriving Inhabited

/-- Checked O(1) R1CS signal index of circuit variable `v`.
    Returns an error if `v` is outside `[0, totalVars)` rather than silently
    falling back to an unchecked offset. -/
@[expose] def signalOfVar (vm : VarMap) (v : ℕ) : Except String ℕ :=
  match vm.varToSignal[v]? with
  | some sig => pure sig
  | none => .error s!"variable index {v} is out of range (circuit has {vm.varToSignal.size} variables)"

/-- Byte address in WASM linear memory of signal `sig`. -/
def VarMap.signalAddr (vm : VarMap) (sig : ℕ) : ℕ :=
  vm.signalBase + sig * vm.signalBytes

/-- Checked byte address in WASM linear memory of circuit variable `v`. -/
def VarMap.varAddr (vm : VarMap) (v : ℕ) : Except String ℕ := do
  let sig ← signalOfVar vm v
  pure (vm.signalAddr sig)

/-- Byte address in WASM linear memory of let-step `i` in the reusable step frame. -/
def VarMap.stepAddr (vm : VarMap) (i : ℕ) : ℕ :=
  vm.stepBase + i * vm.signalBytes

/-- Validated metadata and layout shared between `compileModule` and `R1CS`. -/
structure CircuitPlan (F : Type) where
  flatOps : List (FlatOperation F)
  vm : VarMap
  witnessCount : ℕ
  maxSteps : ℕ
  numPubInputs : ℕ
  numPrvInputs : ℕ
  prvInputVars : List ℕ

/-- Count total witnesses, max let-steps per witness op, and detect any `native` witness. -/
@[expose] def scanWitnessStats (flatOps : List (FlatOperation F)) : ℕ × ℕ × Bool :=
  flatOps.foldl
    (fun ((w, ms, nat) : ℕ × ℕ × Bool) (op : FlatOperation F) =>
      match op with
      | .witness m (.ir steps _) => (w + m, max ms steps.length, nat)
      | .witness m (.native _) => (w + m, ms, true)
      | _ => (w, ms, nat))
    (0, 0, false)

/-- Validate prime, limb width, inputs, outputs, and `native` witnesses on an
    already-flattened operation list, and build the shared signal layout.
    Used by `compileModule`, `R1CS`, and `TopLevel`. -/
@[expose] def prepareCircuitPlanFromFlat (caller : String) (fieldPrime numInputs : ℕ)
    (inputNames : List String) (outputVarIdx : List ℕ)
    (flatOps : List (FlatOperation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) :
    Except String (CircuitPlan F) := do
  if fieldPrime < 2 then
    throw s!"{caller}: fieldPrime ({fieldPrime}) must be at least 2"
  if FiniteField.size F ≠ fieldPrime then
    throw s!"{caller}: fieldPrime ({fieldPrime}) does not match field size ({FiniteField.size F})"
  let primeBits := Nat.log2 fieldPrime + 1
  let minWords := (primeBits + limbBits - 1) / limbBits
  if numWords = 1 ∧ fieldPrime > singleWordPrimeMax then
    throw s!"{caller}: numWords=1 requires a prime <= 2^32 to avoid i64.mul overflow; got a {primeBits}-bit prime, use numWords = {max minWords minMultiWordWords}"
  if numWords * limbBits < primeBits then
    throw s!"{caller}: numWords={numWords} is insufficient for a {primeBits}-bit prime; need at least {minWords} words"
  if numWords > 1 ∧ fieldPrime % 2 = 0 then
    throw s!"{caller}: multi-word Montgomery arithmetic (numWords={numWords}) requires an odd prime; got even fieldPrime={fieldPrime}"
  if !inputNames.isEmpty ∧ inputNames.length ≠ numInputs then
    throw s!"{caller}: {inputNames.length} input names for {numInputs} inputs (either none, or one per input)"
  if !inputNames.isEmpty ∧ hasDuplicateStrings inputNames then
    throw s!"{caller}: inputNames must not contain duplicate names"
  let prvInputVars ← resolvePrivateInputs caller numInputs numPrvInputs privateInputIdx
  let resolvedPrv := prvInputVars.length
  let resolvedPub := numInputs - resolvedPrv
  let (witnessTotal, maxSteps, hasNative) := scanWitnessStats flatOps
  if hasNative then
    throw s!"{caller}: cannot compile a `native` witness (arbitrary Lean closure); rewrite it as structured witness IR"
  let totalVars := numInputs + witnessTotal
  checkDistinctInRange s!"{caller}: outputVarIdx" outputVarIdx numInputs totalVars
  let abiN32 := abiNumWords fieldPrime * i32PerLimb
  let signalBaseRaw := srwmBaseAddress + abiN32 * bytesPerI32
  let signalBase := ((signalBaseRaw + bytesPerI64 - 1) / bytesPerI64) * bytesPerI64
  let signalBytes := numWords * bytesPerI64
  let varToSignal := buildVarToSignal totalVars numInputs outputVarIdx prvInputVars
  let vm : VarMap := {
    numInputs
    numPrvInputs := resolvedPrv
    numWords
    prime := fieldPrime
    signalBase
    signalBytes
    stepBase := 0  -- filled in once intermediate count is known
    stepSorts := #[]
    loopIdx := .none
    numOutputs := outputVarIdx.length
    outputVars := outputVarIdx
    varToSignal
  }
  pure {
    flatOps
    vm
    witnessCount := witnessTotal
    maxSteps
    numPubInputs := resolvedPub
    numPrvInputs := resolvedPrv
    prvInputVars
  }

/-- Validate inputs, flatten operations, check for `native` witnesses, and build
    the shared signal layout. Used by both `compileModule` and `compileConstraints`. -/
@[expose] def prepareCircuitPlan (caller : String) (fieldPrime numInputs : ℕ)
    (inputNames : List String) (outputVarIdx : List ℕ)
    (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) :
    Except String (CircuitPlan F) :=
  prepareCircuitPlanFromFlat caller fieldPrime numInputs inputNames outputVarIdx
    (Operations.toFlat ops) numWords numPrvInputs privateInputIdx

/-- 64-bit FNV-1a hash (offset basis 0xCBF29CE484222325, prime 0x100000001B3),
    matching the `fnvHash` in circom_runtime (snarkjs). Input names must be
    ASCII: circom hashes UTF-16 code units, which equal the UTF-8 bytes for
    ASCII strings. -/
def fnv1a64 (s : String) : ℕ :=
  s.toUTF8.foldl (fun h b => ((h ^^^ b.toNat) * 0x100000001B3) % limbModulus) 0xCBF29CE484222325

/-! ## AST-based expression compilers (memory-backed) -/

/-- Push a field constant. In multi-word (Montgomery) mode the constant is
    multiplied by R mod p so arithmetic operates in Montgomery form. -/
def pushConst (c : F) (vm : VarMap) (cb : CodeBuilder) : CodeBuilder :=
  let nw := vm.numWords
  let p := vm.prime
  let val := if nw = 1 then FiniteField.val c else (FiniteField.val c * montR p nw) % p
  if nw = 1 then cb.push (i64.const val)
  else List.range nw |>.foldl (fun cb' w => cb'.push (i64.const ((val >>> (w * limbBits)) % limbModulus))) cb

/-- Load `nw` i64 limbs from a constant byte address in linear memory onto the
    WASM stack (limb 0 deepest, limb `nw - 1` on top). -/
private def pushMemLimbs (addr nw : ℕ) (cb : CodeBuilder) : CodeBuilder :=
  (List.range nw).foldl (fun cb' w =>
    cb'.push (i32.const (addr + w * bytesPerI64)) |>.push (.memLoad .i64 0 alignmentI64)) cb

/-- Pop `nw` i64 limbs from the WASM stack (limb 0 deepest, limb `nw - 1` top)
    and store them to a constant byte address in linear memory.
    Uses `scratch[0 .. nw - 1]` as capture locals. -/
private def storeMemLimbs (addr nw : ℕ) : List Instr :=
  let capture : List Instr := (List.range nw).reverse.map fun w => local.set (scratchBaseLocal + w)
  let stores : List Instr := (List.range nw) >>= fun w =>
    [ i32.const (addr + w * bytesPerI64), local.get (scratchBaseLocal + w), .memStore .i64 0 alignmentI64 ]
  capture ++ stores

/-- Pop `nw` i64 limbs from the WASM stack and store them to a dynamic byte
    address held in `addrLocal` (an `i32` WASM local).
    Uses `scratch[0 .. nw - 1]` as capture locals. -/
private def storeDynMemLimbs (addrLocal nw : ℕ) : List Instr :=
  let capture : List Instr := (List.range nw).reverse.map fun w => local.set (scratchBaseLocal + w)
  let stores : List Instr := (List.range nw) >>= fun w =>
    [ local.get addrLocal, local.get (scratchBaseLocal + w), .memStore .i64 (w * bytesPerI64) alignmentI64 ]
  capture ++ stores

/-- Load `nw` limbs of let-step `stepIdx` from the reusable step frame in linear memory. -/
def pushStepVar (stepIdx : ℕ) (vm : VarMap) (cb : CodeBuilder) : CodeBuilder :=
  pushMemLimbs (vm.stepAddr stepIdx) vm.numWords cb

/-- Compile an `Expression F` (var, const, add, mul) to WASM instructions.
    Structurally recursive on the expression tree, mirroring `Expression.eval`. -/
def compileExpr (vm : VarMap) : Expression F → CodeBuilder → Except String CodeBuilder
  | .var i, cb => do
    let addr ← vm.varAddr i.index
    pure (pushMemLimbs addr vm.numWords cb)
  | .const c, cb => pure (pushConst c vm cb)
  | .add a e, cb => do
    let cb ← compileExpr vm a cb
    let cb ← compileExpr vm e cb
    pure (cb.push (call "$fadd"))
  | .mul a e, cb => do
    let cb ← compileExpr vm a cb
    let cb ← compileExpr vm e cb
    pure (cb.push (call "$fmul"))

/-! Whether a witness expression contains a `.listGet` anywhere, used to reject
    nested listGet (the runtime index slot is shared). -/
mutual
  def containsListGet (e : FExpr F) : Bool :=
    match e with
    | .expr _ | .const _ | .localVar _ => false
    | .add x y | .mul x y => containsListGet x || containsListGet y
    | .inv x => containsListGet x
    | .ofU64 n => containsListGetU n
    | .ite c t e' => containsListGetB c || containsListGet t || containsListGet e'
    | .listGet _ _ => true
    | .dataGet _ _ _ _ | .hintGet _ _ _ _ => false

  def containsListGetU (e : U64Expr F) : Bool :=
    match e with
    | .const _ | .idx | .localVar _ => false
    | .val x => containsListGet x
    | .add x y | .mul x y | .div x y | .mod x y | .land x y | .lor x y | .lxor x y
    | .shiftL x y | .shiftR x y => containsListGetU x || containsListGetU y
    | .ite c t e' => containsListGetB c || containsListGetU t || containsListGetU e'

  def containsListGetB (b : BExpr F) : Bool :=
    match b with
    | .true | .false => false
    | .feq x y | .flt x y => containsListGet x || containsListGet y
    | .neq x y | .lt x y => containsListGetU x || containsListGetU y
    | .bit x _ => containsListGet x
    | .not b' => containsListGetB b'
    | .and x y => containsListGetB x || containsListGetB y
end

mutual
/-- Compile a list of FExprs into a select-sum chain for `listGet`.
    Structurally recursive on the list, mirroring `FExpr.evalList`. -/
def compileFExprList (vm : VarMap) (idxLocal nw : ℕ) : (k : ℕ) → List (FExpr F) → Except String (List Instr)
  | _, [] => pure []
  | k, e :: es => do
    let elemCB ← compileFExpr vm e {}
    let isK : List Instr := [local.get idxLocal, i64.const k, i64.eq, i64.extend_i32_u]
    let selAsField : List Instr := if nw = 1 then isK
      else (List.range nw) >>= fun w =>
        isK ++ [i64.const ((montR vm.prime nw >>> (w * limbBits)) % limbModulus), i64.mul]
    let accumulate := if k = 0 then [] else [call "$fadd"]
    let rest ← compileFExprList vm idxLocal nw (k + 1) es
    pure (elemCB.build ++ selAsField ++ [call "$fmul"] ++ accumulate ++ rest)

def compileFExpr (vm : VarMap) : FExpr F → CodeBuilder → Except String CodeBuilder
  | .const c, cb => pure (pushConst c vm cb)
  | .add a e, cb => do
    let cb ← compileFExpr vm a cb
    let cb ← compileFExpr vm e cb
    pure (cb.push (call "$fadd"))
  | .mul a e, cb => do
    let cb ← compileFExpr vm a cb
    let cb ← compileFExpr vm e cb
    pure (cb.push (call "$fmul"))
  | .inv a, cb => do
    let cb ← compileFExpr vm a cb
    pure (cb.push (call "$finv"))
  | .expr e, cb => compileExpr vm e cb
  | .ite c t e, cb => do
    let nw := vm.numWords
    let cond ← compileBExpr vm c cb
    let thenCB ← compileFExpr vm t {}
    let elseCB ← compileFExpr vm e {}
    let tmpBase := scratchBaseLocal
    let captureAll : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + w)
    let loadBack : List Instr := (List.range nw).map fun w => local.get (tmpBase + w)
    pure (cond.push (.ifElse "" none (thenCB.build ++ captureAll) (elseCB.build ++ captureAll)) |>.pushList loadBack)
  | .ofU64 n, cb => do
    let nw := vm.numWords
    let cb ← compileU64Expr vm n cb
    if nw = 1 then
      pure (cb.push (i64.const 0) |>.push (call "$fadd"))
    else do
      let cb := (List.replicate (nw-1) (i64.const 0)).foldl (fun cb' _ => cb'.push (i64.const 0)) cb
      let cb := pushCoeff (montR2 vm.prime nw) nw |> fun instrs =>
        instrs.foldl (fun cb' i => cb'.push i) cb
      pure (cb.push (call "$fmul"))
  | .localVar i, cb =>
    match vm.stepSorts[i]? with
    | some .field => pure (pushStepVar i vm cb)
    | some .u64 => .error s!"compileFExpr: localVar {i} was defined by letU, expected letF"
    | none => .error s!"compileFExpr: localVar {i} is out of range ({vm.stepSorts.size} steps defined)"
  | .listGet xs i, cb => do
    let nw := vm.numWords
    if xs.any fun e => containsListGet e then
      .error "compileFExpr: nested listGet is not supported (the index slot is shared)"
    else do
      let idxCB ← compileU64Expr vm i cb
      let idxLocal := listGetIdxLocal nw
      let captureIdx : List Instr := [local.set idxLocal]
      let selInstrs ← if xs.isEmpty then pure (List.replicate nw (i64.const 0))
        else compileFExprList vm idxLocal nw 0 xs
      pure (idxCB.pushList captureIdx |>.pushList selInstrs)
  | .dataGet _ _ _ _, _ => .error "compileFExpr: dataGet is not yet supported"
  | .hintGet _ _ _ _, _ => .error "compileFExpr: hintGet is not yet supported"

def compileU64Expr (vm : VarMap) : U64Expr F → CodeBuilder → Except String CodeBuilder
  | .const n, cb => pure (cb.push (i64.const n.toNat))
  | .val x, cb =>
    if vm.numWords = 1 then compileFExpr vm x cb
    else do
      let cb ← compileFExpr vm x cb
      let cb := cb.pushList (pushCoeff 1 vm.numWords) |>.push (call "$fmul")
      let drops := List.replicate (vm.numWords - 1) Instr.drop
      pure (cb.pushList drops)
  | .idx, cb =>
    match vm.loopIdx with
    | .const i => pure (cb.push (i64.const i))
    | .runtime localIdx => pure (cb.push (local.get localIdx))
    | .none => .error "compileU64Expr: idx used outside of a mapRange loop"
  | .localVar i, cb =>
    match vm.stepSorts[i]? with
    | some .u64 =>
      pure (cb.push (i32.const (vm.stepAddr i)) |>.push (.memLoad .i64 0 alignmentI64))
    | some .field => .error s!"compileU64Expr: localVar {i} was defined by letF, expected letU"
    | none => .error s!"compileU64Expr: localVar {i} is out of range ({vm.stepSorts.size} steps defined)"
  | .add a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push i64.add)
  | .mul a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push i64.mul)
  | .div a e, cb => do
    let cb ← compileU64Expr vm a cb
    let cb ← compileU64Expr vm e cb
    let lhs := scratchBaseLocal
    let rhs := lhs + 1
    pure (cb.pushList [local.set rhs, local.set lhs, local.get rhs, i64.eqz,
      if_ (some .i64) [i64.const 0]
        [local.get lhs, local.get rhs, .binop .i64 .div_u]])
  | .mod a e, cb => do
    let cb ← compileU64Expr vm a cb
    let cb ← compileU64Expr vm e cb
    let lhs := scratchBaseLocal
    let rhs := lhs + 1
    pure (cb.pushList [local.set rhs, local.set lhs, local.get rhs, i64.eqz,
      if_ (some .i64) [local.get lhs]
        [local.get lhs, local.get rhs, i64.rem_u]])
  | .land a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push i64.and)
  | .lor a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push i64.or)
  | .lxor a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push (.binop .i64 .xor))
  | .shiftL a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push i64.shl)
  | .shiftR a e, cb => do
    let cb ← compileU64Expr vm a cb; let cb ← compileU64Expr vm e cb; pure (cb.push i64.shr_u)
  | .ite c t e, cb => do
    let cond ← compileBExpr vm c cb
    let thenCB ← compileU64Expr vm t {}
    let elseCB ← compileU64Expr vm e {}
    pure (cond.push (.ifElse "" (some .i64) thenCB.build elseCB.build))

/-- Conditions compile to `i32`, the native WASM boolean type.
    WASM relops on i64 operands already return i32, so no conversions are needed. -/
def compileBExpr (vm : VarMap) : BExpr F → CodeBuilder → Except String CodeBuilder
  | .true, cb => pure (cb.push (i32.const 1))
  | .false, cb => pure (cb.push (i32.const 0))
  | .feq a e, cb => do
    let nw := vm.numWords
    if nw = 1 then do
      let cb ← compileFExpr vm a cb
      let cb ← compileFExpr vm e cb
      pure (cb.push i64.eq)
    else do
      let tmpBase := scratchBaseLocal
      let aCB ← compileFExpr vm a {}
      let eCB ← compileFExpr vm e {}
      let captureE : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + w)
      let captureA : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + nw + w)
      let cmpAll : List Instr := (List.range nw) >>= fun i =>
        [ local.get (tmpBase + nw + i), local.get (tmpBase + i), i64.eq ]
      let andAll : List Instr := (List.range (nw-1)).map fun _ => i32.and
      pure (cb.pushList aCB.build |>.pushList eCB.build |>.pushList captureE
              |>.pushList captureA |>.pushList cmpAll |>.pushList andAll)
  | .lt a e, cb => do
    let cb ← compileU64Expr vm a cb
    let cb ← compileU64Expr vm e cb
    pure (cb.push i64.lt_u)
  | .neq a e, cb => do
    -- NOTE: despite the name, `BExpr.neq` is u64 *equality* (see `BExpr.eval`).
    let cb ← compileU64Expr vm a cb
    let cb ← compileU64Expr vm e cb
    pure (cb.push i64.eq)
  | .flt a e, cb => do
    let nw := vm.numWords
    if nw = 1 then do
      let cb ← compileFExpr vm a cb
      let cb ← compileFExpr vm e cb
      pure (cb.push i64.lt_u)
    else do
      let tmpBase := scratchBaseLocal
      let aCB ← compileFExpr vm a {}
      let eCB ← compileFExpr vm e {}
      let fromMont : List Instr := pushCoeff 1 nw ++ [call "$fmul"]
      let captureE : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + w)
      let captureA : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + nw + w)
      let rec cmpChain (i : ℕ) : List Instr :=
        if i = 0 then
          [ local.get (tmpBase + nw + 0), local.get (tmpBase + 0), i64.lt_u,
            .ifElse "" (some .i32) [i32.const 1] [i32.const 0] ]
        else
          [ local.get (tmpBase + nw + i), local.get (tmpBase + i), i64.lt_u,
            .ifElse "" (some .i32) [i32.const 1]
              ([ local.get (tmpBase + nw + i), local.get (tmpBase + i), i64.gt_u,
                 .ifElse "" (some .i32) [i32.const 0] (cmpChain (i - 1)) ]) ]
      pure (cb.pushList aCB.build |>.pushList eCB.build |>.pushList fromMont
              |>.pushList captureE |>.pushList fromMont |>.pushList captureA
              |>.pushList (cmpChain (nw - 1)))
  | .bit x i, cb => do
    let nw := vm.numWords
    let limbIdx := i / limbBits
    let bitIdx := i % limbBits
    -- Always compile/validate `x` even when `limbIdx ≥ nw` so unsupported
    -- constructs (`dataGet`, `hintGet`, nested `listGet`, invalid `localVar`/`var`)
    -- are rejected at compile time.
    let xCB ← compileFExpr vm x {}
    if limbIdx ≥ nw then
      pure (cb.push (i32.const 0))
    else do
      let tmpBase := scratchBaseLocal
      let fromMont : List Instr := if nw = 1 then []
        else pushCoeff 1 nw ++ [call "$fmul"]
      let capture : List Instr := (List.range nw).reverse.map fun w => local.set (tmpBase + w)
      let testInstrs : List Instr :=
        [ local.get (tmpBase + limbIdx), i64.const (2^bitIdx), i64.and, i64.eqz,
          .ifElse "" (some .i32) [i32.const 0] [i32.const 1] ]
      pure (cb.pushList xCB.build |>.pushList fromMont |>.pushList capture |>.pushList testInstrs)
  | .not x, cb => do
    let cb ← compileBExpr vm x cb
    pure (cb.push i32.eqz)
  | .and a e, cb => do
    let cb ← compileBExpr vm a cb
    let cb ← compileBExpr vm e cb
    pure (cb.push i32.and)
end

/-! ## R1CS lowering with symbolic product absorption (shared by WASM and R1CS compilers) -/

-- sparse (signalIndex × fieldCoefficient) pairs
abbrev LinComb (F : Type) := List (ℕ × F)
abbrev Constraint (F : Type) := List (ℕ × F) × List (ℕ × F) × List (ℕ × F)

structure FlattenState (F : Type) where
  nextSignal : ℕ := 1
  constraints : List (Constraint F) := []

/-- Drop zero coefficients from a linear combination. -/
@[expose] def normLinComb (lc : LinComb F) : LinComb F :=
  lc.filter fun (_, c) => c ≠ 0

/-- Scale a linear combination by `c`, dropping zero coefficients (so `scaleLinComb 0 lc = []`). -/
@[expose] def scaleLinComb (c : F) (lc : List (ℕ × F)) : List (ℕ × F) :=
  if c = 0 then [] else normLinComb (lc.map fun (i, coeff) => (i, c * coeff))

@[expose] def addLinCombs (a b : List (ℕ × F)) : List (ℕ × F) :=
  match a, b with
  | [], _ => b
  | _, [] => a
  | (i1, c1) :: xs, (i2, c2) :: ys =>
    if i1 < i2 then (i1, c1) :: addLinCombs xs ((i2, c2) :: ys)
    else if i1 = i2 then
      let s := c1 + c2
      if s = 0 then addLinCombs xs ys else (i1, s) :: addLinCombs xs ys
    else (i2, c2) :: addLinCombs ((i1, c1) :: xs) ys

/-- Symbolic value of an expression: `lin + Σ cᵢ · (Aᵢ · Bᵢ)`, where `lin` is affine
    and each product term has affine factors. -/
structure SymResult (F : Type) where
  lin : LinComb F
  prods : List (F × LinComb F × LinComb F)

/-- Constant a linear combination stands for, or `none` if it references any signal > 0.
    `[]` is the constant `0`. -/
@[expose] def constOf? (lc : LinComb F) : Option F :=
  match lc with
  | [] => some 0
  | [(0, c)] => some c
  | _ => none

/-- Constant a `SymResult` stands for: `some c` when product-free and touching only signal `0`. -/
@[expose] def symConst? (s : SymResult F) : Option F :=
  if s.prods.isEmpty then constOf? s.lin else none

/-- Constraint row stating `lin + c·A·B = 0`. Keeps ±1 explicit to avoid `p - 1` factors. -/
@[expose] def prodRow (c : F) (a b : LinComb F) (lin : LinComb F) : Constraint F :=
  if c = 1 then (a, b, scaleLinComb (-1 : F) lin)
  else if c = -1 then (a, b, lin)
  else (scaleLinComb c a, b, scaleLinComb (-1 : F) lin)

/-- Defining row `c·A·B = k` for a fresh intermediate signal `k`. -/
@[expose] def defRow (c : F) (a b : LinComb F) (k : ℕ) : Constraint F :=
  (scaleLinComb c a, b, [(k, (1 : F))])

/-- Absorbing defining row `(c·A)·B = k - lin` for a fresh intermediate signal `k`,
    i.e. `k = c·A·B + lin`. -/
@[expose] def absorbingDefRow (c : F) (a b : LinComb F) (lin : LinComb F) (k : ℕ) : Constraint F :=
  (scaleLinComb c a, b, addLinCombs [(k, (1 : F))] (scaleLinComb (-1 : F) lin))

/-- Total split of a nonempty list `x :: xs` into `(init, last)` with `x :: xs = init ++ [last]`. -/
@[expose] def splitLastCons {α : Type} : α → List α → List α × α
  | x, [] => ([], x)
  | x, y :: rest =>
    let (init, last) := splitLastCons y rest
    (x :: init, last)

/-- Emit defining rows for a list of product terms in order: one fresh signal `kᵢ = cᵢ·Aᵢ·Bᵢ`
    per term. Returns the accumulated `[(kᵢ, 1)]` sum and updated state. -/
@[expose] def prodDefRows :
    List (F × LinComb F × LinComb F) → FlattenState F → List (ℕ × F) × FlattenState F
  | [], st => ([], st)
  | (c, a, b) :: ps, st =>
    let k := st.nextSignal
    let st' : FlattenState F :=
      { nextSignal := k + 1, constraints := defRow c a b k :: st.constraints }
    let (acc, st'') := prodDefRows ps st'
    ((k, (1 : F)) :: acc, st'')

/-- Materialize a `SymResult` used as a product operand into a single affine linear
    combination. Product-free operands allocate no wire; operands with products allocate
    defining rows for all but the last product and absorb the affine part plus earlier
    products into the final defining row. -/
@[expose] def symOperand (s : SymResult F) (st : FlattenState F) :
    LinComb F × FlattenState F :=
  match s.prods with
  | [] => (s.lin, st)
  | p :: ps =>
    let (init, (c, a, b)) := splitLastCons p ps
    let (acc, st1) := prodDefRows init st
    let k := st1.nextSignal
    let row := absorbingDefRow c a b (addLinCombs s.lin acc) k
    ([(k, (1 : F))], { nextSignal := k + 1, constraints := row :: st1.constraints })

/-- Tail-recursive linear coalescing of a signal-sorted `(sig, coeff)` list,
    summing duplicate signal indices and dropping zero coefficients. -/
@[expose] def coalesceSortedAux (curSig : ℕ) (curCoeff : F) (acc : LinComb F) :
    LinComb F → LinComb F
  | [] => (if curCoeff = 0 then acc else (curSig, curCoeff) :: acc).reverse
  | (i, c) :: rest =>
    if i = curSig then coalesceSortedAux curSig (curCoeff + c) acc rest
    else if curCoeff = 0 then coalesceSortedAux i c acc rest
    else coalesceSortedAux i c ((curSig, curCoeff) :: acc) rest

/-- Normalize a raw `(sig, coeff)` accumulator into a canonical strictly ascending,
    duplicate-free, nonzero `LinComb F` in O(N log N). -/
@[expose] def normalizeLinComb (raw : LinComb F) : LinComb F :=
  match raw.mergeSort fun a b => a.1 ≤ b.1 with
  | [] => []
  | (i, c) :: rest => coalesceSortedAux i c [] rest

/-- Accumulate scaled non-zero affine terms onto `acc` in O(|lc|). -/
@[expose] def pushScaledLin (k : F) (lc : LinComb F) (acc : LinComb F) : LinComb F :=
  lc.foldl (fun acc (i, c) =>
    let c' := k * c
    if c' = 0 then acc else (i, c') :: acc) acc

/-- Accumulate scaled non-zero product terms onto `acc` in O(|ps|). -/
@[expose] def pushScaledProds (k : F) (ps : List (F × LinComb F × LinComb F))
    (acc : List (F × LinComb F × LinComb F)) : List (F × LinComb F × LinComb F) :=
  ps.foldl (fun acc (c, x, y) =>
    let c' := k * c
    if c' = 0 then acc else (c', x, y) :: acc) acc

/-- Accumulator-passing symbolic lowering: accumulates raw `(sig, coeff)` affine terms onto
    `accLin` and product terms onto `accProds` with O(1) consing per leaf and `.add`,
    normalizing affine lists once via `normalizeLinComb` at `.mul` boundaries and `symExpr`. -/
@[expose] def symExprAcc (vm : VarMap) : Expression F →
    LinComb F → List (F × LinComb F × LinComb F) → FlattenState F →
    Except String (LinComb F × List (F × LinComb F × LinComb F) × FlattenState F)
  | .var i, accLin, accProds, st => do
    let sig ← signalOfVar vm i.index
    pure ((sig, (1 : F)) :: accLin, accProds, st)
  | .const c, accLin, accProds, st =>
    pure (if c = 0 then accLin else (0, c) :: accLin, accProds, st)
  | .add a b, accLin, accProds, st => do
    let (lin1, prods1, st1) ← symExprAcc vm a accLin accProds st
    symExprAcc vm b lin1 prods1 st1
  | .mul a b, accLin, accProds, st => do
    let (linA, prodsA, st1) ← symExprAcc vm a [] [] st
    let (linB, prodsB, st2) ← symExprAcc vm b [] [] st1
    let ra : SymResult F := ⟨normalizeLinComb linA, prodsA.reverse⟩
    let rb : SymResult F := ⟨normalizeLinComb linB, prodsB.reverse⟩
    match symConst? ra, symConst? rb with
    | some ca, _ =>
      if ca = 0 then pure (accLin, accProds, st2)
      else pure (pushScaledLin ca rb.lin accLin,
        pushScaledProds ca rb.prods accProds, st2)
    | none, some cb =>
      if cb = 0 then pure (accLin, accProds, st2)
      else pure (pushScaledLin cb ra.lin accLin,
        pushScaledProds cb ra.prods accProds, st2)
    | none, none =>
      let (la, st3) := symOperand ra st2
      let (lb, st4) := symOperand rb st3
      pure (accLin, ((1 : F), la, lb) :: accProds, st4)

/-- Symbolically lower an expression to `lin + Σ cᵢ·(Aᵢ·Bᵢ)`. Constant product factors fold
    into coefficients (zero annihilates the product); non-constant products materialize their
    operands via `symOperand`. Uses `symExprAcc` + `normalizeLinComb` so arbitrary-shape wide
    sums and nested sums of products lower in O(N log N) / linear time. -/
@[expose] def symExpr (vm : VarMap) (e : Expression F) (st : FlattenState F) :
    Except String (SymResult F × FlattenState F) := do
  let (lin, prods, st') ← symExprAcc vm e [] [] st
  pure (⟨normalizeLinComb lin, prods.reverse⟩, st')

/-- Canonical unsatisfiable R1CS row (`0 · 0 = 1`), preserving unsatisfiability
    (such as `iden3/circom#425`) universally under `Sat` / `Equisat`. -/
@[expose] def unsatRow : Constraint F := ([], [], [(0, (1 : F))])

/-- Add a constraint row, folding fully-constant rows:
    - tautologies (`va * vb = vc`) are dropped,
    - contradictions (`va * vb ≠ vc`) emit `unsatRow` (`0 · 0 = 1`) so
      `Sat` / `Equisat` hold universally. -/
@[expose] def addRow (row : Constraint F) (st : FlattenState F) : FlattenState F :=
  let (a, b, c) := row
  match constOf? a, constOf? b, constOf? c with
  | some va, some vb, some vc =>
    if va * vb = vc then st
    else { st with constraints := unsatRow :: st.constraints }
  | _, _, _ => { st with constraints := row :: st.constraints }

/-- Lower one assert `e = 0` to R1CS rows with symbolic product absorption.
    Single-product asserts (`lin + c·A·B = 0`) absorb the affine part into one
    quadratic row with no intermediate wire and no copy row. -/
@[expose] def lowerAssert (vm : VarMap) (e : Expression F) (st : FlattenState F) :
    Except String (FlattenState F) := do
  let (s, st1) ← symExpr vm e st
  match s.prods with
  | [] => pure (addRow (s.lin, [(0, (1 : F))], []) st1)
  | [p] =>
    let (c, a, b) := p
    pure (addRow (prodRow c a b s.lin) st1)
  | p :: ps =>
    let (init, (c, a, b)) := splitLastCons p ps
    let (acc, st2) := prodDefRows init st1
    pure (addRow (prodRow c a b (addLinCombs s.lin acc)) st2)

/-- Canonical hashable key for a linear combination (using `FiniteField.val`, injective). -/
@[expose] def lcKey (lc : LinComb F) : List (ℕ × ℕ) :=
  lc.map fun (i, c) => (i, FiniteField.val c)

/-- Canonical hashable key for a constraint row. -/
@[expose] def constraintKey (con : Constraint F) :
    List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) :=
  (lcKey con.1, lcKey con.2.1, lcKey con.2.2)

/-- Auxiliary O(M) hash-set deduplication preserving first occurrence in program order. -/
@[expose] def dedupConstraintsAux
    (seen : Std.HashSet (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (acc : List (Constraint F)) : List (Constraint F) → List (Constraint F)
  | [] => acc.reverse
  | c :: rest =>
    let key := constraintKey c
    if seen.contains key then
      dedupConstraintsAux seen acc rest
    else
      dedupConstraintsAux (seen.insert key) (c :: acc) rest

/-- Drop duplicate constraint rows in O(M) time using `Std.HashSet`, keeping the first
    occurrence in program order. -/
@[expose] def dedupConstraints (cs : List (Constraint F)) : List (Constraint F) :=
  dedupConstraintsAux {} [] cs

/-! ## AST-based witness and intermediate computation (memory-backed & chunked) -/

/-- Load signal `i` from signal memory. During `$computeIntermediates`, signal
    memory already holds Montgomery-form values (for `nw > 1`), so no per-read
    conversion is needed. -/
def loadSignal (i signalBase signalBytes numWords prime : ℕ) : List Instr :=
  let nw := numWords
  if i = 0 then
    if nw = 1 then [i64.const 1]
    else pushCoeff (montR prime nw) nw
  else
    (List.range nw) >>= fun w =>
      [ i32.const (signalBase + i * signalBytes + w * bytesPerI64), .memLoad .i64 0 alignmentI64 ]

/-- Push a field element as nw i64 limbs.
    In multi-word (Montgomery) mode the coefficient is multiplied by R mod p. -/
def pushCoeffF (c : F) (numWords prime : ℕ) : List Instr :=
  let val := if numWords = 1 then FiniteField.val c else (FiniteField.val c * montR prime numWords) % prime
  pushCoeff val numWords

/-- Evaluate a linear combination over nw-limb field elements (already in
    Montgomery form in signal memory). Leaves `nw` i64 limbs on the stack. -/
def compileLinComb (lc : List (ℕ × F)) (signalBase signalBytes numWords prime : ℕ) : List Instr :=
  let nw := numWords
  let term (i : ℕ) (c : F) : List Instr :=
    if i = 0 then pushCoeffF c nw prime
    else if FiniteField.val c = 1 then
      loadSignal i signalBase signalBytes nw prime
    else
      loadSignal i signalBase signalBytes nw prime ++ pushCoeffF c nw prime ++ [call "$fmul"]
  match lc with
  | [] => List.replicate nw (i64.const 0)
  | (i1, c1) :: rest =>
    let first := term i1 c1
    let restInstrs : List Instr := rest >>= fun (i, c) => term i c ++ [call "$fadd"]
    first ++ restInstrs

/-- Discover intermediate signals induced by assertions (count and lowered rows).
    Uses the exact same `lowerAssert` as the R1CS exporter so intermediate signal
    numbering stays in sync by construction. -/
def discoverIntermediates (vm : VarMap) (flatOps : List (FlatOperation F)) (startSignal : ℕ) :
    Except String (ℕ × List (Constraint F)) := do
  let st ← flatOps.foldlM (fun (acc : FlattenState F) (op : FlatOperation F) =>
    match op with
    | .assert e => lowerAssert vm e acc
    | _ => pure acc
  ) ({ nextSignal := startSignal, constraints := [] } : FlattenState F)
  pure (st.nextSignal - startSignal, st.constraints.reverse)

/-- Compile discovered intermediate constraints into chunked WASM functions.
    Uses an O(1) monotonic watermark `nextDefined` (starting at `startSignal`) to
    identify each defining row's fresh intermediate signal `k`, supporting both
    plain defining rows (`la·lb = k`) and absorbing defining rows
    (`la·lb = k + restLc`, computed as `k = la·lb - restLc`).
    Each chunk uses only `nw` fixed scratch locals (0 .. nw-1), storing each
    computed intermediate directly into signal memory (in Montgomery form when `nw > 1`). -/
def compileIntermediateChunks (vm : VarMap) (startSignal : ℕ)
    (intConstraints : List (Constraint F)) : Except String (List (List Instr)) := do
  let nw := vm.numWords
  let (_, cb) ← intConstraints.foldlM (fun ((nextDefined, b) : ℕ × ChunkBuilder) (con : Constraint F) => do
    let (la, lb, cside) := con
    let fresh := cside.filter fun (i, _) => i ≥ nextDefined
    match fresh with
    | [] => pure (nextDefined, b)
    | [(k, coeff)] =>
      if coeff ≠ 1 then
        .error s!"compileIntermediateChunks: intermediate {k} defined with coefficient {FiniteField.val coeff} ≠ 1"
      else if k ≠ nextDefined then
        .error s!"compileIntermediateChunks: non-contiguous intermediate {k} (expected {nextDefined})"
      else
        let laInstrs := compileLinComb la vm.signalBase vm.signalBytes nw vm.prime
        let lbInstrs := compileLinComb lb vm.signalBase vm.signalBytes nw vm.prime
        let restLc := cside.filter fun (i, _) => i ≠ k
        let storeInstrs := storeMemLimbs (vm.signalAddr k) nw
        let computeInstrs : List Instr :=
          if restLc.isEmpty then
            laInstrs ++ lbInstrs ++ [call "$fmul"] ++ storeInstrs
          else
            let restInstrs :=
              compileLinComb (scaleLinComb (-1 : F) restLc) vm.signalBase vm.signalBytes nw vm.prime
            laInstrs ++ lbInstrs ++ [call "$fmul"] ++ restInstrs ++ [call "$fadd"] ++ storeInstrs
        pure (nextDefined + 1, b.addBlock computeInstrs)
    | _ => .error "compileIntermediateChunks: a constraint row defines multiple fresh intermediates"
  ) (startSignal, {})
  pure cb.finish

/-- Compile let-steps (`letF`/`letU`) of one witness op into the reusable
    linear-memory step frame at `vm.stepBase`, returning the updated `VarMap`
    with defined `stepSorts` for compiling the op's output `VExpr`. -/
def compileSteps (vm : VarMap) (steps : List (Step F)) (b : ChunkBuilder) :
    Except String (VarMap × ChunkBuilder) := do
  let nw := vm.numWords
  steps.foldlM (fun ((vmCur, b) : VarMap × ChunkBuilder) step => do
    let idx := vmCur.stepSorts.size
    let addr := vmCur.stepAddr idx
    match step with
    | .letF e =>
      let cb ← compileFExpr vmCur e {}
      let vmNext := { vmCur with stepSorts := vmCur.stepSorts.push .field }
      pure (vmNext, b.addBlock (cb.build ++ storeMemLimbs addr nw))
    | .letU e =>
      let cb ← compileU64Expr vmCur e {}
      -- Store u64 in limb 0 and zero upper limbs for defensive hygiene.
      let storeLow : List Instr :=
        [ local.set scratchBaseLocal,
          i32.const addr, local.get scratchBaseLocal, .memStore .i64 0 alignmentI64 ]
      let zeroHighs : List Instr := (List.range (nw - 1)) >>= fun w =>
        [ i32.const (addr + (w + 1) * bytesPerI64), i64.const 0, .memStore .i64 0 alignmentI64 ]
      let vmNext := { vmCur with stepSorts := vmCur.stepSorts.push .u64 }
      pure (vmNext, b.addBlock (cb.build ++ storeLow ++ zeroHighs))
  ) (vm, b)

/-- Compile a list of FExpr literals directly into signal memory, chunked. -/
def compileLit (vm : VarMap) (vi : ℕ) (b : ChunkBuilder) (es : List (FExpr F)) :
    Except String (ℕ × ChunkBuilder) :=
  es.foldlM (fun ((vi, b) : ℕ × ChunkBuilder) (e : FExpr F) => do
    let cb ← compileFExpr vm e {}
    let addr ← vm.varAddr vi
    let store := storeMemLimbs addr vm.numWords
    pure (vi + 1, b.addBlock (cb.build ++ store))
  ) (vi, b)

/-- Compile a VExpr directly into signal memory, chunked. -/
def compileVExpr (vm : VarMap) (vi : ℕ) (b : ChunkBuilder) :
    {m : ℕ} → VExpr F m → Except String (ℕ × ChunkBuilder)
  | _, .lit es => compileLit vm vi b es.toList
  | _, .mapRange n body => do
    if n = 0 then
      -- Validate `body` even for a zero-length range so unsupported constructs
      -- (`dataGet`, `hintGet`, nested `listGet`, invalid `localVar`/`var`) fail at compile time.
      let _ ← compileFExpr { vm with loopIdx := .const 0 } body {}
      pure (vi, b)
    else
      let nw := vm.numWords
      let baseSig ← signalOfVar vm vi
      let isContiguous ← (List.range n).foldlM (fun ok i => do
        let s ← signalOfVar vm (vi + i)
        pure (ok && s == baseSig + i)) true
      if isContiguous then
        -- Emit a single compact WASM loop over [0, n) using fixed locals
        -- `loopIdxLocal` (i64) and `outAddrLocal` (i32) — O(1) code size!
        let idxLoc := loopIdxLocal nw
        let addrLoc := outAddrLocal nw
        let bodyCB ← compileFExpr { vm with loopIdx := .runtime idxLoc } body {}
        let startAddr := vm.signalAddr baseSig
        let fullLoop : List Instr :=
          [ i64.const 0, local.set idxLoc,
            i32.const startAddr, local.set addrLoc,
            block "map_done" [
              loop "map_loop" (
                [ local.get idxLoc, i64.const n, i64.ge_u, br_if "map_done" ]
                ++ bodyCB.build
                ++ storeDynMemLimbs addrLoc nw
                ++ [ local.get idxLoc, i64.const 1, i64.add, local.set idxLoc,
                     local.get addrLoc, i32.const vm.signalBytes, .binop .i32 .add, local.set addrLoc,
                     br "map_loop" ]
              )
            ] ]
        pure (vi + n, b.addBlock fullLoop)
      else
        -- Non-contiguous outputs split this range: unroll per element into chunks.
        let bF ← (List.range n).foldlM (fun (b : ChunkBuilder) (i : ℕ) => do
          let cb ← compileFExpr { vm with loopIdx := .const i } body {}
          let addr ← vm.varAddr (vi + i)
          let store := storeMemLimbs addr nw
          pure (b.addBlock (cb.build ++ store))
        ) b
        pure (vi + n, bF)
  | n, .envRange offset => do
    if offset + n > vm.varToSignal.size then
      throw s!"compileVExpr: envRange [{offset}, {offset + n}) exceeds circuit variable count {vm.varToSignal.size}"
    if vi + n > vm.varToSignal.size then
      throw s!"compileVExpr: envRange destination [{vi}, {vi + n}) exceeds circuit variable count {vm.varToSignal.size}"
    -- Direct memory-to-memory limb copy from each source signal to its destination witness.
    let nw := vm.numWords
    let bF ← (List.range n).foldlM (fun (b : ChunkBuilder) (i : ℕ) => do
      let srcAddr ← vm.varAddr (offset + i)
      let dstAddr ← vm.varAddr (vi + i)
      let copyInstrs : List Instr := (List.range nw) >>= fun w =>
        [ i32.const (dstAddr + w * bytesPerI64),
          i32.const (srcAddr + w * bytesPerI64),
          .memLoad .i64 0 alignmentI64,
          .memStore .i64 0 alignmentI64 ]
      pure (b.addBlock copyInstrs)
    ) b
    pure (vi + n, bF)
  | n, .bitsOf x => do
    -- Evaluate `x` once into normal form in `scratch[0 .. nw - 1]`, then for each
    -- bit `i < n` store `0` or `mont(1)` (or `1` if `nw = 1`) directly to signal
    -- memory — zero `$fmul` calls per bit and never clobbers `scratch`.
    let nw := vm.numWords
    let xCB ← compileFExpr vm x {}
    let fromMont : List Instr := if nw = 1 then []
      else pushCoeff 1 nw ++ [call "$fmul"]
    let captureX : List Instr := (List.range nw).reverse.map fun w => local.set (scratchBaseLocal + w)
    let oneLimbs : List ℕ := if nw = 1 then [1] else toLimbs (montR vm.prime nw) nw
    let bitCB ← (List.range n).foldlM (fun (cb : CodeBuilder) (i : ℕ) => do
      let limbIdx := i / limbBits
      let bitIdx := i % limbBits
      let dstAddr ← vm.varAddr (vi + i)
      let storeZero : List Instr := (List.range nw) >>= fun w =>
        [ i32.const (dstAddr + w * bytesPerI64), i64.const 0, .memStore .i64 0 alignmentI64 ]
      let instrs : List Instr :=
        if limbIdx ≥ nw then
          storeZero
        else
          let storeOne : List Instr := (oneLimbs.zipIdx) >>= fun (val, w) =>
            [ i32.const (dstAddr + w * bytesPerI64), i64.const val, .memStore .i64 0 alignmentI64 ]
          [ local.get (scratchBaseLocal + limbIdx), i64.const (2^bitIdx), i64.and, i64.eqz,
            .ifElse "" none storeZero storeOne ]
      pure (cb.pushList instrs)
    ) {}
    pure (vi + n, b.addBlock (xCB.build ++ fromMont ++ captureX ++ bitCB.build))
  | _, .append a bExpr => do
    let (vi', b') ← compileVExpr vm vi b a
    compileVExpr vm vi' b' bExpr

/-- Process flat operations, compiling witness IR into chunked instruction lists.
    `vi` tracks the next circuit-variable index (starts at `numInputs`). -/
def processFlatOps :
    List (FlatOperation F) → VarMap → ℕ → ChunkBuilder → Except String (ℕ × ChunkBuilder)
  | [], _, finalVarIdx, b => pure (finalVarIdx, b)
  | .witness _ (.ir steps vexpr) :: rest, vm, vi, b => do
    let (vmS, bS) ← compileSteps vm steps b
    let (viOut, bOut) ← compileVExpr vmS vi bS vexpr
    processFlatOps rest vm viOut bOut
  | .witness _ (.native _) :: _, _, _, _ =>
    .error "processFlatOps: cannot compile a `native` witness (arbitrary Lean closure); rewrite it as structured witness IR"
  | .assert _ :: rest, vm, vi, b => processFlatOps rest vm vi b
  | .lookup _ :: rest, vm, vi, b => processFlatOps rest vm vi b
  | .interact _ :: rest, vm, vi, b => processFlatOps rest vm vi b

/-- Build chunked functions (`$baseName`, plus `$baseName_0`, ... when > 1 chunk). -/
private def buildChunkedFuncs (baseName : String) (chunkLocals : List (String × ValType))
    (chunks : List (List Instr)) : List Func :=
  match chunks with
  | [] => [{ name := baseName, body := [] }]
  | [single] => [{ name := baseName, locals := chunkLocals, body := single }]
  | many =>
    let helpers : List Func := (many.zipIdx).map fun (body, idx) =>
      { name := s!"{baseName}_{idx}", locals := chunkLocals, body }
    let dispatcher : Func := {
      name := baseName
      body := (List.range many.length).map fun idx => call s!"{baseName}_{idx}"
    }
    helpers ++ [dispatcher]

/-- Encode a natural number as 4 little-endian byte values (`0..255`). -/
private def u32BytesLE (n : ℕ) : List ℕ :=
  (List.range 4).map fun i => (n >>> (8 * i)) % 256

/-- Compile a validated `CircuitPlan` to a WASM binary module (LEB128-encoded WASM).
    Shared by `compileModule` and `TopLevel.lean` so `prepareCircuitPlan` only runs once.
    When `wireToOrigSig = some tbl` is supplied (from wire compaction after `--O1`/`--O2`),
    `$getWitnessSize` returns `tbl.size` and `$getWitness(i)` checks `i < witnessSize`
    before looking up `tbl[i]` in a static `u32` data-segment table to read the original
    signal slot. -/
def compileModuleFromPlan (inputNames : List String) (plan : CircuitPlan F)
    (wireToOrigSig : Option (Array ℕ) := none) :
    Except String ByteArray := do
  let fieldPrime := plan.vm.prime
  let numInputs := plan.vm.numInputs
  let numOutputs := plan.vm.numOutputs
  let nw := plan.vm.numWords
  let abiNw := abiNumWords fieldPrime
  let abiN32 := abiNw * i32PerLimb
  let srwmBase := srwmBaseAddress
  let signalBase := plan.vm.signalBase
  let signalBytes := plan.vm.signalBytes
  let startSignal := 1 + numInputs + plan.witnessCount
  let (numInt, intConstraints) ← discoverIntermediates plan.vm plan.flatOps startSignal
  let totalSignals := startSignal + numInt
  let nFixed := numOutputs + numInputs
  let wireTable : Option (Array ℕ) ←
    match wireToOrigSig with
    | none => pure none
    | some tbl =>
      if tbl.size < nFixed + 1 then
        throw s!"compileModule: wire compaction table size ({tbl.size}) smaller than fixed prefix ({nFixed + 1})"
      else if !(List.range (nFixed + 1)).all (fun i => tbl[i]? == some i) then
        throw s!"compileModule: wire compaction table does not preserve identity on fixed prefix 0..{nFixed}"
      else if tbl.any (fun origSig => origSig ≥ totalSignals) then
        throw s!"compileModule: wire compaction table references out-of-range signal (totalSignals={totalSignals})"
      else if !(List.range (tbl.size - 1)).all (fun i =>
          match tbl[i]?, tbl[i + 1]? with
          | some a, some b => a < b
          | _, _ => false) then
        throw "compileModule: wire compaction table entries must be strictly ascending and unique"
      else pure (some tbl)
  let witnessSize := match wireTable with
    | some tbl => tbl.size
    | none => totalSignals
  -- Linear memory layout:
  --   [0..3]                                    : computedFlag
  --   [srwmBase .. srwmBase + abiN32 * 4)       : SRWM (`abiN32` 32-bit words)
  --   [signalBase .. stepBase)                  : signal array (`totalSignals` × `nw` limbs)
  --   [stepBase .. inputTableBase)              : reusable let-step frame (`maxSteps` × `nw` limbs)
  --   [inputTableBase .. wireTableBase)         : optional lenient-mode input address table
  --   [wireTableBase .. memNeeded)              : optional compacted wire→origSignal table (`u32` each)
  let stepBase := signalBase + totalSignals * signalBytes
  let vm := { plan.vm with stepBase }
  let inputsContiguous ← (List.range numInputs).foldlM (fun ok j => do
    let s ← signalOfVar vm j
    pure (ok && s == 1 + numOutputs + j)) true
  let needsInputTable := inputNames.isEmpty ∧ !inputsContiguous
  let inputTableBase := stepBase + plan.maxSteps * signalBytes
  let inputTableBytes := if needsInputTable then numInputs * bytesPerI32 else 0
  let wireTableBase := inputTableBase + inputTableBytes
  let wireTableBytes := match wireTable with
    | some tbl => tbl.size * bytesPerI32
    | none => 0
  let memNeeded := wireTableBase + wireTableBytes
  if memNeeded + signalBytes ≥ wasmMaxMemBytes then
    throw "compileModule: required linear memory exceeds 32-bit WASM address space"
  let memPages := max 1 ((memNeeded + wasmPageMask) / wasmPageSize)
  -- Compile witness ops and intermediates into bounded chunks
  let (_, witnessChunksBuilder) ← processFlatOps plan.flatOps vm numInputs {}
  let computeFuncs := buildChunkedFuncs "$compute" (computeChunkLocals nw) witnessChunksBuilder.finish
  let intFuncs ←
    if numInt = 0 then pure []
    else do
      let intLocals := (List.range nw).map fun w => (s!"$t{w}", ValType.i64)
      let chunks ← compileIntermediateChunks vm startSignal intConstraints
      pure (buildChunkedFuncs "$computeIntermediates" intLocals chunks)
  -- Build $runWitness: converts inputs to Montgomery, computes witnesses and
  -- intermediates, converts all signals back to normal form, sets computedFlag.
  let setSig0Mont : List Instr :=
    let limbs := if nw = 1 then [1] else toLimbs (montR fieldPrime nw) nw
    (limbs.zipIdx) >>= fun (v, w) =>
      [ i32.const (signalBase + w * bytesPerI64), i64.const v, .memStore .i64 0 alignmentI64 ]
  let convertInputsLoop : List Instr :=
    if nw = 1 ∨ numInputs = 0 then []
    else
      let startAddr := signalBase + (1 + numOutputs) * signalBytes
      let endAddr := signalBase + (1 + numOutputs + numInputs) * signalBytes
      [ i32.const startAddr, local.set 0,
        block "in_done" [
          loop "in_loop" [
            local.get 0, i32.const endAddr, i32.ge_u, br_if "in_done",
            local.get 0, call "$toMontAt",
            local.get 0, i32.const signalBytes, .binop .i32 .add, local.set 0,
            br "in_loop"
          ]
        ] ]
  let runCalls : List Instr :=
    [call "$compute"] ++ (if numInt > 0 then [call "$computeIntermediates"] else [])
  let convertOutputsLoop : List Instr :=
    if nw = 1 then []
    else
      let loopInstrs : List Instr :=
        if totalSignals ≤ 1 then []
        else
          let startAddr := signalBase + signalBytes
          let endAddr := signalBase + totalSignals * signalBytes
          [ i32.const startAddr, local.set 0,
            block "out_done" [
              loop "out_loop" [
                local.get 0, i32.const endAddr, i32.ge_u, br_if "out_done",
                local.get 0, call "$fromMontAt",
                local.get 0, i32.const signalBytes, .binop .i32 .add, local.set 0,
                br "out_loop"
              ]
            ] ]
      let setSig0One : List Instr :=
        (List.range nw) >>= fun w =>
          [ i32.const (signalBase + w * bytesPerI64),
            i64.const (if w = 0 then 1 else 0),
            .memStore .i64 0 alignmentI64 ]
      loopInstrs ++ setSig0One
  let runWitnessFunc : Func := {
    name := "$runWitness"
    locals := if nw = 1 then [] else [("$ptr", .i32)]
    body := setSig0Mont ++ convertInputsLoop ++ runCalls ++ convertOutputsLoop
      ++ [ i32.const computedFlagAddr, i32.const computedFlagSet, i32.store 0 ]
  }
  -- Optional compacted wire→origSignal indirection before reading the signal slot.
  let gwRemap : List Instr := match wireTable with
    | some _ =>
      [ local.get 0, i32.const bytesPerI32, .binop .i32 .mul,
        .memLoad .i32 wireTableBase alignmentI32, local.set 0 ]
    | none => []
  -- Tail of getWitness: copy the low `abiN32` 32-bit words of signal $i to SRWM
  -- (normal-form values fit in `abiNw` 64-bit limbs, so upper internal limbs are 0).
  let gwTail : List Instr := (List.range abiN32) >>= fun w =>
    [ i32.const (srwmBase + w * bytesPerI32),
      local.get 0, i32.const signalBytes, .binop .i32 .mul,
      .memLoad .i32 (signalBase + w * bytesPerI32) alignmentI32,
      .memStore .i32 0 alignmentI32 ]
  let ensureComputed : List Instr :=
    [ i32.const computedFlagAddr, i32.load 0, i32.eqz,
      if_ none [call "$runWitness"] [] ]
  let strictInputChecksCB ← (inputNames.zipIdx).foldlM (fun (cb : CodeBuilder) (n, j) => do
    let h := fnv1a64 n
    let addr ← vm.varAddr j
    pure (cb.pushList
      [ local.get 0, i32.const (h >>> 32), i32.eq,
        local.get 1, i32.const (h % 2^32), i32.eq, i32.and,
        .ifElse "" none [i32.const addr, local.set 3, br "found"] [] ])
  ) {}
  let strictInputChecks := strictInputChecksCB.build
  -- snarkjs ABI functions
  let abiFuncs : List Func := [
    { name := "$getFieldNumLen32"
      exportName := some "getFieldNumLen32"
      results := [.i32]
      body := [i32.const abiN32] },
    { name := "$getRawPrime"
      exportName := some "getRawPrime"
      body := (List.range abiN32) >>= fun w =>
        [ i32.const (srwmBase + w * bytesPerI32),
          i32.const ((fieldPrime >>> (w * hiWordShift)) % (2^hiWordShift)),
          .memStore .i32 0 alignmentI32 ] },
    { name := "$readSharedRWMemory"
      exportName := some "readSharedRWMemory"
      params := [("", .i32)]
      results := [.i32]
      body := [ i32.const srwmBase, local.get 0, i32.const bytesPerI32,
                .binop .i32 .mul, .binop .i32 .add, .memLoad .i32 0 alignmentI32 ] },
    { name := "$writeSharedRWMemory"
      exportName := some "writeSharedRWMemory"
      params := [("$j", .i32), ("$v", .i32)]
      body := [ i32.const srwmBase, local.get 0, i32.const bytesPerI32,
                .binop .i32 .mul, .binop .i32 .add, local.get 1, .memStore .i32 0 alignmentI32 ] },
    { name := "$getInputSignalSize"
      exportName := some "getInputSignalSize"
      params := [("", .i32), ("", .i32)]
      results := [.i32]
      -- Flat dispatch (nesting depth 1) so arbitrarily many named inputs never
      -- exceed V8's control-flow depth limit.
      body := if inputNames.isEmpty then [i32.const numInputs]
        else
          (inputNames >>= fun n =>
            let h := fnv1a64 n
            [ local.get 0, i32.const (h >>> 32), i32.eq,
              local.get 1, i32.const (h % 2^32), i32.eq, i32.and,
              .ifElse "" none [i32.const 1, .return] [] ])
          ++ [i32.const signalNotFound] },
    { name := "$getInputSize"
      exportName := some "getInputSize"
      results := [.i32]
      body := [i32.const numInputs] },
    { name := "$getWitnessSize"
      exportName := some "getWitnessSize"
      results := [.i32]
      body := [i32.const witnessSize] },
    { name := "$setInputSignal"
      exportName := some "setInputSignal"
      params := [("$hMSB", .i32), ("$hLSB", .i32), ("$idx", .i32)]
      locals := [("$addr", .i32)]
      body :=
        let addrIdx : ℕ := 3
        -- Load `abiNw` 64-bit limbs from SRWM and zero-pad upper internal limbs (`w ≥ abiNw`).
        -- In single-word mode (`nw = 1`), reduce mod `fieldPrime` so raw ABI calls with
        -- unreduced `u64` inputs canonicalize into `[0, p)` (multi-word mode canonicalizes
        -- via `$toMontAt` in `$runWitness`).
        let storeLimbs : List Instr :=
          if nw = 1 then
            [ local.get addrIdx,
              i32.const srwmBase, .memLoad .i32 0 alignmentI32, .unop .i64 .extend_i32_u,
              i32.const (srwmBase + bytesPerI32), .memLoad .i32 0 alignmentI32, .unop .i64 .extend_i32_u,
              i64.const hiWordShift, i64.shl, i64.or,
              i64.const fieldPrime, i64.rem_u,
              .memStore .i64 0 alignmentI64 ]
          else
            (List.range nw) >>= fun w =>
              if w < abiNw then
                [ local.get addrIdx,
                  i32.const (srwmBase + 2*w*bytesPerI32), .memLoad .i32 0 alignmentI32, .unop .i64 .extend_i32_u,
                  i32.const (srwmBase + (2*w+1)*bytesPerI32), .memLoad .i32 0 alignmentI32, .unop .i64 .extend_i32_u,
                  i64.const hiWordShift, i64.shl, i64.or,
                  .memStore .i64 (w * bytesPerI64) alignmentI64 ]
              else
                [ local.get addrIdx, i64.const 0,
                  .memStore .i64 (w * bytesPerI64) alignmentI64 ]
        if inputNames.isEmpty then
          let checkIdx : List Instr :=
            [ local.get 2, i32.const numInputs, i32.ge_u,
              if_ none [.unreachable] [] ]
          if inputsContiguous then
            checkIdx ++
            [ i32.const (signalBase + (1 + numOutputs) * signalBytes),
              local.get 2, i32.const signalBytes, .binop .i32 .mul, .binop .i32 .add,
              local.set addrIdx ] ++ storeLimbs
          else
            checkIdx ++
            [ local.get 2, i32.const bytesPerI32, .binop .i32 .mul,
              .memLoad .i32 inputTableBase alignmentI32,
              local.set addrIdx ] ++ storeLimbs
        else
          -- Each named input has size 1; reject any out-of-range `$idx` as well as unknown hashes.
          -- Flat dispatch inside `block "found"` (nesting depth 2).
          [ local.get 2, i32.const 1, i32.ge_u,
            if_ none [.unreachable] [],
            block "found" (strictInputChecks ++ [.unreachable]) ] ++ storeLimbs },
    { name := "$getWitness"
      exportName := some "getWitness"
      params := [("$i", .i32)]
      body :=
        [ local.get 0, i32.const witnessSize, i32.ge_u,
          if_ none [.unreachable] [] ]
        ++ ensureComputed ++ gwRemap ++ gwTail },
    { name := "$getMessageChar"
      exportName := some "getMessageChar"
      results := [.i32]
      body := [i32.const 0] },
    { name := "$getVersion"
      exportName := some "getVersion"
      results := [.i32]
      body := [i32.const snarkjsProtocolVersion] },
    { name := "$getMinorVersion"
      exportName := some "getMinorVersion"
      results := [.i32]
      body := [i32.const snarkjsMinorVersion] },
    { name := "$getPatchVersion"
      exportName := some "getPatchVersion"
      results := [.i32]
      body := [i32.const snarkjsPatchVersion] },
    { name := "$init"
      exportName := some "init"
      params := [("", .i32)]
      body := [ i32.const computedFlagAddr, i32.const 0, .memStore .i32 0 alignmentI32 ]
        ++ ((List.range nw) >>= fun w =>
          [ i32.const (signalBase + w * bytesPerI64),
            i64.const (if w = 0 then constSignalValue else 0),
            .memStore .i64 0 alignmentI64 ]) }
  ]
  let witnessFunc : Func := {
    name := "$witness"
    exportName := some "witness"
    params := []
    results := []
    body := ensureComputed
  }
  let arithFuncs :=
    if nw == 1 then genSingleWordArith fieldPrime
    else genMultiWordArith fieldPrime nw ++ [genToMontAt fieldPrime nw, genFromMontAt nw]
  let signalInit : List ℕ := 1 :: (List.replicate (signalBytes - 1) 0)
  let inputTableSegment : List (ℕ × List ℕ) ←
    if needsInputTable then do
      let bytesRev ← (List.range numInputs).foldlM (fun (acc : List ℕ) j => do
        let addr ← vm.varAddr j
        pure ((u32BytesLE addr).reverse ++ acc)) []
      pure [(inputTableBase, bytesRev.reverse)]
    else pure []
  let wireTableSegment : List (ℕ × List ℕ) :=
    match wireTable with
    | some tbl =>
      if tbl.isEmpty then []
      else
        let bytesRev := tbl.foldl (fun (acc : List ℕ) origSig =>
          (u32BytesLE origSig).reverse ++ acc) []
        [(wireTableBase, bytesRev.reverse)]
    | none => []
  let module : Ast.Module := {
    memoryPages := memPages
    dataSegments := (signalBase, signalInit) :: inputTableSegment ++ wireTableSegment
    funcs := arithFuncs ++ computeFuncs ++ intFuncs ++ [runWitnessFunc, witnessFunc] ++ abiFuncs
  }
  Binary.Module.toBinary module

/-- Low-level unchecked escape hatch: compile raw `Operation F` lists directly to
    a WASM binary module (LEB128-encoded WASM). Unlike `TopLevelCircuit`, this
    does not enforce soundness or public/private `Assumptions` boundaries.
    - `fieldPrime` must equal `FiniteField.size F`, be at least 2, and be odd
      when `numWords > 1`.
    - `numWords` must be at least `⌈bitLength(fieldPrime) / 64⌉`, and
      `numWords = 1` additionally requires `fieldPrime ≤ 2^32`.
    - `inputNames` enables strict snarkjs input validation: when non-empty (one
      name per input, public + private) the module matches the FNV-1a hash of
      each `input.json` key and rejects unknown keys. When empty, lenient mode
      accepts a single key holding all `numInputs` values.
    - `outputVarIdx` (circuit-variable indices of the outputs) switches the
      signal layout to outputs-first: signal `0` = constant `1`,
      `1..nOutputs` = outputs, then public inputs, then private inputs, then
      remaining witnesses and intermediates.
    - `numPrvInputs` / `privateInputIdx` partition the `numInputs` inputs into
      public inputs and private inputs (default: all inputs public).
      When `privateInputIdx` is empty, the last `numPrvInputs` inputs are
      private; when non-empty, those explicit input variable indices are private.
    Returns an error for inputs the compiler does not support. -/
def compileModule (fieldPrime numInputs : ℕ) (inputNames : List String := [])
    (outputVarIdx : List ℕ := []) (ops : List (Operation F)) (numWords : ℕ)
    (numPrvInputs : ℕ := 0) (privateInputIdx : List ℕ := []) :
    Except String ByteArray := do
  let plan ← prepareCircuitPlan "compileModule" fieldPrime numInputs inputNames outputVarIdx ops numWords numPrvInputs privateInputIdx
  compileModuleFromPlan inputNames plan

end Backends.Circom
