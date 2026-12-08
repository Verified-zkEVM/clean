module

public import Clean.Backends.Circom.TestWasmCompile

public meta import Clean.Backends.Circom.TestWasmCompile

open Clean

@[expose] public section

/-!
Positive conformance checks for the WASM backend. These check the intended
semantics of the implementation, including field arithmetic, WASM ABI bounds
checks, single-word input canonicalization, and instance reuse.
-/

open Backends.Circom
open TestWasmCompile

namespace TestWasmSemantics

/-- Appending a computation block preserves both the existing instruction
order and the instruction order inside that block. -/
example (cb : CodeBuilder) (instructions : List Ast.Instr) :
    (cb.pushList instructions).build = cb.build ++ instructions := by
  simp [CodeBuilder.pushList, CodeBuilder.build]

/- Field-vector constructors agree with the IR evaluator in the standard
BN254 layout. Include empty tables as an ordinary default case. -/
#eval! withTools ["snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let nw := 4
  let input := 42
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 8 (.ir [] (.bitsOf (.expr (.var ⟨0⟩)))),
     .witness 1 (.ir [] (.lit #v[.listGet [] (.const 0)]))]
  let wit ← compileAndWitness p 1 ["in"] [] ops nw
    (Lean.Json.mkObj [("in", Lean.Json.str (toString input))]).compress
  let expected := [1, input] ++
    ((List.range 8).map fun i => (input >>> i) % 2) ++ [0]
  unless wit = expected do
    throw <| IO.userError "field-vector conformance mismatch"
  IO.println "OK: field-vector constructors preserve canonical field values"

/- UInt64 arithmetic agrees with the source evaluator, including its total
zero-divisor convention and compositions of arithmetic operations. -/
#eval! withTools ["snarkjs"] do
  for nw in [1, 2] do
    for (x, y) in [(17, 3), (17, 0)] do
      let a : U64Expr (F p1009) := .const (UInt64.ofNat x)
      let b : U64Expr (F p1009) := .const (UInt64.ofNat y)
      let ops : List (Operation (F p1009)) :=
        [.witness 3 (.ir [] (.lit #v[
          .ofU64 (.div a b), .ofU64 (.mod a b),
          .ofU64 (.add (.div a b) (.mod a b))]))]
      let wit ← compileAndWitness p1009 0 [] [] ops nw "{}"
      let q := ((UInt64.ofNat x) / (UInt64.ofNat y)).toNat
      let r := ((UInt64.ofNat x) % (UInt64.ofNat y)).toNat
      unless wit = [1, q, r, q + r] do
        throw <| IO.userError "UInt64 arithmetic conformance mismatch"
  IO.println "OK: UInt64 arithmetic agrees with Lean evaluation"

/- Test field arithmetic independently of circuit encoding, against integer
modular arithmetic. Use a full-width modulus and canonical boundary residues to check
the final reduction carry. -/
#eval! withTools ["node", "wasm-validate"] do
  withTempDir "sem_arith" fun dir => do
    let p := 2^128 - 159
    let nw := 2
    let funcs := (genMultiWordArith p nw).map fun f =>
      if f.name = "$fadd" then { f with exportName := some "add" }
      else if f.name = "$fmul" then { f with exportName := some "mul" }
      else f
    let wasm ← match Binary.Module.toBinary { funcs } with
      | .ok b => pure b
      | .error e => throw <| IO.userError e
    let path := s!"{dir}/arithmetic.wasm"
    IO.FS.writeBinFile path wasm
    let validation ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
    unless validation.exitCode = 0 do
      throw <| IO.userError validation.stderr
    let js := "
const fs = require('node:fs');
const [path, prime, width] = process.argv.slice(1);
const p = BigInt(prime), n = Number(width);
const R = (1n << BigInt(64*n)) % p;
const mask = (1n << 64n) - 1n;
const limbs = x => Array.from({length:n}, (_,i) => (x >> BigInt(64*i)) & mask);
const value = xs => xs.reduce((a,x,i) => a + (BigInt.asUintN(64,x) << BigInt(64*i)), 0n);
const wasm = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
const samples = [0n, 1n, p-1n];
for (const x of samples) for (const y of samples) {
const a = limbs(x*R % p), b = limbs(y*R % p);
if (value(wasm.add(...a,...b)) !== ((x+y)%p)*R%p) throw Error('field addition conformance');
if (value(wasm.mul(...a,...b)) !== ((x*y)%p)*R%p) throw Error('field multiplication conformance');
}
"
    let result ← IO.Process.output {
      cmd := "node", args := #["-e", js, path, toString p, toString nw] }
    unless result.exitCode = 0 do
      throw <| IO.userError result.stderr
    IO.println "OK: multi-word arithmetic agrees with modular arithmetic"

/- Standalone WASM field arithmetic conformance ($fadd, $fmul, $finv) on the
255-bit BLS12-381 scalar field (numWords = 4), covering boundary residues (0, 1,
r - 1), values >= 2^254, and limb carry corners. -/
#eval! withTools ["node", "wasm-validate"] do
  withTempDir "sem_bls_arith" fun dir => do
    let p := pBLS12_381
    let nw := 4
    let funcs := (genMultiWordArith p nw).map fun f =>
      if f.name = "$fadd" then { f with exportName := some "add" }
      else if f.name = "$fmul" then { f with exportName := some "mul" }
      else if f.name = "$finv" then { f with exportName := some "inv" }
      else f
    let wasm ← match Binary.Module.toBinary { funcs } with
      | .ok b => pure b
      | .error e => throw <| IO.userError e
    let path := s!"{dir}/bls12_381_arith.wasm"
    IO.FS.writeBinFile path wasm
    let validation ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
    unless validation.exitCode = 0 do
      throw <| IO.userError validation.stderr
    let js := "
const fs = require('node:fs');
const [path, prime, width] = process.argv.slice(1);
const p = BigInt(prime), n = Number(width);
const R = (1n << BigInt(64*n)) % p;
const mask = (1n << 64n) - 1n;
const modPow = (a, e, m) => {
  let r = 1n, b = ((a % m) + m) % m;
  for (let k = e; k > 0n; k >>= 1n) {
    if (k & 1n) r = (r * b) % m;
    b = (b * b) % m;
  }
  return r;
};
const rInv = modPow(R, p - 2n, p);
const limbs = x => Array.from({length:n}, (_,i) => (x >> BigInt(64*i)) & mask);
const value = xs => xs.reduce((a,x,i) => a + (BigInt.asUintN(64,x) << BigInt(64*i)), 0n);
const wasm = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
const two254 = 1n << 254n;
// Carry corners: mont(c1) = 2^128 - 1, mont(c2) = 2^128 - 2^64 + 1 (hits a=b=2^64-1, carry-in=1)
const c1 = (((1n << 128n) - 1n) * rInv) % p;
const c2 = (((1n << 128n) - (1n << 64n) + 1n) * rInv) % p;
const c3 = (((1n << 192n) - 1n) * rInv) % p;
const c4 = (((1n << 192n) - (1n << 128n) + 1n) * rInv) % p;
const samples = [0n, 1n, 2n, two254 - 1n, two254, two254 + 42n, (p + two254) / 2n, p - 2n, p - 1n, c1, c2, c3, c4];
for (const x of samples) {
  const a = limbs(x * R % p);
  for (const y of samples) {
    const b = limbs(y * R % p);
    if (value(wasm.add(...a, ...b)) !== ((x + y) % p) * R % p)
      throw Error('BLS12-381 $fadd mismatch for ' + x + ', ' + y);
    if (value(wasm.mul(...a, ...b)) !== ((x * y) % p) * R % p)
      throw Error('BLS12-381 $fmul mismatch for ' + x + ', ' + y);
  }
  if (x !== 0n) {
    const invX = modPow(x, p - 2n, p);
    const gotInv = value(wasm.inv(...a));
    if (gotInv !== invX * R % p)
      throw Error('BLS12-381 $finv mismatch for ' + x);
    if (value(wasm.mul(...a, ...limbs(gotInv))) !== R)
      throw Error('BLS12-381 x * $finv(x) != 1 for ' + x);
  }
}
"
    let result ← IO.Process.output {
      cmd := "node", args := #["-e", js, path, toString p, toString nw] }
    unless result.exitCode = 0 do
      throw <| IO.userError result.stderr
    IO.println "OK: BLS12-381 $fadd, $fmul, $finv agree with modular arithmetic across boundary and carry corners"

/- 255-bit field-vector extraction (`bitsOf 255`) on BLS12-381 values >= 2^254. -/
#eval! withTools ["snarkjs"] do
  let p := pBLS12_381
  let nw := 4
  let ops : List (Operation (F pBLS12_381)) :=
    [.witness 255 (.ir [] (.bitsOf (.expr (.var ⟨0⟩))))]
  for input in [2^254 - 1, 2^254, 2^254 + 42, p - 1] do
    let wit ← compileAndWitness p 1 ["in"] [] ops nw
      (Lean.Json.mkObj [("in", Lean.Json.str (toString input))]).compress
    let expected := [1, input] ++ ((List.range 255).map fun i => (input >>> i) % 2)
    unless wit = expected do
      throw <| IO.userError s!"BLS12-381 bitsOf 255 mismatch for input={input}"
  IO.println "OK: BLS12-381 bitsOf 255 preserves all 255 bits across 2^254 and r - 1"

/- Contiguous (looped) and non-contiguous (unrolled) mapRange agree with Lean evaluation
on BN254 multi-word fields. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "sem_maprange" fun dir => do
    let p := Specs.Poseidon.BN254_PRIME
    let ops : List (Operation Specs.Poseidon.F) :=
      [.witness 8 (.ir [] (.mapRange 8 (.add (.expr (.var ⟨0⟩)) (.ofU64 .idx))))]
    -- 1. Contiguous (no outputVars): triggers the WASM loop path
    let wasmLoop ← match compileModule p 1 ["x"] [] ops 4 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let loopPath := s!"{dir}/maprange_loop.wasm"
    IO.FS.writeBinFile loopPath wasmLoop
    let v1 ← IO.Process.output { cmd := "wasm-validate", args := #[loopPath] }
    unless v1.exitCode = 0 do throw <| IO.userError v1.stderr
    let witLoop ← witnessFor loopPath "{\"x\": \"100\"}"
    let expectedLoop := [1, 100] ++ ((List.range 8).map fun i => 100 + i)
    unless witLoop = expectedLoop do
      throw <| IO.userError s!"looped mapRange mismatch: got {witLoop}, expected {expectedLoop}"
    -- 2. Non-contiguous outputVars ([3, 1]): triggers the unrolled fallback path
    let wasmUnroll ← match compileModule p 1 ["x"] [3, 1] ops 4 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let unrollPath := s!"{dir}/maprange_unroll.wasm"
    IO.FS.writeBinFile unrollPath wasmUnroll
    let v2 ← IO.Process.output { cmd := "wasm-validate", args := #[unrollPath] }
    unless v2.exitCode = 0 do throw <| IO.userError v2.stderr
    let witUnroll ← witnessFor unrollPath "{\"x\": \"100\"}"
    -- Signal 0 = 1, signal 1 = var 3 (102), signal 2 = var 1 (100), signal 3 = input x (100),
    -- then remaining witnesses vars 2, 4, 5, 6, 7, 8 => [101, 103, 104, 105, 106, 107]
    let expectedUnroll := [1, 102, 100, 100, 101, 103, 104, 105, 106, 107]
    unless witUnroll = expectedUnroll do
      throw <| IO.userError s!"unrolled mapRange mismatch: got {witUnroll}, expected {expectedUnroll}"
    IO.println "OK: mapRange (looped and unrolled) agrees with Lean evaluation"

/- Full 256-bit `bitsOf` on 255-bit BLS12-381 exercises bit extraction across all 4 limbs
and beyond bit 254 (bit 255 is always 0 since val < 2^255). -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "sem_bls_bitsof" fun dir => do
    let p := BLS12_381.scalarFieldSize
    let x := p - 1  -- has set bits across all 4 64-bit limbs, bit 255 = 0
    let ops : List (Operation (F p)) :=
      [.witness 256 (.ir [] (.bitsOf (.expr (.var ⟨0⟩))))]
    let wasm ← match compileModule p 1 ["x"] [] ops 4 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let path := s!"{dir}/bls_bitsof.wasm"
    IO.FS.writeBinFile path wasm
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
    unless v.exitCode = 0 do throw <| IO.userError v.stderr
    let wit ← witnessFor path (String.intercalate "" ["{\"x\": \"", toString x, "\"}"])
    let expected := [1, x] ++ ((List.range 256).map fun i => (x >>> i) % 2)
    unless wit = expected do
      throw <| IO.userError "BLS12-381 256-bit bitsOf mismatch"
    IO.println "OK: BLS12-381 256-bit bitsOf matches across all 4 limbs"

/- Single-word `$finv` on `p = 2`: verifies `$finv(0) = 0` and `$finv(1) = 1`
both directly on `genSingleWordArith 2` and through a compiled Circom 2 module. -/
#eval! withTools ["node", "wasm-validate"] do
  withTempDir "sem_p2" fun dir => do
    let funcs := (genSingleWordArith 2).map fun f =>
      if f.name = "$finv" then { f with exportName := some "inv" }
      else if f.name = "$fadd" then { f with exportName := some "add" }
      else if f.name = "$fmul" then { f with exportName := some "mul" }
      else f
    let arithWasm ← match Binary.Module.toBinary { funcs } with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let arithPath := s!"{dir}/p2_arith.wasm"
    IO.FS.writeBinFile arithPath arithWasm
    let v1 ← IO.Process.output { cmd := "wasm-validate", args := #[arithPath] }
    unless v1.exitCode = 0 do throw <| IO.userError v1.stderr
    -- Also compile a full Circom 2 module computing `w = inv(x)` over `F 2`.
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let ops : List (Operation (F 2)) :=
      [.witness 1 (.ir [] (.lit #v[.inv (.expr (.var ⟨0⟩))]))]
    let modWasm ← match compileModule 2 1 [] [1] ops 1 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let modPath := s!"{dir}/p2_mod.wasm"
    IO.FS.writeBinFile modPath modWasm
    let v2 ← IO.Process.output { cmd := "wasm-validate", args := #[modPath] }
    unless v2.exitCode = 0 do throw <| IO.userError v2.stderr
    let js := "
const fs = require('node:fs');
const [arithPath, modPath] = process.argv.slice(1);
const arith = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(arithPath))).exports;
if (arith.inv(0n) !== 0n) throw Error('p=2 finv(0) expected 0, got ' + arith.inv(0n));
if (arith.inv(1n) !== 1n) throw Error('p=2 finv(1) expected 1, got ' + arith.inv(1n));
if (arith.add(1n, 1n) !== 0n) throw Error('p=2 add(1,1) expected 0');
if (arith.mul(1n, 1n) !== 1n) throw Error('p=2 mul(1,1) expected 1');
const mod = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(modPath))).exports;
for (const x of [0, 1]) {
  mod.init(0);
  mod.writeSharedRWMemory(0, x);
  mod.writeSharedRWMemory(1, 0);
  mod.setInputSignal(0, 0, 0);
  mod.getWitness(1);
  const out = mod.readSharedRWMemory(0);
  if (out !== x) throw Error('p=2 module inv(' + x + ') expected ' + x + ', got ' + out);
}
"
    let r ← IO.Process.output { cmd := "node", args := #["-e", js, arithPath, modPath] }
    unless r.exitCode = 0 do throw <| IO.userError r.stderr
    IO.println "OK: p = 2 $finv(0) = 0 and $finv(1) = 1 (direct + Circom 2 module)"

/- Looped `mapRange` containing dynamic `listGet` indexed by `U64Expr.idx`,
plus valid zero-length `mapRange 0`, on both single-word and BN254 multi-word fields. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  withTempDir "sem_maprange_lg" fun dir => do
    -- 1. Single-word p1009: looped mapRange 4 with dynamic listGet(..., .idx) + mapRange 0
    let opsSmall : List (Operation (F p1009)) :=
      [ .witness 0 (.ir [] (.mapRange 0 (.add (.expr (.var ⟨0⟩)) (.ofU64 .idx)))),
        .witness 4 (.ir [] (.mapRange 4 (.listGet
          [.expr (.var ⟨0⟩), .const 10, .add (.expr (.var ⟨0⟩)) (.const 20), .const 30] .idx))) ]
    let wasmSmall ← match compileModule p1009 1 ["x"] [] opsSmall 1 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let pSmall := s!"{dir}/small.wasm"
    IO.FS.writeBinFile pSmall wasmSmall
    let vs ← IO.Process.output { cmd := "wasm-validate", args := #[pSmall] }
    unless vs.exitCode = 0 do throw <| IO.userError vs.stderr
    let witSmall ← witnessFor pSmall "{\"x\": \"7\"}"
    unless witSmall = [1, 7, 7, 10, 27, 30] do
      throw <| IO.userError s!"FAIL small mapRange+listGet+mapRange0: got {witSmall}"
    -- 2. Multi-word BN254: looped mapRange 4 with dynamic listGet(..., .idx) + mapRange 0
    let p := Specs.Poseidon.BN254_PRIME
    let opsBn : List (Operation Specs.Poseidon.F) :=
      [ .witness 0 (.ir [] (.mapRange 0 (.add (.expr (.var ⟨0⟩)) (.ofU64 .idx)))),
        .witness 4 (.ir [] (.mapRange 4 (.listGet
          [.expr (.var ⟨0⟩), .const 10, .add (.expr (.var ⟨0⟩)) (.const 20), .const 30] .idx))) ]
    let wasmBn ← match compileModule p 1 ["x"] [] opsBn 4 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let pBn := s!"{dir}/bn.wasm"
    IO.FS.writeBinFile pBn wasmBn
    let vb ← IO.Process.output { cmd := "wasm-validate", args := #[pBn] }
    unless vb.exitCode = 0 do throw <| IO.userError vb.stderr
    let witBn ← witnessFor pBn "{\"x\": \"7\"}"
    unless witBn = [1, 7, 7, 10, 27, 30] do
      throw <| IO.userError s!"FAIL BN254 mapRange+listGet+mapRange0: got {witBn}"
    IO.println "OK: looped mapRange with dynamic listGet(.idx) and mapRange 0 agree on single- and multi-word"

/- WASM instance reuse: calling `init` + `setInputSignal` + `getWitness` twice
with different inputs on the SAME instantiated module produces fresh, exact results
for single-word (`p1009`), 35-bit 2-limb (`pSHA256`, `abiNw=1 < nw=2`), and BN254 (`nw=4`). -/
#eval! withTools ["node", "wasm-validate"] do
  withTempDir "sem_reuse" fun dir => do
    let wasmSmall ← match (mulAddTop p1009).toWasm with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let wasmSha ← match (mulAddTop pSHA256).toWasm with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let wasmBn ← match (mulAddTop Specs.Poseidon.BN254_PRIME).toWasm with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let pSmall := s!"{dir}/reuse_small.wasm"
    let pSha := s!"{dir}/reuse_sha.wasm"
    let pBn := s!"{dir}/reuse_bn.wasm"
    IO.FS.writeBinFile pSmall wasmSmall
    IO.FS.writeBinFile pSha wasmSha
    IO.FS.writeBinFile pBn wasmBn
    for path in [pSmall, pSha, pBn] do
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
      unless v.exitCode = 0 do throw <| IO.userError v.stderr
    let js := "
const fs = require('node:fs');
const [pSmall, pSha, pBn, shaPrimeStr, bnPrimeStr] = process.argv.slice(1);
function testReuse(path, p, pairs) {
  const inst = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
  const n32 = inst.getFieldNumLen32();
  const writeVal = (x) => {
    for (let i = 0; i < n32; i++) {
      inst.writeSharedRWMemory(i, Number((x >> BigInt(32 * i)) & 0xffffffffn));
    }
  };
  const readVal = () => {
    let acc = 0n;
    for (let i = 0; i < n32; i++) {
      acc += (BigInt(inst.readSharedRWMemory(i) >>> 0)) << BigInt(32 * i);
    }
    return acc;
  };
  for (const [a, b] of pairs) {
    inst.init(0);
    writeVal(a); inst.setInputSignal(0, 0, 0);
    writeVal(b); inst.setInputSignal(0, 0, 1);
    inst.getWitness(1);
    const out = readVal();
    const exp = (a * b + 5n) % p;
    if (out !== exp) throw Error(path + ': reuse mismatch got ' + out + ', expected ' + exp);
    inst.getWitness(0);
    if (readVal() !== 1n) throw Error(path + ': signal 0 != 1 after reuse');
  }
}
const shaP = BigInt(shaPrimeStr);
const bnP = BigInt(bnPrimeStr);
testReuse(pSmall, 1009n, [[3n, 4n], [100n, 200n], [0n, 0n]]);
testReuse(pSha, shaP, [[(1n << 33n) + 7n, shaP - 3n], [11n, 13n], [0n, 1n]]);
testReuse(pBn, bnP, [[bnP - 2n, bnP - 3n], [12345n, 67890n], [0n, bnP - 1n]]);
"
    let r ← IO.Process.output {
      cmd := "node",
      args := #["-e", js, pSmall, pSha, pBn, toString pSHA256, toString Specs.Poseidon.BN254_PRIME] }
    unless r.exitCode = 0 do throw <| IO.userError r.stderr
    IO.println "OK: WASM instance reuse (init + setInputSignal + getWitness twice) verified on p1009, pSHA256, and BN254"

/- Single-word (`nw = 1`) input canonicalization mod `p`: passing raw unreduced
`u64` input `2^64 - 1` and `5` on `p = 1009` via the WASM ABI reduces `2^64 - 1`
to canonical `383` in `setInputSignal`, yielding output `a + b = 388` and
`a * b = 906` without `i64.mul` overflow (both lenient and strict modes). -/
#eval! withTools ["node", "wasm-validate"] do
  withTempDir "sem_nw1_modp" fun dir => do
    let ops : List (Operation (F p1009)) :=
      [.witness 2 (.ir [] (.lit #v[
        .add (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩)),
        .mul (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))]))]
    let wasmLen ← match compileModule p1009 2 [] [2, 3] ops 1 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let wasmStr ← match compileModule p1009 2 ["a", "b"] [2, 3] ops 1 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let pLen := s!"{dir}/nw1_lenient.wasm"
    let pStr := s!"{dir}/nw1_strict.wasm"
    IO.FS.writeBinFile pLen wasmLen
    IO.FS.writeBinFile pStr wasmStr
    for path in [pLen, pStr] do
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
      unless v.exitCode = 0 do throw <| IO.userError v.stderr
    let hA := fnv1a64 "a"
    let hB := fnv1a64 "b"
    let js := "
const fs = require('node:fs');
const [pLen, pStr, haHi, haLo, hbHi, hbLo] = process.argv.slice(1);
function readU64(inst) {
  const lo = BigInt(inst.readSharedRWMemory(0) >>> 0);
  const hi = BigInt(inst.readSharedRWMemory(1) >>> 0);
  return lo + (hi << 32n);
}
function writeU64(inst, x) {
  inst.writeSharedRWMemory(0, Number(x & 0xffffffffn));
  inst.writeSharedRWMemory(1, Number((x >> 32n) & 0xffffffffn));
}
function checkCanonical(path, strict) {
  const inst = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
  inst.init(0);
  // a = 2^64 - 1 ≡ 383 (mod 1009), b = 5
  writeU64(inst, (1n << 64n) - 1n);
  if (strict) inst.setInputSignal(Number(haHi) | 0, Number(haLo) | 0, 0);
  else inst.setInputSignal(0, 0, 0);
  writeU64(inst, 5n);
  if (strict) inst.setInputSignal(Number(hbHi) | 0, Number(hbLo) | 0, 0);
  else inst.setInputSignal(0, 0, 1);
  // Signals: 0 = 1, 1 = a+b (388), 2 = a*b (906), 3 = a (383), 4 = b (5)
  const expected = [1n, 388n, 906n, 383n, 5n];
  for (let i = 0; i < expected.length; i++) {
    inst.getWitness(i);
    const got = readU64(inst);
    if (got !== expected[i])
      throw Error(path + ': signal ' + i + ' got ' + got + ', expected ' + expected[i]);
  }
}
checkCanonical(pLen, false);
checkCanonical(pStr, true);
"
    let r ← IO.Process.output {
      cmd := "node",
      args := #["-e", js, pLen, pStr,
        toString (hA >>> 32), toString (hA % 2^32),
        toString (hB >>> 32), toString (hB % 2^32)] }
    unless r.exitCode = 0 do throw <| IO.userError r.stderr
    IO.println "OK: single-word setInputSignal reduces 2^64 - 1 mod 1009 -> canonical witness 383 and output 388"

/- WASM ABI bounds checks: `setInputSignal` traps (`unreachable`) on out-of-range
indices in contiguous lenient, input-table lenient (reordered private inputs), and
strict modes; `getWitness` traps on indices `>= witnessSize` (including `-1`). -/
#eval! withTools ["node", "wasm-validate"] do
  withTempDir "sem_abi_bounds" fun dir => do
    let ops : List (Operation (F p1009)) :=
      [.witness 1 (.ir [] (.lit #v[.add (.expr (.var ⟨0⟩)) (.expr (.var ⟨1⟩))]))]
    let wasmContig ← match compileModule p1009 2 [] [2] ops 1 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let wasmTable ← match compileModule p1009 2 [] [2] ops 1 (privateInputIdx := [0]) with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let wasmStrict ← match compileModule p1009 2 ["a", "b"] [2] ops 1 with
      | .ok b => pure b | .error e => throw <| IO.userError e
    let pContig := s!"{dir}/bounds_contig.wasm"
    let pTable := s!"{dir}/bounds_table.wasm"
    let pStrict := s!"{dir}/bounds_strict.wasm"
    IO.FS.writeBinFile pContig wasmContig
    IO.FS.writeBinFile pTable wasmTable
    IO.FS.writeBinFile pStrict wasmStrict
    for path in [pContig, pTable, pStrict] do
      let v ← IO.Process.output { cmd := "wasm-validate", args := #[path] }
      unless v.exitCode = 0 do throw <| IO.userError v.stderr
    let hA := fnv1a64 "a"
    let hB := fnv1a64 "b"
    let js := "
const fs = require('node:fs');
const [pContig, pTable, pStrict, haHi, haLo, hbHi, hbLo] = process.argv.slice(1);
function expectTrap(label, fn) {
  let trapped = false;
  try { fn(); } catch (e) {
    if (e instanceof WebAssembly.RuntimeError) trapped = true;
    else throw e;
  }
  if (!trapped) throw Error('expected WebAssembly.RuntimeError trap for: ' + label);
}
for (const [label, path] of [['contiguous', pContig], ['inputTable', pTable]]) {
  const inst = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
  inst.init(0);
  inst.writeSharedRWMemory(0, 3); inst.writeSharedRWMemory(1, 0);
  expectTrap(label + ' setInputSignal(idx=2)', () => inst.setInputSignal(0, 0, 2));
  expectTrap(label + ' setInputSignal(idx=-1)', () => inst.setInputSignal(0, 0, -1));
  expectTrap(label + ' setInputSignal(idx=100)', () => inst.setInputSignal(0, 0, 100));
  // Valid inputs still succeed and compute fresh witness (computedFlag was not clobbered).
  inst.writeSharedRWMemory(0, 3); inst.writeSharedRWMemory(1, 0);
  inst.setInputSignal(0, 0, 0);
  inst.writeSharedRWMemory(0, 4); inst.writeSharedRWMemory(1, 0);
  inst.setInputSignal(0, 0, 1);
  const wSize = inst.getWitnessSize();
  expectTrap(label + ' getWitness(wSize)', () => inst.getWitness(wSize));
  expectTrap(label + ' getWitness(-1)', () => inst.getWitness(-1));
  inst.getWitness(1);
  if ((inst.readSharedRWMemory(0) >>> 0) !== 7)
    throw Error(label + ': expected output 7 after trapped OOB calls');
  inst.getWitness(wSize - 1);
}
{
  const inst = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(pStrict))).exports;
  inst.init(0);
  inst.writeSharedRWMemory(0, 3); inst.writeSharedRWMemory(1, 0);
  expectTrap('strict unknown hash', () => inst.setInputSignal(12345, 67890, 0));
  expectTrap('strict idx=1', () => inst.setInputSignal(Number(haHi) | 0, Number(haLo) | 0, 1));
  expectTrap('strict idx=-1', () => inst.setInputSignal(Number(haHi) | 0, Number(haLo) | 0, -1));
  inst.setInputSignal(Number(haHi) | 0, Number(haLo) | 0, 0);
  inst.writeSharedRWMemory(0, 4); inst.writeSharedRWMemory(1, 0);
  inst.setInputSignal(Number(hbHi) | 0, Number(hbLo) | 0, 0);
  const wSize = inst.getWitnessSize();
  expectTrap('strict getWitness(wSize)', () => inst.getWitness(wSize));
  expectTrap('strict getWitness(-1)', () => inst.getWitness(-1));
  inst.getWitness(1);
  if ((inst.readSharedRWMemory(0) >>> 0) !== 7)
    throw Error('strict: expected output 7 after trapped OOB calls');
}
"
    let r ← IO.Process.output {
      cmd := "node",
      args := #["-e", js, pContig, pTable, pStrict,
        toString (hA >>> 32), toString (hA % 2^32),
        toString (hB >>> 32), toString (hB % 2^32)] }
    unless r.exitCode = 0 do throw <| IO.userError r.stderr
    IO.println "OK: WASM ABI bounds checks trap cleanly on out-of-range setInputSignal and getWitness"

end TestWasmSemantics
