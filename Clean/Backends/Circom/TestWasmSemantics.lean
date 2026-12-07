module

public import Clean.Backends.Circom.TestWasmCompile

public meta import Clean.Backends.Circom.TestWasmCompile

open Clean

@[expose] public section

/-!
Positive conformance checks for the WASM backend. These check the intended
semantics of the corrected implementation; they do not run an old compiler or
construct proofs against a different constraint relation.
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
    "/tmp/wasm_semantics_vectors.wasm" (Lean.Json.mkObj [("in", Lean.Json.str (toString input))]).compress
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
      let wit ← compileAndWitness p1009 0 [] [] ops nw
        "/tmp/wasm_semantics_u64.wasm" "{}"
      let q := ((UInt64.ofNat x) / (UInt64.ofNat y)).toNat
      let r := ((UInt64.ofNat x) % (UInt64.ofNat y)).toNat
      unless wit = [1, q, r, q + r] do
        throw <| IO.userError "UInt64 arithmetic conformance mismatch"
  IO.println "OK: UInt64 arithmetic agrees with Lean evaluation"

/- Test field arithmetic independently of circuit encoding, against integer
modular arithmetic. Use a full-width modulus and canonical boundary residues to check
the final reduction carry. -/
#eval! withTools ["node", "wasm-validate"] do
  let p := 2^128 - 159
  let nw := 2
  let funcs := (genMultiWordArith p nw).map fun f =>
    if f.name = "$fadd" then { f with exportName := some "add" }
    else if f.name = "$fmul" then { f with exportName := some "mul" }
    else f
  let wasm ← match Binary.Module.toBinary { funcs } with
    | .ok b => pure b
    | .error e => throw <| IO.userError e
  let path := "/tmp/wasm_semantics_arithmetic.wasm"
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
  let path := "/tmp/wasm_semantics_bls12_381_arith.wasm"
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
      "/tmp/wasm_semantics_bls_bits255.wasm"
      (Lean.Json.mkObj [("in", Lean.Json.str (toString input))]).compress
    let expected := [1, input] ++ ((List.range 255).map fun i => (input >>> i) % 2)
    unless wit = expected do
      throw <| IO.userError s!"BLS12-381 bitsOf 255 mismatch for input={input}"
  IO.println "OK: BLS12-381 bitsOf 255 preserves all 255 bits across 2^254 and r - 1"

/- BLS12-381 (255-bit scalar field, numWords = 4) multi-word arithmetic conformance
against integer modular arithmetic at canonical boundary residues. -/
#eval! withTools ["node", "wasm-validate"] do
  let p := BLS12_381.scalarFieldSize
  let nw := defaultNumWords p
  unless nw = 4 do
    throw <| IO.userError s!"BLS12-381 expected defaultNumWords = 4, got {nw}"
  let funcs := (genMultiWordArith p nw).map fun f =>
    if f.name = "$fadd" then { f with exportName := some "add" }
    else if f.name = "$fmul" then { f with exportName := some "mul" }
    else if f.name = "$finv" then { f with exportName := some "inv" }
    else f
  let wasm ← match Binary.Module.toBinary { funcs } with
    | .ok b => pure b
    | .error e => throw <| IO.userError e
  let path := "/tmp/wasm_semantics_bls12381_arith.wasm"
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
const samples = [0n, 1n, 2n, (1n << 254n), p - 2n, p - 1n];
for (const x of samples) {
  const a = limbs(x * R % p);
  for (const y of samples) {
    const b = limbs(y * R % p);
    if (value(wasm.add(...a, ...b)) !== ((x + y) % p) * R % p) throw Error('BLS12-381 add mismatch');
    if (value(wasm.mul(...a, ...b)) !== ((x * y) % p) * R % p) throw Error('BLS12-381 mul mismatch');
  }
  if (x !== 0n) {
    const invMont = wasm.inv(...a);
    const prod = value(wasm.mul(...a, ...invMont));
    if (prod !== R) throw Error('BLS12-381 inv mismatch');
  }
}
"
  let result ← IO.Process.output {
    cmd := "node", args := #["-e", js, path, toString p, toString nw] }
  unless result.exitCode = 0 do
    throw <| IO.userError result.stderr
  IO.println "OK: BLS12-381 (255-bit) add/mul/inv agree with modular arithmetic"

/- Contiguous (looped) and non-contiguous (unrolled) mapRange agree with Lean evaluation
on both single-word and BN254 multi-word fields. -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := Specs.Poseidon.BN254_PRIME
  let ops : List (Operation Specs.Poseidon.F) :=
    [.witness 8 (.ir [] (.mapRange 8 (.add (.expr (.var ⟨0⟩)) (.ofU64 .idx))))]
  -- 1. Contiguous (no outputVars): triggers the WASM loop path
  let witLoop ← compileAndWitness p 1 ["x"] [] ops 4
    "/tmp/wasm_semantics_maprange_loop.wasm" "{\"x\": \"100\"}"
  let v1 ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/wasm_semantics_maprange_loop.wasm"] }
  unless v1.exitCode = 0 do throw <| IO.userError v1.stderr
  let expectedLoop := [1, 100] ++ ((List.range 8).map fun i => 100 + i)
  unless witLoop = expectedLoop do
    throw <| IO.userError s!"looped mapRange mismatch: got {witLoop}, expected {expectedLoop}"
  -- 2. Non-contiguous outputVars ([3, 1]): triggers the unrolled fallback path
  let witUnroll ← compileAndWitness p 1 ["x"] [3, 1] ops 4
    "/tmp/wasm_semantics_maprange_unroll.wasm" "{\"x\": \"100\"}"
  let v2 ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/wasm_semantics_maprange_unroll.wasm"] }
  unless v2.exitCode = 0 do throw <| IO.userError v2.stderr
  -- Signal 0 = 1, signal 1 = var 3 (102), signal 2 = var 1 (100), signal 3 = input x (100),
  -- then remaining witnesses vars 2, 4, 5, 6, 7, 8 => [101, 103, 104, 105, 106, 107]
  let expectedUnroll := [1, 102, 100, 100, 101, 103, 104, 105, 106, 107]
  unless witUnroll = expectedUnroll do
    throw <| IO.userError s!"unrolled mapRange mismatch: got {witUnroll}, expected {expectedUnroll}"
  IO.println "OK: mapRange (looped and unrolled) agrees with Lean evaluation"

/- Full 256-bit `bitsOf` on 255-bit BLS12-381 exercises bit extraction across all 4 limbs
and beyond bit 254 (bit 255 is always 0 since val < 2^255). -/
#eval! withTools ["wasm-validate", "snarkjs"] do
  let p := BLS12_381.scalarFieldSize
  let x := p - 1  -- has set bits across all 4 64-bit limbs, bit 255 = 0
  let ops : List (Operation (F p)) :=
    [.witness 256 (.ir [] (.bitsOf (.expr (.var ⟨0⟩))))]
  let wit ← compileAndWitness p 1 ["x"] [] ops 4
    "/tmp/wasm_semantics_bls12381_bitsof.wasm" (String.intercalate "" ["{\"x\": \"", toString x, "\"}"])
  let v ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/wasm_semantics_bls12381_bitsof.wasm"] }
  unless v.exitCode = 0 do throw <| IO.userError v.stderr
  let expected := [1, x] ++ ((List.range 256).map fun i => (x >>> i) % 2)
  unless wit = expected do
    throw <| IO.userError "BLS12-381 256-bit bitsOf mismatch"
  IO.println "OK: BLS12-381 256-bit bitsOf matches across all 4 limbs"

end TestWasmSemantics
