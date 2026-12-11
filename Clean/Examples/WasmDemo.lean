module

public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Clean.Backends.Circom.TopLevel
public import Clean.Circuit.Basic
public import Clean.Circuit.Provable
public import Clean.Gadgets.Equality
public import Clean.Utils.Field
public import Clean.Utils.Primes
public import Clean.Utils.PairingPrimes
public import Clean.Specs.Poseidon
public import Clean.Circomlib.Poseidon
public import Clean.Specs.PoseidonOptimized

public meta import Clean.Backends.Circom.Compile
public meta import Clean.Backends.Circom.R1CS
public meta import Clean.Backends.Circom.TopLevel
public meta import Clean.Circuit.Basic
public meta import Clean.Circuit.Provable
public meta import Clean.Gadgets.Equality
public meta import Clean.Utils.Field
public meta import Clean.Utils.Primes
public meta import Clean.Utils.PairingPrimes
public meta import Clean.Specs.Poseidon
public meta import Clean.Circomlib.Poseidon
public meta import Clean.Specs.PoseidonOptimized

open Clean

@[expose] public section

/-!
End-to-end WASM and R1CS compilation demos for the Circom/snarkjs backend:
a low-level `mulAdd` circuit, a BN254 `TopLevelCircuit` Poseidon2 example with
public/private inputs, and a BLS12-381 Poseidon2 example.
-/

open Backends.Circom

namespace Examples.WasmDemo

/-- Two inputs `a, b`; witness `w = a·b + 5`, constrained to equal `a·b + 5`. -/
def mulAdd (a b : Expression (F p1009)) : Circuit (F p1009) (Expression (F p1009)) := do
  let w ← witness (.expr (a * b + 5))
  w === a * b + 5
  return w

/-- Circuit operations with the two public inputs at variables 0 and 1;
    the witness `w` is circuit variable 2 (the output). -/
def ops : List (Operation (F p1009)) :=
  (mulAdd (varFromOffset field 0) (varFromOffset field 1)).operations 2

/-- Compile to binary WASM (single-word: `p1009 ≤ 2^32`), with strict input
    names `["a", "b"]` and the output witness `[2]` (outputs-first layout). -/
def wasm : Except String ByteArray := compileModule p1009 2 ["a", "b"] [2] ops 1

/-- Compile the R1CS constraints to JSON. -/
def r1csJson : Except String String := compileR1CS p1009 2 ["a", "b"] [2] ops 1

/-- Compile the R1CS constraints to the binary `.r1cs` format (for
    `snarkjs r1cs info`, `groth16 setup`, ...). -/
def r1csBin : Except String ByteArray := compileR1CSBin p1009 2 ["a", "b"] [2] ops 1

#eval! do
  let binary ← match wasm with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileModule: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/wasm_demo_circuit.wasm") binary
  let r1cs ← match r1csJson with
    | .ok s => pure s
    | .error e => throw <| IO.userError s!"compileR1CS: {e}"
  IO.FS.writeFile (System.FilePath.mk "/tmp/wasm_demo_circuit.r1cs.json") r1cs
  let bin ← match r1csBin with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileR1CSBin: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/wasm_demo_circuit.r1cs") bin
  IO.println s!"wrote /tmp/wasm_demo_circuit.wasm ({binary.size} bytes), .r1cs.json and .r1cs ({bin.size} bytes)"

end Examples.WasmDemo

/-! ## `TopLevelCircuit` BN254 Poseidon demo -/

namespace Examples.WasmDemo.Poseidon

/-- Idiomatic `TopLevelCircuit` definition: BN254 Poseidon2 with 1 public input
    and 1 private input (`nPubInputs = 1`, `nPrvInputs = 1`).
    `public.json` includes `[hash, pub]` and hides `priv`. -/
def poseidon2Private : TopLevelCircuit Specs.Poseidon.F field field field where
  main := fun (pub, prv) =>
    Circomlib.Poseidon.Poseidon2.circuit #v[pub, prv]
  Spec := fun pub prv out =>
    out = Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.params_t3 #v[pub, prv]
  soundness := by
    circuit_proof_start [Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit,
      Circomlib.Poseidon.Spec]
    subst h_input
    exact h_holds
  completeness := by
    circuit_proof_start [Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit]

/-- Compile `poseidon2Private` via dot notation: automatically derives
    `BN254_PRIME`, `numWords = 4`, `nPubInputs = 1`, `nPrvInputs = 1`, and the
    output variable index. -/
def poseidon2PrivateCompiled : Except String (CompiledCircuit Specs.Poseidon.F) :=
  poseidon2Private.compile { inputNames := ["pub", "priv"] }

/-- Convenience wrapper for an existing all-public gadget (`TopLevelCircuit.ofPublic`):
    automatically derives `BN254_PRIME`, `numWords = 4`, `numInputs = 1`, and
    `outputVarIdx = [401]`. -/
def poseidonCompiled : Except String (CompiledCircuit Specs.Poseidon.F) :=
  (TopLevelCircuit.ofPublic (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2)).compile
    { inputNames := ["in"] }

#eval! do
  let compiled ← match poseidonCompiled with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"TopLevelCircuit.compile: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_demo.wasm") compiled.wasm
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_demo.r1cs") compiled.r1csBin
  let expected := Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.params_t2
    #v[(0 : Specs.Poseidon.F)]
  IO.println s!"wrote /tmp/poseidon_demo.wasm ({compiled.wasm.size} bytes) and /tmp/poseidon_demo.r1cs ({compiled.r1csBin.size} bytes)"
  IO.println s!"Lean ground truth: poseidon1(0) = {ZMod.val expected}"

end Examples.WasmDemo.Poseidon

/-! ## BLS12-381 Poseidon2 demo -/

namespace Examples.WasmDemo.PoseidonBLS12_381

/-- All-public top-level BLS12-381 Poseidon2 circuit (`t = 3`, 2 public inputs). -/
def poseidonTop : TopLevelCircuit (F pBLS12_381) (fields 2) unit field :=
  TopLevelCircuit.ofPublic Circomlib.Poseidon.BLS12_381.Poseidon2.circuit

/-- Compile to binary WASM (4 limbs of Montgomery arithmetic for the 255-bit BLS12-381 prime;
    input names `["in0", "in1"]`, output witness automatically resolved to variable 490). -/
def poseidonWasm : Except String ByteArray :=
  poseidonTop.toWasm { inputNames := ["in0", "in1"] }

/-- The gadget's constraints as a binary `.r1cs` targeting BLS12-381. -/
def poseidonR1CSBin : Except String ByteArray :=
  poseidonTop.toR1CSBin { inputNames := ["in0", "in1"] }

#eval! do
  let binary ← match poseidonWasm with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"TopLevelCircuit.toWasm: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_bls12_381_demo.wasm") binary
  let r1cs ← match poseidonR1CSBin with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"TopLevelCircuit.toR1CSBin: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_bls12_381_demo.r1cs") r1cs
  let expected := Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.BLS12_381.params_t3
    #v[(1 : F pBLS12_381), 2]
  IO.println s!"wrote /tmp/poseidon_bls12_381_demo.wasm ({binary.size} bytes) and /tmp/poseidon_bls12_381_demo.r1cs ({r1cs.size} bytes)"
  IO.println s!"Lean ground truth: BLS12-381 poseidon2([1, 2]) = {ZMod.val expected}"

end Examples.WasmDemo.PoseidonBLS12_381
