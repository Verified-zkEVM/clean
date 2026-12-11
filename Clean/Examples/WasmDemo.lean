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
# WASM backend demo: `mulAdd`

A tiny circuit with two public inputs `a, b` and one witness `w = a·b + 5`,
compiled end-to-end to the snarkjs toolchain:

1. `mulAdd` is the circuit: `witness` creates the witness variable and `===`
   adds the constraint `w = a·b + 5`.
2. `.operations 2` extracts the flat operation list (offset = 2 public inputs).
3. `compileModule` produces the binary WASM module (Circom 2 witness-calculator ABI),
   with the input names `["a", "b"]` (strict snarkjs key checking) and the
   output witness `[2]` (outputs-first signal layout).
4. `compileR1CS` produces the R1CS constraint system as JSON.
5. The `#eval!` below writes both artifacts to `/tmp`. Then, from the shell:

   ```bash
   wasm-validate /tmp/wasm_demo_circuit.wasm
   snarkjs wtns calculate /tmp/wasm_demo_circuit.wasm \
       /tmp/wasm_demo_input.json /tmp/wasm_demo_witness.wtns
   snarkjs wtns export json /tmp/wasm_demo_witness.wtns /tmp/wasm_demo_witness.json
   ```

   with the standard circom input format — one key per input (unknown keys are
   rejected by the module):

   ```json
   {"a": "3", "b": "4"}
   ```

   For `a = 3, b = 4` the witness is `[1, 17, 3, 4]`: signal 0 is the constant
   signal, signal 1 is the output `w = 3·4 + 5 = 17` (outputs-first layout),
   and signals 2 and 3 are the two inputs `a = 3` and `b = 4`. Symbolic product
   absorption folds the affine part directly into the single quadratic R1CS
   constraint `a·b = w - 5` with no intermediate wire (4 wires, 1 constraint,
   visible in the R1CS JSON).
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

/-!
# The real user flow: defining a `TopLevelCircuit`

`mulAdd` above used the low-level unchecked `compileModule` / `compileR1CSBin`
escape hatch directly. For a deployable verified circuit, define a
`TopLevelCircuit` in `Clean.Backends.Circom.TopLevel` with an explicit
`(PubInput, PrvInput)` boundary:

- `PublicAssumptions` states verifier-checked preconditions on `PubInput` only.
- `ProverAssumptions` states honest-prover preconditions (completeness only; may
  constrain `PrvInput`).
- `soundness` proves `Spec` assuming ONLY `PublicAssumptions` (never `PrvInput`).

Compilation uses dot notation (`top.compile`, `top.toWasm`, `top.toR1CS`,
`top.toR1CSBin`, `top.toR1CSJson`), automatically deriving the prime, limb count
(`defaultNumWords p`), input count, `nPrvInputs = size PrvInput`, and output
variable indices from the Lean types and `ElaboratedCircuit`:

1. Define `poseidon2Private : TopLevelCircuit Specs.Poseidon.F field field field`
   (1 public input + 1 private input) and call
   `poseidon2Private.compile { inputNames := ["pub", "priv"] }`.
   Or wrap an existing all-public gadget with `TopLevelCircuit.ofPublic`.
   One call produces the binary `.wasm` witness module, binary `.r1cs`, and
   extracted `CompiledConstraints` (with lazy `.toR1CSJson` if JSON is also
   wanted), with strict input-name checking and outputs-first signal layout.
2. Run snarkjs — exactly as with `circom`'s output:
   `snarkjs wtns calculate /tmp/poseidon_demo.wasm input.json witness.wtns`,
   with `input.json` = `{"in": "0"}`.

The `#eval!` below writes the artifacts and prints the Lean ground truth
(`Specs.PoseidonOptimized.poseidon params_t2 #v[0]`) so the snarkjs witness can be checked
against it. Because outputs are extracted automatically, the Poseidon output is signal 1,
and the groth16 `public.json` contains `[output, ...publicInputs]` (excluding any
private inputs).

With the binary `.r1cs` the circuit can run through the full proving flow:

```bash
snarkjs r1cs info /tmp/poseidon_demo.r1cs
snarkjs powersoftau new bn128 12 pot12_0000.ptau
snarkjs powersoftau contribute pot12_0000.ptau pot12_0001.ptau --name=clean -e=demo
snarkjs powersoftau prepare phase2 pot12_0001.ptau pot12_final.ptau
snarkjs groth16 setup /tmp/poseidon_demo.r1cs pot12_final.ptau poseidon_0.zkey
snarkjs zkey contribute poseidon_0.zkey poseidon.zkey --name=clean -e=demo
snarkjs zkey export verificationkey poseidon.zkey vkey.json
snarkjs groth16 prove poseidon.zkey /tmp/poseidon_demo_witness.wtns proof.json public.json
snarkjs groth16 verify vkey.json public.json proof.json
```
-/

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

/-!
# BLS12-381 example: verified 2-input Poseidon over the 255-bit scalar field

The same generic Poseidon circuit compiles directly over BLS12-381 (`pBLS12_381`,
4 64-bit limbs, `n8 = 32`, `n32 = 8`) using `Circomlib.Poseidon.BLS12_381.Poseidon2.circuit`
(state width `t = 3`, `R_F = 8`, `R_P = 56`, output variable 490).

```bash
snarkjs r1cs info /tmp/poseidon_bls12_381_demo.r1cs
snarkjs wtns calculate /tmp/poseidon_bls12_381_demo.wasm input.json /tmp/poseidon_bls12_381_witness.wtns
snarkjs wtns check /tmp/poseidon_bls12_381_demo.r1cs /tmp/poseidon_bls12_381_witness.wtns
```
with `input.json` = `{"in0": "1", "in1": "2"}`.
-/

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
