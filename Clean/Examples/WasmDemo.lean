module

public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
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

   For `a = 3, b = 4` the witness is `[1, 17, 3, 4, 12]`: signal 0 is the
   constant signal, signal 1 is the output `w = 3·4 + 5 = 17` (outputs-first
   layout), then the two inputs, then an intermediate (signal 4 = `a·b` = 12)
   induced by the `===` assert: the compiler witnesses the product as its own
   signal so the constraints stay quadratic — `a·b = v4` and `w = v4 + 5`
   (visible in the R1CS JSON).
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
# The real user flow: a packaged `FormalCircuit`

`mulAdd` above was deliberately small. A production circuit — like the
generic Poseidon hash gadget in `Clean.Circomlib.Poseidon` — is packaged as
a `FormalCircuit` with proofs. Compiling it is still just glue:

1. Get its operations from `Circomlib.Poseidon.circuit params_t2`, passing
   `#v[varFromOffset field 0]`, and elaborate them at offset 1.
   The circuit's `main` takes a length-one vector (1 public input); no
   hand-written witness IR anywhere.
2. Compile: `compileModule BN254_PRIME 1 ["in"] [401] ops 4` — one call
   produces the whole witness-generation module (Montgomery multi-word
   arithmetic, all ABI functions, ~200 KB of WASM), with strict input-name
   checking and the output witness (circuit variable 401, signal 402 in the default layout) moved to signal 1
   (outputs-first layout).
3. Run snarkjs — exactly as with `circom`'s output:
   `snarkjs wtns calculate /tmp/poseidon_demo.wasm input.json witness.wtns`,
   with `input.json` = `{"in": "0"}`.

The `#eval!` below writes the module and prints the Lean ground truth
(`Specs.PoseidonOptimized.poseidon params_t2 #v[0]`) so the snarkjs witness can be checked
against it. Because the output is declared via `outputVarIdx`, the Poseidon
output is signal 1, and the groth16 `public.json` correctly contains
`[output, input]`.

With the binary `.r1cs` the circuit can run through the full proving flow:

```bash
snarkjs r1cs info /tmp/poseidon_demo.r1cs
snarkjs powersoftau new bn128 12 pot12_0000.ptau
snarkjs powersoftau contribute pot12_0000.ptau pot12_0001.ptau --name=clean -e=demo
snarkjs powersoftau prepare phase2 pot12_0001.ptau pot12_final.ptau
snarkjs groth16 setup /tmp/poseidon_demo.r1cs pot12_final.ptau poseidon.zkey
snarkjs zkey export verificationkey poseidon.zkey vkey.json
snarkjs groth16 prove poseidon.zkey /tmp/poseidon_demo_witness.wtns proof.json public.json
snarkjs groth16 verify vkey.json public.json proof.json
```
-/

namespace Examples.WasmDemo.Poseidon

/-- Operations of the generic Poseidon gadget at state width 2 (BN254, 1 public input). -/
def poseidonOps : List (Operation Specs.Poseidon.F) :=
  ((Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2).main
    #v[varFromOffset field 0]).operations 1

/-- Compile the whole gadget: 4 limbs of Montgomery arithmetic, all ABI
    functions; input name `"in"`, output witness at variable 401. -/
def poseidonWasm : Except String ByteArray := compileModule Specs.Poseidon.BN254_PRIME 1 ["in"] [401] poseidonOps 4

/-- The gadget's constraints as a binary `.r1cs` (for `groth16 setup`). -/
def poseidonR1CSBin : Except String ByteArray := compileR1CSBin Specs.Poseidon.BN254_PRIME 1 ["in"] [401] poseidonOps 4

#eval! do
  let binary ← match poseidonWasm with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileModule: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_demo.wasm") binary
  let r1cs ← match poseidonR1CSBin with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileR1CSBin: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_demo.r1cs") r1cs
  let expected := Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.params_t2
    #v[(0 : Specs.Poseidon.F)]
  IO.println s!"wrote /tmp/poseidon_demo.wasm ({binary.size} bytes) and /tmp/poseidon_demo.r1cs ({r1cs.size} bytes)"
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

/-- Operations of the verified 2-input BLS12-381 Poseidon gadget (`t = 3`, 2 public inputs). -/
def poseidonOps : List (Operation (F pBLS12_381)) :=
  (Circomlib.Poseidon.BLS12_381.Poseidon2.circuit.main
    #v[varFromOffset field 0, varFromOffset field 1]).operations 2

/-- Compile to binary WASM (4 limbs of Montgomery arithmetic for the 255-bit BLS12-381 prime;
    input names `["in0", "in1"]`, output witness at circuit variable 490). -/
def poseidonWasm : Except String ByteArray :=
  compileModule pBLS12_381 2 ["in0", "in1"] [490] poseidonOps 4

/-- The gadget's constraints as a binary `.r1cs` targeting BLS12-381. -/
def poseidonR1CSBin : Except String ByteArray :=
  compileR1CSBin pBLS12_381 2 ["in0", "in1"] [490] poseidonOps 4

#eval! do
  let binary ← match poseidonWasm with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileModule: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_bls12_381_demo.wasm") binary
  let r1cs ← match poseidonR1CSBin with
    | .ok b => pure b
    | .error e => throw <| IO.userError s!"compileR1CSBin: {e}"
  IO.FS.writeBinFile (System.FilePath.mk "/tmp/poseidon_bls12_381_demo.r1cs") r1cs
  let expected := Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.BLS12_381.params_t3
    #v[(1 : F pBLS12_381), 2]
  IO.println s!"wrote /tmp/poseidon_bls12_381_demo.wasm ({binary.size} bytes) and /tmp/poseidon_bls12_381_demo.r1cs ({r1cs.size} bytes)"
  IO.println s!"Lean ground truth: BLS12-381 poseidon2([1, 2]) = {ZMod.val expected}"

end Examples.WasmDemo.PoseidonBLS12_381
