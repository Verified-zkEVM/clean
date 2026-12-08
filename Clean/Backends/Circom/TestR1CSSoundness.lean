module

public import Clean.Backends.Circom.R1CS
public import Clean.Backends.Circom.R1CSSemantics
public import Clean.Backends.Circom.R1CSSoundness
public import Clean.Backends.Circom.TopLevel
public import Clean.Circuit.Provable
public import Clean.Utils.Field
public import Clean.Utils.FiniteField
public import Clean.Specs.Poseidon
public import Clean.Circomlib.Poseidon
import Mathlib.Tactic.NormNum.Prime

public meta import Clean.Backends.Circom.R1CS
public meta import Clean.Backends.Circom.R1CSSemantics
public meta import Clean.Backends.Circom.R1CSSoundness
public meta import Clean.Backends.Circom.TopLevel
public meta import Clean.Circuit.Provable
public meta import Clean.Utils.Field
public meta import Clean.Utils.FiniteField
public meta import Clean.Specs.Poseidon
public meta import Clean.Circomlib.Poseidon

@[expose] public section

/-!
# R1CS semantics & soundness bridge tests

Verifies:
1. `fieldPrime = FiniteField.size F` enforcement in `prepareCircuitPlanFromFlat`.
2. Instantiation of `TopLevelCircuit.soundness_r1cs` on `Poseidon1` (`t = 2`),
   explicitly binding `.r1cs` signal `1` to the Poseidon output and signal `2` to the input.
3. Instantiation of `TopLevelCircuit.soundness_r1cs` on a split public/private
   `TopLevelCircuit` (`field` pub, `field` prv), explicitly binding signal `1` to output,
   signal `2` to public input, and signal `3` to private input.
4. Instantiation of `compileConstraintsFromPlan_complete`.
5. `snarkjs wtns calculate` + `wtns check` on Poseidon1 compiled via `TopLevelCircuit.compile`.
-/

open Clean
open Backends.Circom

namespace TestR1CSSoundness

private def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

private def hasCommand (cmd : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
  pure (r.exitCode = 0)

/-! ### `fieldPrime = FiniteField.size F` validation -/

abbrev p1009 : ℕ := 1009
instance : Fact p1009.Prime := ⟨by norm_num [p1009]⟩

#eval! ((do
  let ops : List (Operation (F p1009)) := []
  match compileR1CS 1013 0 [] [] ops 1 with
  | .error e =>
    unless hasSubstr e "does not match field size" do
      throw <| IO.userError s!"FAIL: unexpected error for mismatched fieldPrime: {e}"
  | .ok _ =>
    throw <| IO.userError "FAIL: compileR1CS accepted fieldPrime 1013 for F 1009"
  match compileModule 1013 0 [] [] ops 1 with
  | .error e =>
    unless hasSubstr e "does not match field size" do
      throw <| IO.userError s!"FAIL: unexpected error for mismatched fieldPrime in compileModule: {e}"
  | .ok _ =>
    throw <| IO.userError "FAIL: compileModule accepted fieldPrime 1013 for F 1009"
  match compileR1CSBin 1013 0 [] [] ops 1 with
  | .error e =>
    unless hasSubstr e "does not match field size" do
      throw <| IO.userError s!"FAIL: unexpected error for mismatched fieldPrime in compileR1CSSoundness: {e}"
  | .ok _ =>
    throw <| IO.userError "FAIL: compileR1CSBin accepted fieldPrime 1013 for F 1009"
  IO.println "OK: fieldPrime != FiniteField.size F rejected by compileModule/compileR1CS/compileR1CSBin") : IO Unit)

/-! ### `TopLevelCircuit.soundness_r1cs` instantiated on Poseidon1 (`t = 2`, BN254) -/

/-- One-input Poseidon circuit (`t = 2`, BN254) wrapped as a `TopLevelCircuit`. -/
def poseidon1Circuit : TopLevelCircuit Specs.Poseidon.F (fields 1) unit field :=
  TopLevelCircuit.ofPublic (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2)

/-- Any witness `w` satisfying Poseidon1's exported R1CS constraints satisfies
`poseidon1Circuit.Spec` directly on `.r1cs` signal `2` (public input `#v[w 2]`) and
signal `1` (output `w 1`), with header prime `BN254_PRIME`, `nOutputs = 1`,
`nPubInputs = 1`, `nPrvInputs = 0`. -/
example {cc : CompiledConstraints Specs.Poseidon.F}
    (h : poseidon1Circuit.toR1CS {} = .ok cc)
    {w : ℕ → Specs.Poseidon.F} (hw : Sat w cc.constraints)
    (hA : poseidon1Circuit.PublicAssumptions #v[w 2]) :
    cc.fieldPrime = Specs.Poseidon.BN254_PRIME ∧
    cc.nOutputs = 1 ∧
    cc.nPubInputs = 1 ∧
    cc.nPrvInputs = 0 ∧
    poseidon1Circuit.Spec #v[w 2] () (w 1) := by
  have hreadIn : readSignals (fields 1) w (1 + size field) = #v[w 2] := by
    ext i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  have hreadOut : readSignals field w 1 = w 1 := rfl
  have hA' : poseidon1Circuit.PublicAssumptions (readSignals (fields 1) w (1 + size field)) := by
    rwa [hreadIn]
  have hres := TopLevelCircuit.soundness_r1cs poseidon1Circuit h hw hA'
  rw [hreadIn, hreadOut] at hres
  exact hres

/-! ### `TopLevelCircuit.soundness_r1cs` instantiated on a split public/private circuit -/

def splitMulCircuit : TopLevelCircuit (F p1009) field field field where
  main := fun (pub, prv) => do
    let out <== pub * prv
    return out
  Spec := fun pub prv out => out = pub * prv
  soundness := by
    circuit_proof_start
    subst h_input
    simp_all
  completeness := by
    circuit_proof_start
    simp_all

/-- Any witness `w` satisfying `splitMulCircuit`'s exported R1CS constraints satisfies
`w 1 = w 2 * w 3` (signal 1 = output, signal 2 = public input, signal 3 = private input). -/
example {cc : CompiledConstraints (F p1009)}
    (h : splitMulCircuit.toR1CS {} = .ok cc)
    {w : ℕ → F p1009} (hw : Sat w cc.constraints) :
    cc.fieldPrime = p1009 ∧
    cc.nOutputs = 1 ∧
    cc.nPubInputs = 1 ∧
    cc.nPrvInputs = 1 ∧
    w 1 = w 2 * w 3 :=
  TopLevelCircuit.soundness_r1cs splitMulCircuit h hw trivial

/-! ### `compileConstraintsFromPlan_complete` instantiation -/

example {plan : CircuitPlan (F p1009)} {cc : CompiledConstraints (F p1009)}
    (hplan : prepareCircuitPlanFromFlat "test" p1009 1 [] [] [] 1 = .ok plan)
    (hcc : compileConstraintsFromPlan plan = .ok cc)
    (env : Environment (F p1009)) (henv : ConstraintsHoldFlat env plan.flatOps) :
    ∃ w : ℕ → F p1009, Sat w cc.constraints ∧
      ∀ v sig, signalOfVar plan.vm v = .ok sig → w sig = env.get v :=
  compileConstraintsFromPlan_complete (prepareCircuitPlanFromFlat_valid hplan).1 hcc henv

/-! ### Poseidon1 end-to-end snarkjs check via `TopLevelCircuit.compile` -/

#eval! ((do
  if !(← hasCommand "snarkjs") then
    IO.println "SKIP: Poseidon1 snarkjs witness check (snarkjs not installed)"
    return
  let compiled ← match poseidon1Circuit.compile { inputNames := ["in"] } with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"FAIL: Poseidon1 compile: {e}"
  let wasmPath := "/tmp/test_r1cs_m1_poseidon1.wasm"
  let r1csPath := "/tmp/test_r1cs_m1_poseidon1.r1cs"
  let inPath := "/tmp/test_r1cs_m1_poseidon1_input.json"
  let wtnsPath := "/tmp/test_r1cs_m1_poseidon1.wtns"
  IO.FS.writeBinFile wasmPath compiled.wasm
  IO.FS.writeBinFile r1csPath compiled.r1csBin
  for input in ["0", "1", "5"] do
    IO.FS.writeFile inPath ("{\"in\": \"" ++ input ++ "\"}")
    let calcOut ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", wasmPath, inPath, wtnsPath] }
    unless calcOut.exitCode == 0 do
      throw <| IO.userError s!"FAIL: Poseidon1({input}) wtns calculate: {calcOut.stderr}"
    let checkOut ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", r1csPath, wtnsPath] }
    unless checkOut.exitCode == 0 && hasSubstr checkOut.stdout "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL: Poseidon1({input}) witness rejected:\n{checkOut.stdout}{checkOut.stderr}"
  IO.println "OK: Poseidon1 compiled via TopLevelCircuit.compile passes snarkjs wtns check (in = 0, 1, 5)") : IO Unit)

end TestR1CSSoundness
