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

/-! Tests for R1CS export soundness, completeness, symbolic product absorption, and deduplication. -/

open Clean
open Backends.Circom

namespace TestR1CSSoundness

private def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

private def hasCommand (cmd : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
  pure (r.exitCode = 0)

private def withTempDir {α : Type} (tag : String) (action : String → IO α) : IO α := do
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let dir := s!"/tmp/clean_r1cs_sound_{tag}_{pid}_{ts}"
  IO.FS.createDirAll (System.FilePath.mk dir)
  try
    action dir
  finally
    try IO.FS.removeDirAll (System.FilePath.mk dir) catch _ => pure ()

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
  withTempDir "poseidon1" fun dir => do
    let compiled ← match poseidon1Circuit.compile { inputNames := ["in"] } with
      | .ok c => pure c
      | .error e => throw <| IO.userError s!"FAIL: Poseidon1 compile: {e}"
    let wasmPath := s!"{dir}/poseidon1.wasm"
    let r1csPath := s!"{dir}/poseidon1.r1cs"
    let inPath := s!"{dir}/poseidon1_input.json"
    let wtnsPath := s!"{dir}/poseidon1.wtns"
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

example {c : CompiledCircuit Specs.Poseidon.F}
    (h : poseidon1Circuit.compile { inputNames := ["in"], optLevel := .O2 } = .ok c)
    {w : ℕ → Specs.Poseidon.F} (hw : Sat w c.constraints.constraints)
    (hA : poseidon1Circuit.PublicAssumptions #v[w 2]) :
    poseidon1Circuit.Spec #v[w 2] () (w 1) := by
  have hreadIn : readSignals (fields 1) w (1 + size field) = #v[w 2] := by
    ext i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rfl
  have hreadOut : readSignals field w 1 = w 1 := rfl
  have hA' : poseidon1Circuit.PublicAssumptions (readSignals (fields 1) w (1 + size field)) := by
    rwa [hreadIn]
  obtain ⟨_, _, _, _, _, hspec⟩ := TopLevelCircuit.soundness_compile_opt poseidon1Circuit h hw hA'
  rw [hreadIn, hreadOut] at hspec
  exact hspec

/-! ### Symbolic product absorption, edge cases, and canonical dedup -/

#eval! ((do
  -- 1. Poseidon1 (`params_t2`) lowers to 401 constraints / 403 wires at `--O0`.
  let cc ← match poseidon1Circuit.toR1CS { inputNames := ["in"] } with
    | .ok c => pure c
    | .error e => throw <| IO.userError s!"FAIL Poseidon1: {e}"
  if cc.constraints.length ≠ 401 || cc.nVars ≠ 403 then
    throw <| IO.userError
      s!"FAIL Poseidon1 counts: got {cc.constraints.length} constraints / {cc.nVars} wires, expected 401 / 403"
  -- 2. Constant-false assert `0 === 1` emits `unsatRow = ([], [], [(0, 1)])`.
  let opsUnsat : List (FlatOperation (F p1009)) := [.assert (.const 1)]
  let planUnsat ← match prepareCircuitPlanFromFlat "test" p1009 0 [] [] opsUnsat 1 with
    | .ok p => pure p | .error e => throw <| IO.userError s!"FAIL unsat plan: {e}"
  let ccUnsat ← match compileConstraintsFromPlan planUnsat with
    | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL unsat cc: {e}"
  if ccUnsat.constraints ≠ [unsatRow] then
    throw <| IO.userError s!"FAIL unsatRow: expected [unsatRow], got {ccUnsat.constraints.length} rows"
  -- 3. `0 * x === 0` drops cleanly and `scaleLinComb 0` emits no zero-coeff terms.
  let opsZero : List (FlatOperation (F p1009)) := [.assert (.mul (.const 0) (.var ⟨0⟩))]
  let planZero ← match prepareCircuitPlanFromFlat "test" p1009 1 [] [] opsZero 1 with
    | .ok p => pure p | .error e => throw <| IO.userError s!"FAIL zero plan: {e}"
  let ccZero ← match compileConstraintsFromPlan planZero with
    | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL zero cc: {e}"
  if !ccZero.constraints.isEmpty then
    throw <| IO.userError s!"FAIL 0*x=0: expected 0 constraints, got {ccZero.constraints.length}"
  if !(scaleLinComb (0 : F p1009) [(1, 7), (2, 3)]).isEmpty then
    throw <| IO.userError "FAIL scaleLinComb 0 produced non-empty LC"
  -- 4. Duplicate asserts deduplicate to 1 constraint.
  let dupAssert : FlatOperation (F p1009) :=
    .assert (.add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.mul (.const (-1)) (.var ⟨2⟩)))
  let planDup ← match prepareCircuitPlanFromFlat "test" p1009 3 [] [] [dupAssert, dupAssert, dupAssert] 1 with
    | .ok p => pure p | .error e => throw <| IO.userError s!"FAIL dup plan: {e}"
  let ccDup ← match compileConstraintsFromPlan planDup with
    | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL dup cc: {e}"
  if ccDup.constraints.length ≠ 1 then
    throw <| IO.userError s!"FAIL dedup: expected 1 constraint, got {ccDup.constraints.length}"
  IO.println "OK: Poseidon1 (401 constraints / 403 wires), unsatRow, zero-scale, and O(M) dedup") : IO Unit)

/-! ### Absorbing defining rows in WASM + R1CS (`nw = 1` and BN254 `nw = 4`) -/

#eval! ((do
  if !(← hasCommand "wasm-validate") || !(← hasCommand "snarkjs") then
    IO.println "SKIP: absorbing defining row snarkjs check (tools not installed)"
    return
  withTempDir "absorb_bn254" fun dir => do
    -- `(a*b + 5) * (c*d + 7) === z` exercises absorbing defining rows `k = la*lb - restLc`
    -- where intermediate operands themselves carry constant/linear terms.
    let bnP := Specs.Poseidon.BN254_PRIME
    let lhs : Expression Specs.Poseidon.F := .add (.mul (.var ⟨0⟩) (.var ⟨1⟩)) (.const 5)
    let rhs : Expression Specs.Poseidon.F := .add (.mul (.var ⟨2⟩) (.var ⟨3⟩)) (.const 7)
    let opsBn : List (Operation Specs.Poseidon.F) :=
      [.assert (.add (.mul lhs rhs) (.mul (.const (-1)) (.var ⟨4⟩)))]
    -- Test on BN254 (`numWords = 4`): (3*4 + 5) * (5*6 + 7) = 17 * 37 = 629
    let wasmBn ← match compileModule bnP 5 ["a", "b", "c", "d", "z"] [] opsBn 4 with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL BN254 wasm: {e}"
    let r1csBn ← match compileR1CSBin bnP 5 ["a", "b", "c", "d", "z"] [] opsBn 4 with
      | .ok b => pure b | .error e => throw <| IO.userError s!"FAIL BN254 r1cs: {e}"
    let wp := s!"{dir}/absorb_bn254.wasm"
    let rp := s!"{dir}/absorb_bn254.r1cs"
    let ip := s!"{dir}/absorb_bn254_in.json"
    let tp := s!"{dir}/absorb_bn254.wtns"
    IO.FS.writeBinFile wp wasmBn
    IO.FS.writeBinFile rp r1csBn
    IO.FS.writeFile ip "{\"a\": \"3\", \"b\": \"4\", \"c\": \"5\", \"d\": \"6\", \"z\": \"629\"}"
    let v ← IO.Process.output { cmd := "wasm-validate", args := #[wp] }
    unless v.exitCode == 0 do throw <| IO.userError s!"FAIL BN254 wasm-validate: {v.stderr}"
    let wtnsCalc ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", wp, ip, tp] }
    unless wtnsCalc.exitCode == 0 do throw <| IO.userError s!"FAIL BN254 wtns calculate: {wtnsCalc.stderr}"
    let chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", rp, tp] }
    unless chk.exitCode == 0 && hasSubstr chk.stdout "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL BN254 wtns check: {chk.stdout}{chk.stderr}"
    IO.println "OK: absorbing defining rows ((a*b+5)*(c*d+7)===z) pass wasm-validate + snarkjs wtns check on BN254") : IO Unit)

end TestR1CSSoundness
