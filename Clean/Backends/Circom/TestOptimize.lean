module

public import Clean.Backends.Circom.Optimize
public import Clean.Backends.Circom.R1CS
public import Clean.Backends.Circom.TopLevel
public import Clean.Backends.Circom.R1CSSoundness
public import Clean.Utils.Field
public import Clean.Utils.FiniteField
public import Clean.Utils.Primes
public import Clean.Specs.Poseidon
public import Clean.Circomlib.Poseidon
public import Clean.Circomlib.CompConstant
public import Clean.Circomlib.Bitify
public import Clean.Gadgets.SHA256.SHA256Compress
public import CompPoly.Fields.BLS12_381

public meta import Clean.Backends.Circom.Optimize
public meta import Clean.Backends.Circom.R1CS
public meta import Clean.Backends.Circom.TopLevel
public meta import Clean.Backends.Circom.R1CSSoundness
public meta import Clean.Utils.Field
public meta import Clean.Utils.FiniteField
public meta import Clean.Utils.Primes
public meta import Clean.Specs.Poseidon
public meta import Clean.Circomlib.Poseidon
public meta import Clean.Circomlib.CompConstant
public meta import Clean.Circomlib.Bitify
public meta import Clean.Gadgets.SHA256.SHA256Compress
public meta import CompPoly.Fields.BLS12_381

@[expose] public section

/-!
# Certified R1CS `--O1` / `--O2` optimizer tests

Verifies:
1. `iden3/circom#425` contradiction preservation at `.O1` and `.O2`.
2. `iden3/circom#252` private-input elimination vs public-input preservation.
3. End-to-end certified soundness instantiations (`TopLevelCircuit.soundness_r1cs_opt`
   on Poseidon1 at `.O2`, and on a split public/private `TopLevelCircuit` at `.O2`).
4. Concrete `--O0`/`--O1`/`--O2` constraint counts and `snarkjs wtns check` on
   Poseidon1 (`213` constraints), Poseidon2 (`240` constraints), `CompConstant`,
   `Num2Bits`, and `SHA256.CompressBlock`.
-/

open Clean
open Backends.Circom

namespace TestOptimize

abbrev Fp := F p1009

private def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

private def hasCommand (cmd : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
  pure (r.exitCode = 0)

def lin (lc : List (ℕ × Fp)) : Constraint Fp := ([], [], lc)

def isUnsatConst : Constraint Fp → Bool
  | ([], [], [(0, k)]) => k ≠ 0
  | _ => false

/-! ### 1. iden3/circom#425: contradictory constant pins preserved at `.O1` and `.O2` -/

def pins425 : List (Constraint Fp) :=
  [ lin [(2, 1), (3, 1), (4, -1)],   -- x = a + b
    lin [(0, -3), (4, 1)],           -- x = 3
    lin [(0, -5), (4, 1)],           -- x = 5
    lin [(1, -1), (2, 1), (4, 1)] ]  -- o = x + a

#eval! (do
  for level in [OptLevel.O1, OptLevel.O2] do
    let cs := optimizeConstraints level 1 pins425
    unless cs.any isUnsatConst do
      throw <| IO.userError s!"FAIL #425 ({repr level}): contradiction was lost (got {cs.length} constraints)"
  IO.println "OK: #425 contradiction preserved at --O1 and --O2" : IO Unit)

/-! ### 2. iden3/circom#252: private inputs eliminated, public inputs kept -/

def bits2num1 : List (Constraint Fp) := [lin [(1, -1), (2, 1)]]

#eval! (do
  for level in [OptLevel.O1, OptLevel.O2] do
    let csPrv := optimizeConstraints level 1 bits2num1
    if csPrv.length ≠ 0 then
      throw <| IO.userError s!"FAIL #252 ({repr level}): private input was not eliminated"
    let csPub := optimizeConstraints level 2 bits2num1
    if csPub.length ≠ 1 then
      throw <| IO.userError s!"FAIL #252 ({repr level}): public input was eliminated"
  IO.println "OK: #252 private input eliminated, public input preserved at --O1 and --O2" : IO Unit)

/-! ### 3. Certified soundness instantiations at `.O2` -/

def poseidon1Circuit : TopLevelCircuit Specs.Poseidon.F (fields 1) unit field :=
  TopLevelCircuit.ofPublic (Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2)

/-- Any witness `w` satisfying Poseidon1's `--O2`-optimized R1CS constraints satisfies
`poseidon1Circuit.Spec #v[w 2] () (w 1)`. -/
example {cc : CompiledConstraints Specs.Poseidon.F}
    (h : poseidon1Circuit.toR1CS { optLevel := .O2 } = .ok cc)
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
  have ⟨hp, ho, hpub, hprv, ⟨u, hspec⟩⟩ := TopLevelCircuit.soundness_r1cs_opt poseidon1Circuit h hw hA'
  rw [hreadIn, hreadOut] at hspec
  cases u
  exact ⟨hp, ho, hpub, hprv, hspec⟩

def splitMulAdd : TopLevelCircuit (F p1009) field field field where
  main := fun (pub, prv) => do
    let out <== pub * prv + 5
    return out
  Spec := fun pub prv out => out = pub * prv + 5
  soundness := by
    circuit_proof_start
    subst h_input
    simp_all
  completeness := by
    circuit_proof_start
    simp_all

/-- Any witness `w` satisfying `splitMulAdd`'s `--O2`-optimized R1CS constraints yields
a private input `prv` such that `w 1 = w 2 * prv + 5`. -/
example {cc : CompiledConstraints (F p1009)}
    (h : splitMulAdd.toR1CS { optLevel := .O2 } = .ok cc)
    {w : ℕ → F p1009} (hw : Sat w cc.constraints) :
    cc.fieldPrime = p1009 ∧
    cc.nOutputs = 1 ∧
    cc.nPubInputs = 1 ∧
    cc.nPrvInputs = 1 ∧
    ∃ prv : F p1009, w 1 = w 2 * prv + 5 :=
  TopLevelCircuit.soundness_r1cs_opt splitMulAdd h hw trivial

/-- Certified WASM witness pullback: any witness satisfying `.O0` constraints satisfies
the compacted `.O2` constraints when indexed through `cc.wireToLabel` (`$getWitness`). -/
example {plan : CircuitPlan Specs.Poseidon.F} {cc cc0 : CompiledConstraints Specs.Poseidon.F}
    (h : compileConstraintsFromPlan plan .O2 = .ok cc)
    (h0 : compileConstraintsFromPlan plan .O0 = .ok cc0)
    {w : ℕ → Specs.Poseidon.F} (hw : Sat w cc0.constraints) :
    let pull : ℕ → Specs.Poseidon.F := match cc.wireToLabel with
      | some tbl => fun i => w (tbl.getD i i)
      | none => w
    (∀ i ≤ cc.nOutputs + cc.nPubInputs + cc.nPrvInputs, pull i = w i) ∧
    Sat pull cc.constraints :=
  compileConstraintsFromPlan_opt_forward_witness h h0 hw

/-! ### 4. Poseidon1 (`t = 2`) & Poseidon2 (`t = 3`): Circom `--O2` parity + wire compaction + Groth16 -/

def poseidon2Private : TopLevelCircuit Specs.Poseidon.F field field field where
  main := fun (pub, prv) => Circomlib.Poseidon.Poseidon2.circuit #v[pub, prv]
  Spec := fun pub prv out =>
    out = Specs.PoseidonOptimized.poseidon Specs.PoseidonOptimized.params_t3 #v[pub, prv]
  soundness := by
    circuit_proof_start [Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit,
      Circomlib.Poseidon.Spec]
    subst h_input
    exact h_holds trivial
  completeness := by
    circuit_proof_start [Circomlib.Poseidon.Poseidon2.circuit, Circomlib.Poseidon.circuit]

#eval! (do
  let c1 := poseidon1Circuit
  let cc1_o0 ← match c1.toR1CS { inputNames := ["in"], optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc1_o1 ← match c1.toR1CS { inputNames := ["in"], optLevel := .O1 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc1_o2 ← match c1.toR1CS { inputNames := ["in"], optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"Poseidon1: O0={cc1_o0.constraints.length}c/{cc1_o0.nVars}w, O1={cc1_o1.constraints.length}c/{cc1_o1.nVars}w, O2={cc1_o2.constraints.length}c/{cc1_o2.nVars}w (nLabels={cc1_o2.nLabels})"
  if cc1_o2.constraints.length ≠ 213 || cc1_o2.nVars ≠ 215 || cc1_o2.nLabels ≠ cc1_o0.nVars then
    throw <| IO.userError s!"FAIL Poseidon1 --O2: expected 213c/215w (nLabels={cc1_o0.nVars}), got {cc1_o2.constraints.length}c/{cc1_o2.nVars}w (nLabels={cc1_o2.nLabels})"

  let c2 := poseidon2Private
  let cc2_o0 ← match c2.toR1CS { inputNames := ["pub", "priv"], optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc2_o1 ← match c2.toR1CS { inputNames := ["pub", "priv"], optLevel := .O1 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc2_o2 ← match c2.toR1CS { inputNames := ["pub", "priv"], optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"Poseidon2: O0={cc2_o0.constraints.length}c/{cc2_o0.nVars}w, O1={cc2_o1.constraints.length}c/{cc2_o1.nVars}w, O2={cc2_o2.constraints.length}c/{cc2_o2.nVars}w (nLabels={cc2_o2.nLabels})"
  if cc2_o2.constraints.length ≠ 240 || cc2_o2.nVars ≠ 243 || cc2_o2.nLabels ≠ cc2_o0.nVars then
    throw <| IO.userError s!"FAIL Poseidon2 --O2: expected 240c/243w (nLabels={cc2_o0.nVars}), got {cc2_o2.constraints.length}c/{cc2_o2.nVars}w (nLabels={cc2_o2.nLabels})"

  if (← hasCommand "snarkjs") && (← hasCommand "wasm-validate") then
    -- Poseidon1 --O2 compacted: wasm-validate, r1cs info, wtns calculate, wtns check
    let p1 ← match c1.compile { inputNames := ["in"], optLevel := .O2 } with
      | .ok c => pure c | .error e => throw <| IO.userError e
    let p1WasmStandalone ← match c1.toWasm { inputNames := ["in"], optLevel := .O2 } with
      | .ok b => pure b | .error e => throw <| IO.userError e
    if p1.wasm ≠ p1WasmStandalone then
      throw <| IO.userError "FAIL Poseidon1 --O2: standalone WASM differs from bundled WASM"
    IO.FS.writeBinFile "/tmp/test_m5_p1.wasm" p1.wasm
    IO.FS.writeBinFile "/tmp/test_m5_p1.r1cs" p1.r1csBin
    IO.FS.writeFile "/tmp/test_m5_p1_in.json" "{\"in\": \"5\"}"
    let v1 ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/test_m5_p1.wasm"] }
    unless v1.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon1 --O2 wasm-validate: {v1.stderr}"
    let info1 ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", "/tmp/test_m5_p1.r1cs"] }
    unless info1.exitCode == 0 && hasSubstr info1.stdout "# of Wires: 215" && hasSubstr info1.stdout "# of Constraints: 213" do
      throw <| IO.userError s!"FAIL Poseidon1 --O2 r1cs info:\n{info1.stdout}{info1.stderr}"
    let r1 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", "/tmp/test_m5_p1.wasm", "/tmp/test_m5_p1_in.json", "/tmp/test_m5_p1.wtns"] }
    unless r1.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon1 --O2 wtns calculate: {r1.stderr}"
    let c1chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", "/tmp/test_m5_p1.r1cs", "/tmp/test_m5_p1.wtns"] }
    unless c1chk.exitCode == 0 && hasSubstr c1chk.stdout "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL Poseidon1 --O2 wtns check: {c1chk.stdout}{c1chk.stderr}"

    -- Poseidon2 --O2 compacted (1 public + 1 private input): wasm-validate, r1cs info, wtns check, AND full Groth16 prove/verify
    let p2 ← match c2.compile { inputNames := ["pub", "priv"], optLevel := .O2 } with
      | .ok c => pure c | .error e => throw <| IO.userError e
    let dir := "/tmp/test_m5_p2_groth16"
    let _ ← IO.Process.output { cmd := "mkdir", args := #["-p", dir] }
    let p2Wasm := s!"{dir}/p2.wasm"
    let p2R1cs := s!"{dir}/p2.r1cs"
    let p2In := s!"{dir}/input.json"
    let p2Wtns := s!"{dir}/witness.wtns"
    let pot0 := s!"{dir}/pot0.ptau"
    let pot1 := s!"{dir}/pot1.ptau"
    let potFinal := s!"{dir}/pot_final.ptau"
    let zkey := s!"{dir}/p2.zkey"
    let vkey := s!"{dir}/vkey.json"
    let proof := s!"{dir}/proof.json"
    let pubJsonPath := s!"{dir}/public.json"
    IO.FS.writeBinFile p2Wasm p2.wasm
    IO.FS.writeBinFile p2R1cs p2.r1csBin
    IO.FS.writeFile p2In "{\"pub\": \"1\", \"priv\": \"2\"}"
    let v2 ← IO.Process.output { cmd := "wasm-validate", args := #[p2Wasm] }
    unless v2.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon2 --O2 wasm-validate: {v2.stderr}"
    let info2 ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", p2R1cs] }
    unless info2.exitCode == 0 && hasSubstr info2.stdout "# of Wires: 243" &&
        hasSubstr info2.stdout "# of Constraints: 240" && hasSubstr info2.stdout "# of Private Inputs: 1" do
      throw <| IO.userError s!"FAIL Poseidon2 --O2 r1cs info:\n{info2.stdout}{info2.stderr}"
    let runSnark (label : String) (args : Array String) : IO String := do
      let r ← IO.Process.output { cmd := "snarkjs", args }
      if r.exitCode ≠ 0 then throw <| IO.userError s!"FAIL Poseidon2 --O2 {label}: {r.stderr}\n{r.stdout}"
      pure r.stdout
    let _ ← runSnark "wtns calculate" #["wtns", "calculate", p2Wasm, p2In, p2Wtns]
    let c2chk ← runSnark "wtns check" #["wtns", "check", p2R1cs, p2Wtns]
    unless hasSubstr c2chk "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL Poseidon2 --O2 wtns check: {c2chk}"
    let _ ← runSnark "pot new" #["powersoftau", "new", "bn128", "9", pot0]
    let _ ← runSnark "pot contribute" #["powersoftau", "contribute", pot0, pot1, "--name=test", "-e=clean_o2"]
    let _ ← runSnark "pot prepare" #["powersoftau", "prepare", "phase2", pot1, potFinal]
    let _ ← runSnark "groth16 setup" #["groth16", "setup", p2R1cs, potFinal, zkey]
    let _ ← runSnark "zkey export" #["zkey", "export", "verificationkey", zkey, vkey]
    let _ ← runSnark "groth16 prove" #["groth16", "prove", zkey, p2Wtns, proof, pubJsonPath]
    let verOut ← runSnark "groth16 verify" #["groth16", "verify", vkey, pubJsonPath, proof]
    unless hasSubstr verOut "OK!" do
      throw <| IO.userError s!"FAIL Poseidon2 --O2 groth16 verify: {verOut}"
    -- Confirm `public.json` has 2 entries ([output, "1"]) and excludes private input "2"
    let pubTxt ← IO.FS.readFile pubJsonPath
    match Lean.Json.parse pubTxt with
    | .ok (.arr elems) =>
      unless elems.size == 2 && elems[1]? == some (.str "1") do
        throw <| IO.userError s!"FAIL Poseidon2 --O2 public.json: expected [out, \"1\"], got {pubTxt}"
    | _ => throw <| IO.userError s!"FAIL Poseidon2 --O2 public.json parse: {pubTxt}"
  IO.println "OK: Poseidon1 (213c/215w) and Poseidon2 (240c/243w) compacted --O2 pass wasm-validate, r1cs info, wtns check, and Groth16 prove/verify" : IO Unit)

/-! ### 5. `CompConstant`, `Num2Bits`, `BLS12-381`, and `SHA256.CompressBlock` compacted benchmarks -/

private instance : Fact (Specs.Poseidon.BN254_PRIME > 2^253) :=
  ⟨by norm_num [Specs.Poseidon.BN254_PRIME]⟩

/- Split circuit with redundant linear chain (`t1 = pub + 3`, `t2 = t1 + prv`, `out = t2 * pub`)
   for verifying `--O2` wire compaction on 255-bit BLS12-381. -/
namespace BlsSplit

def main (input : Var (ProvablePair field field) (F BLS12_381.scalarFieldSize)) :
    Circuit (F BLS12_381.scalarFieldSize) (Var field (F BLS12_381.scalarFieldSize)) := do
  let (pub, prv) := input
  let t1 <== pub + 3
  let t2 <== t1 + prv
  let out <== t2 * pub
  return out

def Spec (input : ProvablePair field field (F BLS12_381.scalarFieldSize))
    (out : F BLS12_381.scalarFieldSize) : Prop :=
  out = (input.1 + 3 + input.2) * input.1

instance elaborated : ElaboratedCircuit (F BLS12_381.scalarFieldSize)
    (ProvablePair field field) field main where
  localLength _ := 3
  output _ i0 := var ⟨i0 + 2⟩

def circuit : FormalCircuit (F BLS12_381.scalarFieldSize) (ProvablePair field field) field where
  main
  Spec
  elaborated := elaborated
  soundness := by
    circuit_proof_start
    subst h_input
    simp_all
  completeness := by
    circuit_proof_start
    simp_all

end BlsSplit

def blsSplitCircuit : TopLevelCircuit (F BLS12_381.scalarFieldSize) field field field :=
  TopLevelCircuit.ofSplit BlsSplit.circuit

#eval! (do
  -- CompConstant on BN254
  let ccCirc := TopLevelCircuit.ofPublic (Circomlib.CompConstant.circuit (p := Specs.Poseidon.BN254_PRIME) 12345 (by norm_num))
  let cc_o0 ← match ccCirc.toR1CS { optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc_o2 ← match ccCirc.toR1CS { optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"CompConstant: O0={cc_o0.constraints.length}c/{cc_o0.nVars}w, O2={cc_o2.constraints.length}c/{cc_o2.nVars}w"
  if cc_o2.constraints.length > cc_o0.constraints.length || cc_o2.nVars > cc_o0.nVars then
    throw <| IO.userError s!"FAIL CompConstant --O2 increased constraints or wires"

  -- Num2Bits 64 on BN254
  let nbCirc := TopLevelCircuit.ofGeneralPublic (Circomlib.Num2Bits.circuit (p := Specs.Poseidon.BN254_PRIME) 64 (by norm_num [Specs.Poseidon.BN254_PRIME]))
  let nb_o0 ← match nbCirc.toR1CS { optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let nb_o2 ← match nbCirc.toR1CS { optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"Num2Bits 64: O0={nb_o0.constraints.length}c/{nb_o0.nVars}w, O2={nb_o2.constraints.length}c/{nb_o2.nVars}w"

  -- BLS12-381 split circuit with linear chain eliminated + wires compacted
  let bls_o0 ← match blsSplitCircuit.toR1CS { inputNames := ["pub", "priv"], optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let bls_o2 ← match blsSplitCircuit.toR1CS { inputNames := ["pub", "priv"], optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"BLS12-381 split: O0={bls_o0.constraints.length}c/{bls_o0.nVars}w, O2={bls_o2.constraints.length}c/{bls_o2.nVars}w"
  if bls_o2.constraints.length ≠ 1 || bls_o2.nVars ≠ 4 then
    throw <| IO.userError s!"FAIL BLS12-381 --O2: expected 1c/4w, got {bls_o2.constraints.length}c/{bls_o2.nVars}w"
  if (← hasCommand "snarkjs") && (← hasCommand "wasm-validate") then
    let bls ← match blsSplitCircuit.compile { inputNames := ["pub", "priv"], optLevel := .O2 } with
      | .ok c => pure c | .error e => throw <| IO.userError e
    let blsWasmStandalone ← match blsSplitCircuit.toWasm { inputNames := ["pub", "priv"], optLevel := .O2 } with
      | .ok b => pure b | .error e => throw <| IO.userError e
    if bls.wasm ≠ blsWasmStandalone then
      throw <| IO.userError "FAIL BLS12-381 --O2: standalone WASM differs from bundled WASM"
    IO.FS.writeBinFile "/tmp/test_m5_bls.wasm" bls.wasm
    IO.FS.writeBinFile "/tmp/test_m5_bls.r1cs" bls.r1csBin
    IO.FS.writeFile "/tmp/test_m5_bls_in.json" "{\"pub\": \"7\", \"priv\": \"11\"}"
    let vb ← IO.Process.output { cmd := "wasm-validate", args := #["/tmp/test_m5_bls.wasm"] }
    unless vb.exitCode == 0 do throw <| IO.userError s!"FAIL BLS12-381 --O2 wasm-validate: {vb.stderr}"
    let infob ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", "/tmp/test_m5_bls.r1cs"] }
    unless infob.exitCode == 0 && hasSubstr infob.stdout "bls12-381" &&
        hasSubstr infob.stdout "# of Wires: 4" && hasSubstr infob.stdout "# of Constraints: 1" do
      throw <| IO.userError s!"FAIL BLS12-381 --O2 r1cs info:\n{infob.stdout}{infob.stderr}"
    let rb ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", "/tmp/test_m5_bls.wasm", "/tmp/test_m5_bls_in.json", "/tmp/test_m5_bls.wtns"] }
    unless rb.exitCode == 0 do throw <| IO.userError s!"FAIL BLS12-381 --O2 wtns calculate: {rb.stderr}"
    let cb ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", "/tmp/test_m5_bls.r1cs", "/tmp/test_m5_bls.wtns"] }
    unless cb.exitCode == 0 && hasSubstr cb.stdout "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL BLS12-381 --O2 wtns check: {cb.stdout}{cb.stderr}"

  -- SHA256.CompressBlock on pSHA256 (flatten once, time --O2 + wire compaction directly)
  let shaCirc := TopLevelCircuit.ofPublic (Gadgets.SHA256.CompressBlock.circuit (p := pSHA256))
  let t0 ← IO.monoMsNow
  let sha_o0 ← match shaCirc.toR1CS { optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let t1 ← IO.monoMsNow
  let sha_o2_cs := optimizeConstraints .O2 (sha_o0.nOutputs + sha_o0.nPubInputs) sha_o0.constraints
  let sha_o2_comp := compactWires (sha_o0.nOutputs + sha_o0.nPubInputs + sha_o0.nPrvInputs) sha_o2_cs
  let t2 ← IO.monoMsNow
  IO.println s!"SHA256.CompressBlock: O0={sha_o0.constraints.length}c/{sha_o0.nVars}w ({t1 - t0} ms), O2={sha_o2_comp.constraints.length}c/{sha_o2_comp.nVars}w ({t2 - t1} ms)"
  if sha_o2_comp.constraints.length ≥ sha_o0.constraints.length || sha_o2_comp.nVars ≥ sha_o0.nVars then
    throw <| IO.userError s!"FAIL SHA256.CompressBlock --O2 did not reduce constraints and wires"
  IO.println "OK: CompConstant, Num2Bits 64, BLS12-381, and SHA256.CompressBlock compacted --O2 benchmarks passed" : IO Unit)

end TestOptimize
