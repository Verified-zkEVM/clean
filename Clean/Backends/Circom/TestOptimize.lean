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

/-! Tests for certified R1CS `--O1` / `--O2` optimization and monotone wire compaction. -/

open Clean
open Backends.Circom

namespace TestOptimize

abbrev Fp := F p1009

private def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

private def hasCommand (cmd : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
  pure (r.exitCode = 0)

private def withTempDir {α : Type} (tag : String) (action : String → IO α) : IO α := do
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let dir := s!"/tmp/clean_opt_{tag}_{pid}_{ts}"
  IO.FS.createDirAll (System.FilePath.mk dir)
  try
    action dir
  finally
    try IO.FS.removeDirAll (System.FilePath.mk dir) catch _ => pure ()

def lin (lc : List (ℕ × Fp)) : Constraint Fp := ([], [], lc)

def isUnsatConst : Constraint Fp → Bool
  | ([], [], [(0, k)]) => k ≠ 0
  | _ => false

private def isStrictAscLC {F : Type} : LinComb F → Bool
  | [] => true
  | [_] => true
  | (i, _) :: (j, c) :: rest => i < j && isStrictAscLC ((j, c) :: rest)

private def allLCsStrictAsc {F : Type} (cs : List (Constraint F)) : Bool :=
  cs.all fun (a, b, c) => isStrictAscLC a && isStrictAscLC b && isStrictAscLC c

private def isStrictAscArray (arr : Array ℕ) : Bool :=
  (List.range (arr.size - 1)).all fun i => arr[i]! < arr[i + 1]!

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
    exact h_holds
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
  unless allLCsStrictAsc cc1_o2.constraints do
    throw <| IO.userError "FAIL Poseidon1 --O2: unsorted LC wire indices"
  if let some tbl := cc1_o2.wireToLabel then
    unless isStrictAscArray tbl do
      throw <| IO.userError "FAIL Poseidon1 --O2: wireToLabel is not strictly ascending"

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
  unless allLCsStrictAsc cc2_o2.constraints do
    throw <| IO.userError "FAIL Poseidon2 --O2: unsorted LC wire indices"
  if let some tbl := cc2_o2.wireToLabel then
    unless isStrictAscArray tbl do
      throw <| IO.userError "FAIL Poseidon2 --O2: wireToLabel is not strictly ascending"

  if (← hasCommand "snarkjs") && (← hasCommand "wasm-validate") then
    withTempDir "poseidon_o2" fun dir => do
      -- Poseidon1 --O2 compacted: wasm-validate, r1cs info, wtns calculate, wtns check
      let p1 ← match c1.compile { inputNames := ["in"], optLevel := .O2 } with
        | .ok c => pure c | .error e => throw <| IO.userError e
      let p1WasmStandalone ← match c1.toWasm { inputNames := ["in"], optLevel := .O2 } with
        | .ok b => pure b | .error e => throw <| IO.userError e
      if p1.wasm ≠ p1WasmStandalone then
        throw <| IO.userError "FAIL Poseidon1 --O2: standalone WASM differs from bundled WASM"
      let p1Wasm := s!"{dir}/p1.wasm"
      let p1R1cs := s!"{dir}/p1.r1cs"
      let p1In := s!"{dir}/p1_in.json"
      let p1Wtns := s!"{dir}/p1.wtns"
      IO.FS.writeBinFile p1Wasm p1.wasm
      IO.FS.writeBinFile p1R1cs p1.r1csBin
      IO.FS.writeFile p1In "{\"in\": \"5\"}"
      let v1 ← IO.Process.output { cmd := "wasm-validate", args := #[p1Wasm] }
      unless v1.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon1 --O2 wasm-validate: {v1.stderr}"
      let info1 ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", p1R1cs] }
      unless info1.exitCode == 0 && hasSubstr info1.stdout "# of Wires: 215" && hasSubstr info1.stdout "# of Constraints: 213" do
        throw <| IO.userError s!"FAIL Poseidon1 --O2 r1cs info:\n{info1.stdout}{info1.stderr}"
      let r1 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", p1Wasm, p1In, p1Wtns] }
      unless r1.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon1 --O2 wtns calculate: {r1.stderr}"
      let c1chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", p1R1cs, p1Wtns] }
      unless c1chk.exitCode == 0 && hasSubstr c1chk.stdout "WITNESS IS CORRECT" do
        throw <| IO.userError s!"FAIL Poseidon1 --O2 wtns check: {c1chk.stdout}{c1chk.stderr}"

      -- Poseidon2 --O2 compacted (1 public + 1 private input): wasm-validate, r1cs info, wtns check, AND full Groth16 prove/verify
      let p2 ← match c2.compile { inputNames := ["pub", "priv"], optLevel := .O2 } with
        | .ok c => pure c | .error e => throw <| IO.userError e
      let p2Wasm := s!"{dir}/p2.wasm"
      let p2R1cs := s!"{dir}/p2.r1cs"
      let p2In := s!"{dir}/input.json"
      let p2Wtns := s!"{dir}/witness.wtns"
      let pot0 := s!"{dir}/pot0.ptau"
      let pot1 := s!"{dir}/pot1.ptau"
      let potFinal := s!"{dir}/pot_final.ptau"
      let zkey0 := s!"{dir}/p2_0.zkey"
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
      let _ ← runSnark "groth16 setup" #["groth16", "setup", p2R1cs, potFinal, zkey0]
      let _ ← runSnark "zkey contribute" #["zkey", "contribute", zkey0, zkey, "-e=clean-ci-test"]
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
      IO.println "OK: Poseidon1 (213c/215w) and Poseidon2 (240c/243w) compacted --O2 pass wasm-validate, r1cs info, wtns check, and Groth16 prove/verify"
  else
    IO.println "OK: Poseidon1 (213c/215w) and Poseidon2 (240c/243w) compacted --O2 counts (snarkjs/wasm-validate skipped)" : IO Unit)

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

def circuit : TopLevelCircuit (F BLS12_381.scalarFieldSize) field field field :=
  letI : ProvableType (ProvablePair field field) := ProvablePair.instance
  { main
    elaborated := {
      localLength _ := 3
      output _ i0 := var ⟨i0 + 2⟩
    }
    Spec := fun pub prv out => out = (pub + 3 + prv) * pub
    soundness := by
      circuit_proof_start
      subst h_input
      simp_all
    completeness := by
      circuit_proof_start
      simp_all }

end BlsSplit

def blsSplitCircuit : TopLevelCircuit (F BLS12_381.scalarFieldSize) field field field :=
  BlsSplit.circuit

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
  if nb_o2.constraints.length ≠ 65 || nb_o2.nVars ≠ 66 then
    throw <| IO.userError s!"FAIL Num2Bits 64 --O2: expected 65c/66w, got {nb_o2.constraints.length}c/{nb_o2.nVars}w"

  -- BLS12-381 split circuit with linear chain eliminated + wires compacted
  let bls_o0 ← match blsSplitCircuit.toR1CS { inputNames := ["pub", "priv"], optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let bls_o2 ← match blsSplitCircuit.toR1CS { inputNames := ["pub", "priv"], optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"BLS12-381 split: O0={bls_o0.constraints.length}c/{bls_o0.nVars}w, O2={bls_o2.constraints.length}c/{bls_o2.nVars}w"
  if bls_o2.constraints.length ≠ 1 || bls_o2.nVars ≠ 4 then
    throw <| IO.userError s!"FAIL BLS12-381 --O2: expected 1c/4w, got {bls_o2.constraints.length}c/{bls_o2.nVars}w"
  if (← hasCommand "snarkjs") && (← hasCommand "wasm-validate") then
    withTempDir "bls_o2" fun dir => do
      let bls ← match blsSplitCircuit.compile { inputNames := ["pub", "priv"], optLevel := .O2 } with
        | .ok c => pure c | .error e => throw <| IO.userError e
      let blsWasmStandalone ← match blsSplitCircuit.toWasm { inputNames := ["pub", "priv"], optLevel := .O2 } with
        | .ok b => pure b | .error e => throw <| IO.userError e
      if bls.wasm ≠ blsWasmStandalone then
        throw <| IO.userError "FAIL BLS12-381 --O2: standalone WASM differs from bundled WASM"
      let blsWasm := s!"{dir}/bls.wasm"
      let blsR1cs := s!"{dir}/bls.r1cs"
      let blsIn := s!"{dir}/bls_in.json"
      let blsWtns := s!"{dir}/bls.wtns"
      IO.FS.writeBinFile blsWasm bls.wasm
      IO.FS.writeBinFile blsR1cs bls.r1csBin
      IO.FS.writeFile blsIn "{\"pub\": \"7\", \"priv\": \"11\"}"
      let vb ← IO.Process.output { cmd := "wasm-validate", args := #[blsWasm] }
      unless vb.exitCode == 0 do throw <| IO.userError s!"FAIL BLS12-381 --O2 wasm-validate: {vb.stderr}"
      let infob ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", blsR1cs] }
      unless infob.exitCode == 0 && hasSubstr infob.stdout "bls12-381" &&
          hasSubstr infob.stdout "# of Wires: 4" && hasSubstr infob.stdout "# of Constraints: 1" do
        throw <| IO.userError s!"FAIL BLS12-381 --O2 r1cs info:\n{infob.stdout}{infob.stderr}"
      let rb ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", blsWasm, blsIn, blsWtns] }
      unless rb.exitCode == 0 do throw <| IO.userError s!"FAIL BLS12-381 --O2 wtns calculate: {rb.stderr}"
      let cb ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", blsR1cs, blsWtns] }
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
  unless allLCsStrictAsc sha_o2_comp.constraints do
    throw <| IO.userError "FAIL SHA256.CompressBlock --O2: unsorted LC wire indices after compactWires"
  unless isStrictAscArray sha_o2_comp.wireToOrig do
    throw <| IO.userError "FAIL SHA256.CompressBlock --O2: wireToOrig is not strictly ascending"
  -- Regression: higher original wire (t2 = 8) appearing before lower wire (t1 = 5) in row 1
  -- (`t2 * prv = t1; (t1 + t2) * pub = out`, nFixed = 3) must stay strictly sorted after compactWires.
  let outOfOrderRows : List (Constraint Fp) :=
    [ ([(8, 1)], [(3, 1)], [(5, 1)]),
      ([(5, 1), (8, 1)], [(2, 1)], [(1, 1)]) ]
  let compOoO := compactWires 3 outOfOrderRows
  if compOoO.wireToOrig.toList ≠ [0, 1, 2, 3, 5, 8] then
    throw <| IO.userError s!"FAIL monotone compactWires: expected wireToOrig [0, 1, 2, 3, 5, 8], got {compOoO.wireToOrig.toList}"
  unless allLCsStrictAsc compOoO.constraints && isStrictAscArray compOoO.wireToOrig do
    throw <| IO.userError "FAIL monotone compactWires: out-of-order multi-row case produced unsorted LCs or wire2label"
  let hasExternalTools := (← hasCommand "snarkjs") && (← hasCommand "wasm-validate")
  if hasExternalTools then
    IO.println "OK: CompConstant, Num2Bits 64, BLS12-381 (snarkjs+wasm-validate), monotone compactWires, and SHA256.CompressBlock compacted --O2 benchmarks passed"
  else
    IO.println "OK: CompConstant, Num2Bits 64, BLS12-381 counts, monotone compactWires, and SHA256.CompressBlock compacted --O2 benchmarks passed (snarkjs/wasm-validate skipped)" : IO Unit)

/-! ### 6. Round-1 `lowerAssert` linear classification, lenient+`privateInputIdx`, `FormalAssertion` (`nPubInputs = 0`, `nOutputs = 0`), and JSON `map` -/

/- Circuit with an eliminable linear chain and a surviving internal witness so `--O2`
   produces a non-identity `wireToLabel` map (`nVars < nLabels`). -/
namespace LinChainQuad

def main (input : Var (ProvablePair field field) Specs.Poseidon.F) :
    Circuit Specs.Poseidon.F (Var field Specs.Poseidon.F) := do
  let (a, b) := input
  let t1 <== a + 3
  let t2 <== t1 + b
  let sq <== t2 * b
  let out <== sq * b
  return out

def Spec (input : ProvablePair field field Specs.Poseidon.F) (out : Specs.Poseidon.F) : Prop :=
  out = ((input.1 + 3 + input.2) * input.2) * input.2

instance elaborated : ElaboratedCircuit Specs.Poseidon.F (ProvablePair field field) field main where
  localLength _ := 4
  output _ i0 := var ⟨i0 + 3⟩

def circuit : FormalCircuit Specs.Poseidon.F (ProvablePair field field) field where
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

end LinChainQuad

def linChainQuadCircuit : FormalCircuit Specs.Poseidon.F (ProvablePair field field) field :=
  LinChainQuad.circuit

/- `FormalAssertion` (`nOutputs = 0`) with an eliminable linear witness and a surviving
   quadratic witness, compiled with `nPubInputs = 0` and `nPrvInputs = 2`. -/
namespace AssertProdEq

def main (input : Var (ProvablePair field field) Specs.Poseidon.F) : Circuit Specs.Poseidon.F Unit := do
  let (a, b) := input
  let t1 <== a + 2
  let sq <== t1 * b
  sq * b === 18

def Spec (input : ProvablePair field field Specs.Poseidon.F) : Prop :=
  ((input.1 + 2) * input.2) * input.2 = 18

instance elaborated : ElaboratedCircuit Specs.Poseidon.F (ProvablePair field field) unit main where
  localLength _ := 2
  output _ _ := ()

def circuit : FormalAssertion Specs.Poseidon.F (ProvablePair field field) where
  main
  Spec
  elaborated := elaborated
  soundness := by
    circuit_proof_start
    subst h_input
    obtain ⟨h1, h2, h3⟩ := h_holds
    rw [h2, h1] at h3
    exact h3
  completeness := by
    circuit_proof_start
    subst h_input
    simp_all

end AssertProdEq

def assertProdEq : FormalAssertion Specs.Poseidon.F (ProvablePair field field) :=
  AssertProdEq.circuit

private def parseJsonMap (jsonStr : String) : IO (List Nat) := do
  match Lean.Json.parse jsonStr with
  | .error e => throw <| IO.userError s!"JSON parse error: {e}"
  | .ok j =>
    match j.getObjVal? "map" with
    | .error e => throw <| IO.userError s!"JSON missing \"map\": {e}"
    | .ok (.arr elems) =>
      elems.toList.mapM fun el =>
        match el.getNat? with
        | .ok n => pure n
        | .error e => throw <| IO.userError s!"JSON \"map\" element not Nat: {e}"
    | .ok other => throw <| IO.userError s!"JSON \"map\" not an array: {other}"

#eval! (do
  -- 6a. Round-1 `lowerAssert` linear form `(lc, [(0, 1)], [])` is classified as linear by
  -- `normRows` / `reorderForO2` / `countOccs` (zero `qOcc` for signals only in linear rows).
  let rawLinRows : List (Constraint Fp) :=
    [ ([(2, 1), (3, -1)], [(0, 1)], []),
      ([(3, 1), (4, 1), (5, -1)], [(0, 1)], []) ]
  let (qRaw, tRaw) := countOccs rawLinRows
  if qRaw.getD 3 0 ≠ 0 || tRaw.getD 3 0 ≠ 2 then
    throw <| IO.userError s!"FAIL countOccs on lowerAssert linear rows: qOcc(3)={qRaw.getD 3 0}, tOcc(3)={tRaw.getD 3 0}"
  let normed := normRows rawLinRows
  let (qNorm, _) := countOccs normed
  if qNorm.getD 3 0 ≠ 0 then
    throw <| IO.userError s!"FAIL countOccs on normRows: qOcc(3)={qNorm.getD 3 0}"
  let reord := reorderForO2 normed
  match reord with
  | [([], [], lc1), ([], [], lc2)] =>
    if lc1.length ≠ 2 || lc2.length ≠ 3 then
      throw <| IO.userError s!"FAIL reorderForO2 on normRows: lengths {lc1.length}, {lc2.length}"
  | _ => throw <| IO.userError "FAIL reorderForO2 on normRows: expected two canonical linear rows"

  -- 6b. Lenient mode (`inputNames := []`) + non-empty `privateInputIdx := [0]` at `--O2`
  -- (both `inputTableSegment` and `wireTableSegment` coexist in WASM linear memory),
  -- plus JSON `"map"` verification against compacted `wireToLabel`.
  let lenInputVar : Var (ProvablePair field field) Specs.Poseidon.F :=
    varFromOffset (ProvablePair field field) 0
  let lenFlatOps := Operations.toFlat ((linChainQuadCircuit.main lenInputVar).operations 2)
  let lenPlan ← match prepareCircuitPlanFromFlat "test_lenient_o2" Specs.Poseidon.BN254_PRIME 2 [] [5]
      lenFlatOps (defaultNumWords Specs.Poseidon.BN254_PRIME) (privateInputIdx := [0]) with
    | .ok p => pure p | .error e => throw <| IO.userError e
  let lenCC ← match compileConstraintsFromPlan lenPlan .O2 with
    | .ok c => pure c | .error e => throw <| IO.userError e
  if lenCC.constraints.length ≠ 2 || lenCC.nVars ≠ 5 || lenCC.nLabels ≠ 7 ||
      lenCC.nOutputs ≠ 1 || lenCC.nPubInputs ≠ 1 || lenCC.nPrvInputs ≠ 1 then
    throw <| IO.userError s!"FAIL lenient+privateInputIdx --O2 layout: {lenCC.constraints.length}c/{lenCC.nVars}w/{lenCC.nLabels}l"
  let lenMap ← parseJsonMap lenCC.toJson
  if lenMap ≠ [0, 1, 2, 3, 6] then
    throw <| IO.userError s!"FAIL lenient+privateInputIdx --O2 JSON map: expected [0, 1, 2, 3, 6], got {lenMap}"

  -- 6c. `FormalAssertion` wrapped via `TopLevelCircuit.ofAssertionPrivate`
  -- (`nOutputs = 0`, `nPubInputs = 0`, `nPrvInputs = 2`) at `--O2`, including JSON `"map"` check.
  let assertTop := TopLevelCircuit.ofAssertionPrivate assertProdEq
  let assertOpts : TopLevelOptions := { inputNames := ["a", "b"], optLevel := .O2 }
  let assertCC ← match assertTop.toR1CS assertOpts with
    | .ok c => pure c | .error e => throw <| IO.userError e
  if assertCC.constraints.length ≠ 2 || assertCC.nVars ≠ 4 || assertCC.nLabels ≠ 5 ||
      assertCC.nOutputs ≠ 0 || assertCC.nPubInputs ≠ 0 || assertCC.nPrvInputs ≠ 2 then
    throw <| IO.userError s!"FAIL FormalAssertion --O2 layout: {assertCC.constraints.length}c/{assertCC.nVars}w/{assertCC.nLabels}l"
  let assertMap ← parseJsonMap assertCC.toJson
  if assertMap ≠ [0, 1, 2, 4] then
    throw <| IO.userError s!"FAIL FormalAssertion --O2 JSON map: expected [0, 1, 2, 4], got {assertMap}"

  if (← hasCommand "snarkjs") && (← hasCommand "wasm-validate") then
    withTempDir "edge_o2" fun dir => do
      -- End-to-end WASM + R1CS for lenient + `privateInputIdx` at `--O2`
      let lenWasmBytes ← match compileModuleFromPlan [] lenPlan lenCC.wireToLabel with
        | .ok b => pure b | .error e => throw <| IO.userError e
      let lenWasm := s!"{dir}/lenient_prv.wasm"
      let lenR1cs := s!"{dir}/lenient_prv.r1cs"
      let lenIn := s!"{dir}/lenient_prv_in.json"
      let lenWtns := s!"{dir}/lenient_prv.wtns"
      let lenWtnsJson := s!"{dir}/lenient_prv_wtns.json"
      IO.FS.writeBinFile lenWasm lenWasmBytes
      IO.FS.writeBinFile lenR1cs lenCC.toBin
      -- var 0 = 4 (private -> signal 3), var 1 = 3 (public -> signal 2), sq = 30 (wire 4), out = 90 (signal 1)
      IO.FS.writeFile lenIn "{\"in\": [\"4\", \"3\"]}"
      let vLen ← IO.Process.output { cmd := "wasm-validate", args := #[lenWasm] }
      unless vLen.exitCode == 0 do throw <| IO.userError s!"FAIL lenient+prv --O2 wasm-validate: {vLen.stderr}"
      let infoLen ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", lenR1cs] }
      unless infoLen.exitCode == 0 && hasSubstr infoLen.stdout "# of Wires: 5" &&
          hasSubstr infoLen.stdout "# of Constraints: 2" && hasSubstr infoLen.stdout "# of Labels: 7" &&
          hasSubstr infoLen.stdout "# of Public Inputs: 1" && hasSubstr infoLen.stdout "# of Private Inputs: 1" do
        throw <| IO.userError s!"FAIL lenient+prv --O2 r1cs info:\n{infoLen.stdout}{infoLen.stderr}"
      let calcLen ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", lenWasm, lenIn, lenWtns] }
      unless calcLen.exitCode == 0 do throw <| IO.userError s!"FAIL lenient+prv --O2 wtns calculate: {calcLen.stderr}"
      let chkLen ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", lenR1cs, lenWtns] }
      unless chkLen.exitCode == 0 && hasSubstr chkLen.stdout "WITNESS IS CORRECT" do
        throw <| IO.userError s!"FAIL lenient+prv --O2 wtns check: {chkLen.stdout}{chkLen.stderr}"
      let expLen ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "export", "json", lenWtns, lenWtnsJson] }
      unless expLen.exitCode == 0 do throw <| IO.userError s!"FAIL lenient+prv --O2 wtns export json: {expLen.stderr}"
      let lenWitTxt ← IO.FS.readFile lenWtnsJson
      match Lean.Json.parse lenWitTxt with
      | .ok (.arr elems) =>
        let strs := elems.toList.filterMap (fun e => e.getStr?.toOption)
        if strs ≠ ["1", "90", "3", "4", "30"] then
          throw <| IO.userError s!"FAIL lenient+prv --O2 witness: expected [1, 90, 3, 4, 30], got {strs}"
      | _ => throw <| IO.userError s!"FAIL lenient+prv --O2 witness json parse: {lenWitTxt}"

      -- End-to-end WASM + R1CS for `FormalAssertion` (`nOutputs = 0`, `nPubInputs = 0`) at `--O2`
      let assertCompiled ← match assertTop.compile assertOpts with
        | .ok c => pure c | .error e => throw <| IO.userError e
      let asWasm := s!"{dir}/assert_o2.wasm"
      let asR1cs := s!"{dir}/assert_o2.r1cs"
      let asIn := s!"{dir}/assert_o2_in.json"
      let asWtns := s!"{dir}/assert_o2.wtns"
      let asWtnsJson := s!"{dir}/assert_o2_wtns.json"
      IO.FS.writeBinFile asWasm assertCompiled.wasm
      IO.FS.writeBinFile asR1cs assertCompiled.r1csBin
      -- a = 0, b = 3 -> t1 = 2 (eliminated), sq = 6 (wire 3), sq * b = 18
      IO.FS.writeFile asIn "{\"a\": \"0\", \"b\": \"3\"}"
      let vAs ← IO.Process.output { cmd := "wasm-validate", args := #[asWasm] }
      unless vAs.exitCode == 0 do throw <| IO.userError s!"FAIL FormalAssertion --O2 wasm-validate: {vAs.stderr}"
      let infoAs ← IO.Process.output { cmd := "snarkjs", args := #["r1cs", "info", asR1cs] }
      unless infoAs.exitCode == 0 && hasSubstr infoAs.stdout "# of Wires: 4" &&
          hasSubstr infoAs.stdout "# of Constraints: 2" && hasSubstr infoAs.stdout "# of Labels: 5" &&
          hasSubstr infoAs.stdout "# of Outputs: 0" && hasSubstr infoAs.stdout "# of Public Inputs: 0" &&
          hasSubstr infoAs.stdout "# of Private Inputs: 2" do
        throw <| IO.userError s!"FAIL FormalAssertion --O2 r1cs info:\n{infoAs.stdout}{infoAs.stderr}"
      let calcAs ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", asWasm, asIn, asWtns] }
      unless calcAs.exitCode == 0 do throw <| IO.userError s!"FAIL FormalAssertion --O2 wtns calculate: {calcAs.stderr}"
      let chkAs ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", asR1cs, asWtns] }
      unless chkAs.exitCode == 0 && hasSubstr chkAs.stdout "WITNESS IS CORRECT" do
        throw <| IO.userError s!"FAIL FormalAssertion --O2 wtns check: {chkAs.stdout}{chkAs.stderr}"
      let expAs ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "export", "json", asWtns, asWtnsJson] }
      unless expAs.exitCode == 0 do throw <| IO.userError s!"FAIL FormalAssertion --O2 wtns export json: {expAs.stderr}"
      let asWitTxt ← IO.FS.readFile asWtnsJson
      match Lean.Json.parse asWitTxt with
      | .ok (.arr elems) =>
        let strs := elems.toList.filterMap (fun e => e.getStr?.toOption)
        if strs ≠ ["1", "0", "3", "6"] then
          throw <| IO.userError s!"FAIL FormalAssertion --O2 witness: expected [1, 0, 3, 6], got {strs}"
      | _ => throw <| IO.userError s!"FAIL FormalAssertion --O2 witness json parse: {asWitTxt}"

      -- 6d. Verify out-of-range `getWitness(i >= compactedWitnessSize)` traps cleanly at `--O2`
      -- (including `compactedWitnessSize <= i < totalSignals`, proving the trap checks against
      -- the compacted wire table size BEFORE reading `wireTableBase[i]`).
      if ← hasCommand "node" then
        let js := "
const fs = require('node:fs');
const [wasmPath, expectedWSize] = process.argv.slice(1);
const wSizeExpected = Number(expectedWSize);
function expectTrap(label, fn) {
  let trapped = false;
  try { fn(); } catch (e) {
    if (e instanceof WebAssembly.RuntimeError) trapped = true;
    else throw e;
  }
  if (!trapped) throw Error('expected WebAssembly.RuntimeError trap for: ' + label);
}
const inst = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(wasmPath))).exports;
inst.init(0);
// Lenient inputs: var 0 = 4, var 1 = 3
for (const [idx, val] of [[0, 4], [1, 3]]) {
  inst.writeSharedRWMemory(0, val);
  for (let w = 1; w < 8; w++) inst.writeSharedRWMemory(w, 0);
  inst.setInputSignal(0, 0, idx);
}
const wSize = inst.getWitnessSize();
if (wSize !== wSizeExpected) throw Error('expected compacted witnessSize ' + wSizeExpected + ', got ' + wSize);
// Indices 5 and 6 are < totalSignals (7) but >= compactedWitnessSize (5): MUST trap!
expectTrap('O2 getWitness(wSize)', () => inst.getWitness(wSize));
expectTrap('O2 getWitness(wSize + 1)', () => inst.getWitness(wSize + 1));
expectTrap('O2 getWitness(-1)', () => inst.getWitness(-1));
// Valid compacted indices 0..wSize-1 still succeed after trapped OOB calls.
const expected = [1, 90, 3, 4, 30];
for (let i = 0; i < wSize; i++) {
  inst.getWitness(i);
  const lo = inst.readSharedRWMemory(0) >>> 0;
  if (lo !== expected[i]) throw Error('wire ' + i + ': expected ' + expected[i] + ', got ' + lo);
}
"
        let rTrap ← IO.Process.output { cmd := "node", args := #["-e", js, lenWasm, "5"] }
        unless rTrap.exitCode == 0 do
          throw <| IO.userError s!"FAIL --O2 getWitness OOB trap check: {rTrap.stderr}{rTrap.stdout}"
        IO.println "OK: Round-1 linear classification, lenient+privateInputIdx --O2, FormalAssertion (0 pub/0 out) --O2, JSON map, and --O2 getWitness OOB trap passed"
      else
        IO.println "OK: Round-1 linear classification, lenient+privateInputIdx --O2, FormalAssertion (0 pub/0 out) --O2, and JSON map passed (node trap check skipped)"
  else
    IO.println "OK: Round-1 linear classification, lenient+privateInputIdx --O2 layout, FormalAssertion (0 pub/0 out) --O2 layout, and JSON map passed (snarkjs/wasm-validate skipped)" : IO Unit)

/-! ### 7. `symExpr` scaling: wide right- and left-associated affine sums and sums of products -/

#eval! (do
  let nAff := 4000
  let rightAff : Expression (F p1009) :=
    ((List.range nAff).map fun i => Expression.var ⟨i⟩).foldr Expression.add (.const 0)
  let leftAff : Expression (F p1009) :=
    (List.range nAff).foldl (fun acc i => Expression.add acc (.var ⟨i⟩)) (.const 0)
  let planRight ← match prepareCircuitPlanFromFlat "rightAff" p1009 nAff [] [] [.assert rightAff] 1 with
    | .ok p => pure p | .error e => throw <| IO.userError s!"FAIL rightAff plan: {e}"
  let t0 ← IO.monoMsNow
  let ccRight ← match compileConstraintsFromPlan planRight .O0 with
    | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL rightAff compile: {e}"
  let t1 ← IO.monoMsNow
  if ccRight.constraints.length ≠ 1 then
    throw <| IO.userError s!"FAIL rightAff: expected 1 constraint, got {ccRight.constraints.length}"
  let rowA := ccRight.constraints[0]!.1
  if rowA.length ≠ nAff || !isStrictAscLC rowA then
    throw <| IO.userError s!"FAIL rightAff: expected {nAff} strictly ascending terms, got {rowA.length}"
  let planLeft ← match prepareCircuitPlanFromFlat "leftAff" p1009 nAff [] [] [.assert leftAff] 1 with
    | .ok p => pure p | .error e => throw <| IO.userError s!"FAIL leftAff plan: {e}"
  let t2 ← IO.monoMsNow
  let ccLeft ← match compileConstraintsFromPlan planLeft .O0 with
    | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL leftAff compile: {e}"
  let t3 ← IO.monoMsNow
  if ccLeft.constraints ≠ ccRight.constraints then
    throw <| IO.userError "FAIL leftAff vs rightAff: normalized R1CS rows differ"
  let nProd := 2000
  let leftProds : Expression (F p1009) :=
    (List.range nProd).foldl
      (fun acc i => Expression.add acc (.mul (.var ⟨2 * i⟩) (.var ⟨2 * i + 1⟩)))
      (.const 0)
  let planProds ← match prepareCircuitPlanFromFlat "leftProds" p1009 (2 * nProd) [] [] [.assert leftProds] 1 with
    | .ok p => pure p | .error e => throw <| IO.userError s!"FAIL leftProds plan: {e}"
  let t4 ← IO.monoMsNow
  let ccProds ← match compileConstraintsFromPlan planProds .O0 with
    | .ok c => pure c | .error e => throw <| IO.userError s!"FAIL leftProds compile: {e}"
  let t5 ← IO.monoMsNow
  if ccProds.constraints.length ≠ nProd || !allLCsStrictAsc ccProds.constraints then
    throw <| IO.userError s!"FAIL leftProds: expected {nProd} strictly ascending constraints, got {ccProds.constraints.length}"
  IO.println s!"OK: symExpr scaling: rightAff({nAff})={t1 - t0} ms, leftAff({nAff})={t3 - t2} ms, leftProds({nProd})={t5 - t4} ms" : IO Unit)

end TestOptimize
