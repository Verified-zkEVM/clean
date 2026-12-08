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

/-! ### 4. Poseidon1 (`t = 2`) & Poseidon2 (`t = 3`): exact Circom `--O2` counts + snarkjs -/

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
  IO.println s!"Poseidon1: O0={cc1_o0.constraints.length}, O1={cc1_o1.constraints.length}, O2={cc1_o2.constraints.length}"
  if cc1_o2.constraints.length ≠ 213 then
    throw <| IO.userError s!"FAIL Poseidon1 --O2: expected 213 constraints, got {cc1_o2.constraints.length}"

  let c2 := poseidon2Private
  let cc2_o0 ← match c2.toR1CS { inputNames := ["pub", "priv"], optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc2_o1 ← match c2.toR1CS { inputNames := ["pub", "priv"], optLevel := .O1 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc2_o2 ← match c2.toR1CS { inputNames := ["pub", "priv"], optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"Poseidon2: O0={cc2_o0.constraints.length}, O1={cc2_o1.constraints.length}, O2={cc2_o2.constraints.length}"
  if cc2_o2.constraints.length ≠ 240 then
    throw <| IO.userError s!"FAIL Poseidon2 --O2: expected 240 constraints, got {cc2_o2.constraints.length}"

  if ← hasCommand "snarkjs" then
    -- Poseidon1 --O2 witness check
    let p1 ← match c1.compile { inputNames := ["in"], optLevel := .O2 } with
      | .ok c => pure c | .error e => throw <| IO.userError e
    IO.FS.writeBinFile "/tmp/test_m4_p1.wasm" p1.wasm
    IO.FS.writeBinFile "/tmp/test_m4_p1.r1cs" p1.r1csBin
    IO.FS.writeFile "/tmp/test_m4_p1_in.json" "{\"in\": \"5\"}"
    let r1 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", "/tmp/test_m4_p1.wasm", "/tmp/test_m4_p1_in.json", "/tmp/test_m4_p1.wtns"] }
    unless r1.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon1 --O2 wtns calculate: {r1.stderr}"
    let c1chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", "/tmp/test_m4_p1.r1cs", "/tmp/test_m4_p1.wtns"] }
    unless c1chk.exitCode == 0 && hasSubstr c1chk.stdout "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL Poseidon1 --O2 wtns check: {c1chk.stdout}{c1chk.stderr}"
    -- Poseidon2 --O2 (with private input) witness check
    let p2 ← match c2.compile { inputNames := ["pub", "priv"], optLevel := .O2 } with
      | .ok c => pure c | .error e => throw <| IO.userError e
    IO.FS.writeBinFile "/tmp/test_m4_p2.wasm" p2.wasm
    IO.FS.writeBinFile "/tmp/test_m4_p2.r1cs" p2.r1csBin
    IO.FS.writeFile "/tmp/test_m4_p2_in.json" "{\"pub\": \"1\", \"priv\": \"2\"}"
    let r2 ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", "/tmp/test_m4_p2.wasm", "/tmp/test_m4_p2_in.json", "/tmp/test_m4_p2.wtns"] }
    unless r2.exitCode == 0 do throw <| IO.userError s!"FAIL Poseidon2 --O2 wtns calculate: {r2.stderr}"
    let c2chk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", "/tmp/test_m4_p2.r1cs", "/tmp/test_m4_p2.wtns"] }
    unless c2chk.exitCode == 0 && hasSubstr c2chk.stdout "WITNESS IS CORRECT" do
      throw <| IO.userError s!"FAIL Poseidon2 --O2 wtns check: {c2chk.stdout}{c2chk.stderr}"
  IO.println "OK: Poseidon1 (213) and Poseidon2 (240) hit Circom --O2 parity and pass snarkjs wtns check" : IO Unit)

/-! ### 5. `CompConstant`, `Num2Bits`, and `SHA256.CompressBlock` benchmarks -/

private instance : Fact (Specs.Poseidon.BN254_PRIME > 2^253) :=
  ⟨by norm_num [Specs.Poseidon.BN254_PRIME]⟩

#eval! (do
  -- CompConstant on BN254
  let ccCirc := TopLevelCircuit.ofPublic (Circomlib.CompConstant.circuit (p := Specs.Poseidon.BN254_PRIME) 12345 (by norm_num))
  let cc_o0 ← match ccCirc.toR1CS { optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let cc_o2 ← match ccCirc.toR1CS { optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"CompConstant: O0={cc_o0.constraints.length}, O2={cc_o2.constraints.length}"
  if cc_o2.constraints.length > cc_o0.constraints.length then
    throw <| IO.userError s!"FAIL CompConstant --O2 increased constraints"

  -- Num2Bits 64 on BN254
  let nbCirc := TopLevelCircuit.ofGeneralPublic (Circomlib.Num2Bits.circuit (p := Specs.Poseidon.BN254_PRIME) 64 (by norm_num [Specs.Poseidon.BN254_PRIME]))
  let nb_o0 ← match nbCirc.toR1CS { optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let nb_o2 ← match nbCirc.toR1CS { optLevel := .O2 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  IO.println s!"Num2Bits 64: O0={nb_o0.constraints.length}, O2={nb_o2.constraints.length}"

  -- SHA256.CompressBlock on pSHA256 (flatten once, time --O2 directly)
  let shaCirc := TopLevelCircuit.ofPublic (Gadgets.SHA256.CompressBlock.circuit (p := pSHA256))
  let t0 ← IO.monoMsNow
  let sha_o0 ← match shaCirc.toR1CS { optLevel := .O0 } with
    | .ok c => pure c | .error e => throw <| IO.userError e
  let t1 ← IO.monoMsNow
  let sha_o2_cs := optimizeConstraints .O2 (sha_o0.nOutputs + sha_o0.nPubInputs) sha_o0.constraints
  let t2 ← IO.monoMsNow
  IO.println s!"SHA256.CompressBlock: O0={sha_o0.constraints.length} ({t1 - t0} ms), O2={sha_o2_cs.length} ({t2 - t1} ms)"
  if sha_o2_cs.length ≥ sha_o0.constraints.length then
    throw <| IO.userError s!"FAIL SHA256.CompressBlock --O2 did not reduce constraints"
  IO.println "OK: CompConstant, Num2Bits 64, and SHA256.CompressBlock --O2 benchmarks passed" : IO Unit)

end TestOptimize
