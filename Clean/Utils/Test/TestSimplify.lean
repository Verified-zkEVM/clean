module

public import Clean.Circuit.SimplifyFormal
public import Clean.Circuit.Basic
public import Clean.Circuit.Provable
public import Clean.Gadgets.Equality
public import Clean.Backends.Circom.TopLevel
public import Clean.Utils.Field
public import Clean.Utils.FiniteField
public import Clean.Utils.Primes
public import Clean.Specs.Poseidon
public import Clean.Circomlib.Poseidon
public import Clean.Gadgets.SHA256.SHA256Compress

public meta import Clean.Circuit.SimplifyFormal
public meta import Clean.Circuit.Basic
public meta import Clean.Circuit.Provable
public meta import Clean.Gadgets.Equality
public meta import Clean.Backends.Circom.TopLevel
public meta import Clean.Utils.Field
public meta import Clean.Utils.FiniteField
public meta import Clean.Utils.Primes
public meta import Clean.Specs.Poseidon
public meta import Clean.Circomlib.Poseidon
public meta import Clean.Gadgets.SHA256.SHA256Compress

@[expose] public section

/-! Tests for certified `Operations`-level simplification (`Simplify` and `FormalCircuit.simplify`). -/

open Clean
open Circuit.Simplify
open Backends.Circom

namespace TestSimplify

abbrev Fp := F p1009

def hasSubstr (s needle : String) : Bool := (s.splitOn needle).length > 1

def hasCommand (cmd : String) : IO Bool := do
  let r ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {cmd}"] }
  pure (r.exitCode = 0)

private def withTempDir {α : Type} (tag : String) (action : String → IO α) : IO α := do
  let pid ← IO.Process.getPID
  let ts ← IO.monoNanosNow
  let dir := s!"/tmp/clean_simplify_{tag}_{pid}_{ts}"
  IO.FS.createDirAll (System.FilePath.mk dir)
  try
    action dir
  finally
    try IO.FS.removeDirAll (System.FilePath.mk dir) catch _ => pure ()

/-- The normalized linear form of an assert, if linear. -/
def linearOf : FlatOperation Fp → Option (LinearElim.Aff Fp)
  | .assert e => toLinear? e
  | _ => none

/-- A syntactic witness of unsatisfiability: a nonzero constant assert `k = 0`, or two
linear asserts with the same normalized terms and different constants. -/
def hasContradiction (ops : List (FlatOperation Fp)) : Bool :=
  let lins := ops.filterMap linearOf
  lins.any (fun (k, lc) => lc == [] && k != 0) ||
  lins.any (fun (k, lc) => lins.any fun (k', lc') => lc == lc' && k != k')

def v (i : ℕ) : Expression Fp := .var ⟨i⟩

/-! ### 1. iden3/circom#425 at the `Operations` level -/

def pins : List (FlatOperation Fp) :=
  [ .assert (v 3 - (v 0 + v 1)),   -- x = a + b
    .assert (v 3 - 3),             -- x = 3
    .assert (v 3 - 5),             -- x = 5
    .assert (v 2 - (v 3 + v 0)) ]  -- o = x + a

def fb425 : ℕ → Bool := fun i => i ≤ 2

#eval! (do
  for maxVars in [1, 4] do
    let ops := simplifyFlat fb425 maxVars pins
    IO.println s!"#425 maxVars={maxVars}: {(FlatOperation.constraints ops).length} asserts"
    unless hasContradiction ops do
      throw <| IO.userError s!"FAIL: #425 (maxVars={maxVars}): contradiction was lost"
  IO.println "OK: #425 contradiction preserved by the certified pass" : IO Unit)

/-! ### 2. Normalization before checking constant factors in `toLinear?` -/

#eval! (do
  -- `(x - x + 3) * y - 6 === 0` must simplify to `3*y - 6 = 0` and eliminate `y ↦ 2`
  -- leaving `z - 2 = 0` on forbidden output `z = v 0`.
  let ops : List (FlatOperation Fp) :=
    [ .assert (((v 1 - v 1) + 3) * v 2 - 6),
      .assert (v 0 - v 2) ]
  let out := simplifyFlat (fun i => i == 0) 1 ops
  let asserts := FlatOperation.constraints out
  if asserts.length ≠ 1 then
    throw <| IO.userError s!"FAIL: cancel-before-mul expected 1 assert, got {asserts.length}"
  match toLinear? asserts[0]! with
  | some (k, [(0, c)]) =>
    if k / c ≠ -2 then
      throw <| IO.userError s!"FAIL: cancel-before-mul unexpected linear assert: k={ZMod.val k}, c={ZMod.val c}"
  | _ => throw <| IO.userError "FAIL: cancel-before-mul result not linear in v 0"
  IO.println "OK: normalization before mul detects constant factors after cancellation" : IO Unit)

/-! ### 3. Multi-round quadratic→linear cascade -/

#eval! (do
  -- Assert 1 is quadratic (`v1 * v2 - v0 = 0`), assert 2 pins `v1 = 5`, assert 3 links `v2 = v3`.
  -- Round 1 discovers `v1 ↦ 5` and `v2 ↦ v3`, rewriting assert 1 to `5*v3 - v0 = 0`.
  -- Round 2 eliminates `v3 ↦ v0 / 5`, leaving 0 asserts!
  let ops : List (FlatOperation Fp) :=
    [ .assert (v 1 * v 2 - v 0),
      .assert (v 1 - 5),
      .assert (v 2 - v 3) ]
  let out1 := simplifyFlat (fun i => i == 0) 1 ops 1
  let outMulti := simplifyFlat (fun i => i == 0) 1 ops 10
  if (FlatOperation.constraints out1).length ≠ 1 then
    throw <| IO.userError s!"FAIL: cascade 1-round expected 1 assert, got {(FlatOperation.constraints out1).length}"
  if (FlatOperation.constraints outMulti).length ≠ 0 then
    throw <| IO.userError s!"FAIL: cascade multi-round expected 0 asserts, got {(FlatOperation.constraints outMulti).length}"
  IO.println "OK: multi-round simplification cascades quadratic→linear substitutions" : IO Unit)

/-! ### 4. Fast 2,000-step substitution chain (no AST blowup / O(N²) regression) -/

#eval! (do
  let n := 2000
  let t0 ← IO.monoMsNow
  let chainOps : List (FlatOperation Fp) :=
    (List.range n).map fun i => .assert (v (i + 1) - (v i + 1))
  let out := simplifyFlat (fun i => i == 0) 2 chainOps
  let dt ← IO.monoMsNow
  if (FlatOperation.constraints out).length ≠ 0 then
    throw <| IO.userError s!"FAIL: chain expected 0 asserts, got {(FlatOperation.constraints out).length}"
  IO.println s!"OK: 2,000-step substitution chain collapsed to 0 asserts in {dt - t0} ms" : IO Unit)

/-! ### 5. Poseidon1 (`t = 2`, BN254): assert & R1CS counts + snarkjs wtns check -/

def poseidon1 : FormalCircuit Specs.Poseidon.F (fields 1) field :=
  Circomlib.Poseidon.circuit Specs.PoseidonOptimized.params_t2

def countsOf (c : FormalCircuit Specs.Poseidon.F (fields 1) field) : IO (ℕ × ℕ × ℕ) := do
  let inputVar := varFromOffset (fields 1) 0
  let ops := (c.main inputVar).operations 1
  let flat := Operations.toFlat ops
  let cc ← match (TopLevelCircuit.ofPublic c).toR1CS { inputNames := ["in"] } with
    | .ok r => pure r | .error e => throw <| IO.userError s!"FAIL: Poseidon1 compile: {e}"
  pure ((FlatOperation.constraints flat).length, FlatOperation.localLength flat, cc.constraints.length)

#eval! (do
  let c := poseidon1
  let orig ← countsOf c
  let s1 ← countsOf (c.simplify 1)
  let s64 ← countsOf (c.simplify 64)
  IO.println s!"Poseidon1 original:    asserts={orig.1} witnesses={orig.2.1} R1CS={orig.2.2}"
  IO.println s!"Poseidon1 simplify 1:  asserts={s1.1} witnesses={s1.2.1} R1CS={s1.2.2}"
  IO.println s!"Poseidon1 simplify 64: asserts={s64.1} witnesses={s64.2.1} R1CS={s64.2.2}"
  if orig ≠ (401, 401, 401) then
    throw <| IO.userError s!"FAIL: Poseidon1 original expected (401, 401, 401), got {orig}"
  if s64 ≠ (213, 401, 213) then
    throw <| IO.userError s!"FAIL: Poseidon1 simplify 64 expected (213, 401, 213), got {s64}"
  if s1.2.1 ≠ 401 || s1.1 ≥ orig.1 then
    throw <| IO.userError s!"FAIL: Poseidon1 simplify 1 unexpected counts {s1}"
  -- Verify snarkjs witness check on the simplified FormalCircuit
  if ← hasCommand "snarkjs" then
    withTempDir "poseidon1_s64" fun dir => do
      let compiled ← match (TopLevelCircuit.ofPublic (c.simplify 64)).compile { inputNames := ["in"] } with
        | .ok r => pure r | .error e => throw <| IO.userError s!"FAIL: Poseidon1 simplify 64 compile: {e}"
      let wp := s!"{dir}/poseidon1_s64.wasm"
      let rp := s!"{dir}/poseidon1_s64.r1cs"
      let ip := s!"{dir}/poseidon1_s64_in.json"
      let tp := s!"{dir}/poseidon1_s64.wtns"
      IO.FS.writeBinFile wp compiled.wasm
      IO.FS.writeBinFile rp compiled.r1csBin
      IO.FS.writeFile ip "{\"in\": \"5\"}"
      let wcalc ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "calculate", wp, ip, tp] }
      unless wcalc.exitCode == 0 do
        throw <| IO.userError s!"FAIL: Poseidon1 simplify 64 wtns calculate: {wcalc.stderr}"
      let wchk ← IO.Process.output { cmd := "snarkjs", args := #["wtns", "check", rp, tp] }
      unless wchk.exitCode == 0 && hasSubstr wchk.stdout "WITNESS IS CORRECT" do
        throw <| IO.userError s!"FAIL: Poseidon1 simplify 64 wtns check: {wchk.stdout}{wchk.stderr}"
  IO.println "OK: Poseidon1 simplify 64 reduces 401 → 213 asserts/R1CS and passes snarkjs wtns check" : IO Unit)

/-! ### 6. Scalability on `SHA256.CompressBlock` (40k+ flat ops) -/

#eval! (do
  let c := Gadgets.SHA256.CompressBlock.circuit (p := pSHA256)
  let t0 ← IO.monoMsNow
  let inputVar := varFromOffset Gadgets.SHA256.CompressBlock.Inputs 0
  let origOps := (c.main inputVar).operations (size Gadgets.SHA256.CompressBlock.Inputs)
  let origFlat := Operations.toFlat origOps
  let outVar := c.output inputVar (size Gadgets.SHA256.CompressBlock.Inputs)
  let fb := forbiddenOf (F := F pSHA256) (Input := Gadgets.SHA256.CompressBlock.Inputs)
    (Output := Gadgets.SHA256.SHA256State) inputVar outVar
  let simpFlat := simplifyFlat fb 2 origFlat 4
  let dt ← IO.monoMsNow
  let nOrig := (FlatOperation.constraints origFlat).length
  let nSimp := (FlatOperation.constraints simpFlat).length
  if nSimp ≥ nOrig then
    throw <| IO.userError s!"FAIL: SHA256.CompressBlock did not reduce asserts ({nOrig} → {nSimp})"
  IO.println s!"OK: SHA256.CompressBlock simplifyFlat (maxVars=2): {nOrig} → {nSimp} asserts in {dt - t0} ms" : IO Unit)

/-! ### 7. Lookup variable protection in `simplifyFlat` -/

private def dummyRawTable : RawTable Fp where
  name := "dummy1"
  arity := 1
  Contains _ row := row[0] = 0
  Soundness _ row := row[0] = 0
  Completeness _ row := row[0] = 0
  imply_soundness _ _ h := h
  implied_by_completeness _ _ h := h

#eval! (do
  -- Even with `fb := fun _ => false`, `v 1` occurs in a `.lookup` so `.assert (v 1 - 5)`
  -- must NOT be eliminated by `simplifyFlat`.
  let ops : List (FlatOperation Fp) :=
    [ .lookup ⟨dummyRawTable, #v[v 1]⟩,
      .assert (v 1 - 5) ]
  let out := simplifyFlat (fun _ => false) 1 ops
  if (FlatOperation.constraints out).length ≠ 1 then
    throw <| IO.userError s!"FAIL: lookup variable was eliminated by simplifyFlat (asserts={(FlatOperation.constraints out).length})"
  IO.println "OK: simplifyFlat automatically protects lookup-occurring variables" : IO Unit)

end TestSimplify
