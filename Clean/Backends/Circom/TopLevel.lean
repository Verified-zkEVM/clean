/-
Top-level Circom / R1CS circuits with an explicit `(PubInput, PrvInput)` boundary.

The idiomatic way to define a deployable Circom/R1CS circuit is to construct a
`TopLevelCircuit` directly:
- `PublicAssumptions` states verifier-checked preconditions on `PubInput` only.
- `ProverAssumptions` states honest-prover preconditions (completeness only; may
  constrain `PrvInput`).
- `Spec` is the semantic input-output relation proved by `soundness`, which may
  only assume `PublicAssumptions` (never anything about `PrvInput`).

Compilation derives `fieldPrime`, `numWords` (`defaultNumWords p`), `numInputs`,
`numPrvInputs := size PrvInput`, and `outputVarIdx` directly from the circuit's
types and `ElaboratedCircuit`, using the canonical `ProvablePair.instance` so
the `Pub ++ Prv` signal layout holds definitionally.

Convenience constructors (`TopLevelCircuit.ofPublic`, `ofPrivate`, `ofSplit`,
and their `GeneralFormalCircuit` / `FormalAssertion` variants) are also
provided for wrapping existing gadgets or writing concise tests.
-/
module

public import Clean.Circuit.Formal
public import Clean.Backends.Circom.Compile
public import Clean.Backends.Circom.R1CS
public import Std.Data.HashMap

open Clean

public section

namespace Backends.Circom

/-- Compilation options for a `TopLevelCircuit`.
    Public/private input partitioning is determined statically by the circuit's
    `(PubInput, PrvInput)` types. -/
structure TopLevelOptions where
  /-- Optional input signal names (one per flattened input element: `PubInput`
      followed by `PrvInput`). Empty enables lenient mode (single JSON key
      holding all inputs); non-empty enables strict Circom 2 FNV-1a key matching. -/
  inputNames : List String := []
  /-- Certified R1CS constraint optimization level (`O0` / `O1` / `O2`). Default `O0`. -/
  optLevel : OptLevel := .O0
deriving Repr, Inhabited

/-- Bundled snarkjs-ready artifacts produced from a `TopLevelCircuit` via a
    single shared flattening pass. Contains the compiled `.wasm` witness module,
    binary `.r1cs`, and extracted `CompiledConstraints`; pretty-printed R1CS
    JSON is built lazily on demand via `toR1CSJson`. -/
structure CompiledCircuit (F : Type) where
  wasm : ByteArray
  r1csBin : ByteArray
  constraints : CompiledConstraints F
  r1csJsonThunk : Thunk String

/-- Serialize the compiled circuit's extracted R1CS constraints to pretty-printed
    JSON on demand (memoized on first call). -/
def CompiledCircuit.toR1CSJson {F : Type} (c : CompiledCircuit F) : String :=
  c.r1csJsonThunk.get

/-- A closed Circom/R1CS circuit with an explicit `(PubInput, PrvInput)` boundary.
    Soundness may only assume `PublicAssumptions` on `PubInput` (never `PrvInput`);
    honest-prover preconditions on private inputs belong in `ProverAssumptions`.

    Uses the canonical `ProvablePair.instance` directly so
    `size (ProvablePair PubInput PrvInput) = size PubInput + size PrvInput` and
    the `Pub ++ Prv` wire layout hold definitionally. -/
structure TopLevelCircuit (F : Type) [FiniteField F]
    (PubInput PrvInput Output : TypeMap)
    [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]
    extends base : FormalCircuitBase F (ProvablePair PubInput PrvInput) Output where
  /-- Verifier-checked preconditions on PUBLIC inputs only. -/
  PublicAssumptions : PubInput F → Prop := fun _ => True
  /-- Honest-prover preconditions (completeness only; may constrain `PrvInput`). -/
  ProverAssumptions : PubInput F → PrvInput F → Prop := fun _ _ => True
  /-- Semantic relation proved by soundness (cannot assume anything about `prv`). -/
  Spec : PubInput F → PrvInput F → Output F → Prop
  soundness :
    GeneralFormalCircuit.Soundness F base.main
      (fun (pub, _) _ => PublicAssumptions pub)
      (fun (pub, prv) out _ => Spec pub prv out)
  completeness :
    GeneralFormalCircuit.Completeness F base.main
      (fun (pub, prv) _ _ => PublicAssumptions pub ∧ ProverAssumptions pub prv)
      (fun _ _ _ => True)

namespace TopLevelCircuit

/-! ## Output resolution and compilation -/

/-- Auxiliary recursion for `resolveOutputVars`, exposed for formal soundness proofs. -/
@[expose] def resolveOutputVarsAux {p : ℕ} [Fact p.Prime]
    (flatOps : List (FlatOperation (F p))) (numInputs totalVars : ℕ)
    (nextVar : ℕ) (used : Std.HashMap ℕ Unit)
    (extraRev : List (FlatOperation (F p))) (outRev : List ℕ) :
    List (Expression (F p)) → List (FlatOperation (F p)) × List ℕ
  | [] =>
    let finalOps := if extraRev.isEmpty then flatOps else flatOps ++ extraRev.reverse
    (finalOps, outRev.reverse)
  | e :: rest =>
    match e with
    | .var ⟨v⟩ =>
      if v ≥ numInputs ∧ v < totalVars ∧ !used.contains v then
        resolveOutputVarsAux flatOps numInputs totalVars nextVar (used.insert v ()) extraRev (v :: outRev) rest
      else
        let wOp : FlatOperation (F p) := .witness 1 (.ir [] (.lit #v[.expr e]))
        let aOp : FlatOperation (F p) := .assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e))
        resolveOutputVarsAux flatOps numInputs totalVars (nextVar + 1) used (aOp :: wOp :: extraRev) (nextVar :: outRev) rest
    | _ =>
      let wOp : FlatOperation (F p) := .witness 1 (.ir [] (.lit #v[.expr e]))
      let aOp : FlatOperation (F p) := .assert (.add (.var ⟨nextVar⟩) (.mul (.const (-1)) e))
      resolveOutputVarsAux flatOps numInputs totalVars (nextVar + 1) used (aOp :: wOp :: extraRev) (nextVar :: outRev) rest

/-- Inspect a circuit's output expressions against already-flattened operations
    and return `(flatOps', outputVarIdx)`:
    - Distinct witness variables (`v ∈ [numInputs, numInputs + witnessTotal)`)
      are reused directly with zero extra witnesses or constraints.
    - Constants, compound expressions, pass-through inputs (`v < numInputs`),
      or duplicate output variables are materialized into fresh equality-constrained
      output witnesses (`w ← witness e; w === e`) appended to `flatOps`. -/
@[expose] def resolveOutputVars {p : ℕ} [Fact p.Prime]
    (flatOps : List (FlatOperation (F p))) (numInputs : ℕ)
    (outExprs : List (Expression (F p))) :
    List (FlatOperation (F p)) × List ℕ :=
  let witnessTotal := flatOps.foldl
    (fun (w : ℕ) (op : FlatOperation (F p)) =>
      match op with
      | .witness m _ => w + m
      | _ => w) 0
  let totalVars := numInputs + witnessTotal
  resolveOutputVarsAux flatOps numInputs totalVars totalVars {} [] [] outExprs

section Compile

variable {p : ℕ} [Fact p.Prime]
  {PubInput PrvInput Output : TypeMap}
  [ProvableType PubInput] [ProvableType PrvInput] [ProvableType Output]

@[expose] def preparePlan
    (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String (CircuitPlan (F p)) :=
  let numInputs := size (ProvablePair PubInput PrvInput)
  let numPrvInputs := size PrvInput
  let inputVar : Var (ProvablePair PubInput PrvInput) (F p) :=
    varFromOffset (ProvablePair PubInput PrvInput) 0
  let rawFlatOps := Operations.toFlat ((top.main inputVar).operations numInputs)
  let outVar : Output (Expression (F p)) := top.output inputVar numInputs
  let outExprs := (toElements outVar).toList
  let (flatOps, outputVarIdx) := resolveOutputVars rawFlatOps numInputs outExprs
  let numWords := defaultNumWords p
  prepareCircuitPlanFromFlat "TopLevelCircuit" p numInputs opts.inputNames outputVarIdx flatOps
    numWords numPrvInputs

/-- Compile a `TopLevelCircuit` to WASM, binary `.r1cs`, and `CompiledConstraints`
    in a single shared flattening pass (with lazy `toR1CSJson` on demand).
    At `--O1`/`--O2`, the compacted wire table produced alongside the R1CS is
    embedded in the WASM so `$getWitnessSize` and `$getWitness` match the
    compacted `.r1cs` wire numbering exactly. -/
@[expose] def compile (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String (CompiledCircuit (F p)) := do
  let plan ← top.preparePlan opts
  let constraints ← compileConstraintsFromPlan plan opts.optLevel
  let wasm ← compileModuleFromPlan opts.inputNames plan constraints.wireToLabel
  let r1csBin := constraints.toBin
  let r1csJsonThunk := Thunk.mk fun _ => constraints.toJson
  pure { wasm, r1csBin, constraints, r1csJsonThunk }

/-- Compile a `TopLevelCircuit` to a Circom 2 binary `.wasm` witness generator.
    When `opts.optLevel` is `.O1` or `.O2`, computes the compacted `wireToLabel`
    table so the standalone WASM witness layout matches the compacted `.r1cs`. -/
def toWasm (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String ByteArray := do
  let plan ← top.preparePlan opts
  let wireTable ← match opts.optLevel with
    | .O0 => pure none
    | .O1 | .O2 =>
      let cc ← compileConstraintsFromPlan plan opts.optLevel
      pure cc.wireToLabel
  compileModuleFromPlan opts.inputNames plan wireTable

/-- Extract R1CS constraints and metadata from a `TopLevelCircuit`. -/
@[expose] def toR1CS (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String (CompiledConstraints (F p)) := do
  let plan ← top.preparePlan opts
  compileConstraintsFromPlan plan opts.optLevel

/-- Link `TopLevelCircuit.compile` directly to `TopLevelCircuit.toR1CS`: the
    `constraints` field of a compiled bundle is identical to `top.toR1CS opts`,
    so `TopLevelCircuit.soundness_r1cs` and `soundness_r1cs_opt` apply directly
    to `c.constraints`. -/
theorem toR1CS_of_compile (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    {opts : TopLevelOptions} {c : CompiledCircuit (F p)}
    (h : top.compile opts = .ok c) :
    top.toR1CS opts = .ok c.constraints := by
  unfold compile at h
  unfold toR1CS
  simp only [bind, Except.bind] at h ⊢
  cases hp : top.preparePlan opts with
  | error e => simp [hp] at h
  | ok plan =>
    simp only [hp] at h ⊢
    cases hc : compileConstraintsFromPlan plan opts.optLevel with
    | error e => simp [hc] at h
    | ok cc =>
      simp only [hc] at h ⊢
      cases hw : compileModuleFromPlan opts.inputNames plan cc.wireToLabel with
      | error e => simp [hw] at h
      | ok wasm =>
        simp only [hw, pure, Except.pure, Except.ok.injEq] at h
        subst h
        rfl

/-- Compile a `TopLevelCircuit` to the binary `.r1cs` format consumed by `snarkjs`. -/
def toR1CSBin (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String ByteArray := do
  let cc ← top.toR1CS opts
  pure cc.toBin

/-- Compile a `TopLevelCircuit` to pretty-printed R1CS JSON. -/
def toR1CSJson (top : TopLevelCircuit (F p) PubInput PrvInput Output)
    (opts : TopLevelOptions := {}) : Except String String := do
  let cc ← top.toR1CS opts
  pure cc.toJson

end Compile

/-! ## Convenience constructors for wrapping existing gadgets

The idiomatic way to build a top-level Circom circuit is to define a
`TopLevelCircuit` directly. The `of*` constructors below are lightweight helpers
for wrapping existing `FormalCircuit`, `GeneralFormalCircuit`, and
`FormalAssertion` gadgets (e.g. in tests or all-public benchmarks). -/

private theorem operationsForAll_mono {F : Type} [FiniteField F]
    {c₁ c₂ : Condition F} {n : ℕ} {ops : Operations F}
    (h : ops.forAll n c₁)
    (h_w : ∀ k m comp, c₁.witness k m comp → c₂.witness k m comp)
    (h_a : ∀ k e, c₁.assert k e → c₂.assert k e)
    (h_l : ∀ k l, c₁.lookup k l → c₂.lookup k l)
    (h_i : ∀ k i, c₁.interact k i → c₂.interact k i)
    (h_s : ∀ k {m} (s : Subcircuit F m), c₁.subcircuit k s → c₂.subcircuit k s) :
    ops.forAll n c₂ := by
  induction ops generalizing n with
  | nil => trivial
  | cons op rest ih =>
    cases op with
    | witness m comp => exact ⟨h_w n m comp h.1, ih h.2⟩
    | assert e => exact ⟨h_a n e h.1, ih h.2⟩
    | lookup l => exact ⟨h_l n l h.1, ih h.2⟩
    | interact i => exact ⟨h_i n i h.1, ih h.2⟩
    | subcircuit s => exact ⟨h_s n s h.1, ih h.2⟩

private def mapBaseInput {F : Type} [FiniteField F]
    {Input Input' Output : TypeMap}
    [ProvableType Input] [ProvableType Input'] [ProvableType Output]
    (base : FormalCircuitBase F Input Output)
    (proj : Var Input' F → Var Input F)
    (h_eval : ∀ (env env' : ProverEnvironment F) (x : Var Input' F),
      eval env x = eval env' x → eval env (proj x) = eval env' (proj x)) :
    FormalCircuitBase F Input' Output where
  name := base.name
  main := fun x => base.main (proj x)
  elaborated := {
    localLength := fun x => base.elaborated.localLength (proj x)
    localLength_eq := fun x offset => base.elaborated.localLength_eq (proj x) offset
    output := fun x offset => base.elaborated.output (proj x) offset
    output_eq := fun x offset => base.elaborated.output_eq (proj x) offset
    subcircuitsConsistent := fun x offset => base.elaborated.subcircuitsConsistent (proj x) offset
    channelsWithGuarantees := base.elaborated.channelsWithGuarantees
    channelsLawful := fun x offset => base.elaborated.channelsLawful (proj x) offset
  }
  exposedChannels := fun x offset => base.exposedChannels (proj x) offset
  exposedChannels_eq := fun x offset => base.exposedChannels_eq (proj x) offset
  channelsWithRequirements := base.channelsWithRequirements
  requirementsChannelsLawful := fun x offset => base.requirementsChannelsLawful (proj x) offset
  computableWitnesses := by
    intro n x env env'
    have ⟨h_ops, h_out⟩ := base.computableWitnesses n (proj x) env env'
    refine ⟨?_, fun heq => h_out (h_eval env env' x heq)⟩
    exact operationsForAll_mono h_ops
      (fun _ _ _ hw heq => hw (h_eval env env' x heq))
      (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ _ hs heq => hs (h_eval env env' x heq))

private theorem eval_pair_fst_of_eq {F : Type} [FiniteField F]
    {A B : TypeMap} [ProvableType A] [ProvableType B]
    (env env' : ProverEnvironment F) (x : Var (ProvablePair A B) F)
    (h : eval env x = eval env' x) :
    eval env (x.1 : Var A F) = eval env' (x.1 : Var A F) := by
  have h1 := CircuitType.eval_var_provablePair_prover env x
  have h2 := CircuitType.eval_var_provablePair_prover env' x
  rw [h1, h2] at h
  exact congrArg Prod.fst h

private theorem eval_pair_snd_of_eq {F : Type} [FiniteField F]
    {A B : TypeMap} [ProvableType A] [ProvableType B]
    (env env' : ProverEnvironment F) (x : Var (ProvablePair A B) F)
    (h : eval env x = eval env' x) :
    eval env (x.2 : Var B F) = eval env' (x.2 : Var B F) := by
  have h1 := CircuitType.eval_var_provablePair_prover env x
  have h2 := CircuitType.eval_var_provablePair_prover env' x
  rw [h1, h2] at h
  exact congrArg Prod.snd h

private theorem eval_pair_fst {F : Type} [FiniteField F]
    {A B : TypeMap} [ProvableType A] [ProvableType B]
    (env : Environment F) (x : Var (ProvablePair A B) F) (a : A F) (b : B F)
    (h : eval env x = (a, b)) :
    eval env (x.1 : Var A F) = a := by
  rcases x with ⟨x1, x2⟩
  have h1 := ProvableType.Clean.eval_pair (α := A) (β := B) env x1 x2
  rw [h1] at h
  exact congrArg Prod.fst h

private theorem eval_pair_snd {F : Type} [FiniteField F]
    {A B : TypeMap} [ProvableType A] [ProvableType B]
    (env : Environment F) (x : Var (ProvablePair A B) F) (a : A F) (b : B F)
    (h : eval env x = (a, b)) :
    eval env (x.2 : Var B F) = b := by
  rcases x with ⟨x1, x2⟩
  have h1 := ProvableType.Clean.eval_pair (α := A) (β := B) env x1 x2
  rw [h1] at h
  exact congrArg Prod.snd h

private theorem eval_pair_fst_prover {F : Type} [FiniteField F]
    {A B : TypeMap} [ProvableType A] [ProvableType B]
    (env : ProverEnvironment F) (x : Var (ProvablePair A B) F) (a : A F) (b : B F)
    (h : eval env x = (a, b)) :
    eval env (x.1 : Var A F) = a := by
  rw [CircuitType.eval_var_provablePair_prover] at h
  exact congrArg Prod.fst h

private theorem eval_pair_snd_prover {F : Type} [FiniteField F]
    {A B : TypeMap} [ProvableType A] [ProvableType B]
    (env : ProverEnvironment F) (x : Var (ProvablePair A B) F) (a : A F) (b : B F)
    (h : eval env x = (a, b)) :
    eval env (x.2 : Var B F) = b := by
  rw [CircuitType.eval_var_provablePair_prover] at h
  exact congrArg Prod.snd h

/-! ### `FormalCircuit` constructors -/

/-- Wrap a `FormalCircuit` with all inputs public (`PublicAssumptions := c.Assumptions`). -/
def ofPublic {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : FormalCircuit F Input Output) :
    TopLevelCircuit F Input unit Output where
  base := mapBaseInput c.base (fun x => x.1) eval_pair_fst_of_eq
  PublicAssumptions := c.Assumptions
  Spec := fun pub _ out => c.Spec pub out
  soundness := by
    intro offset env input_var ⟨pub, u⟩ h_eval h_pub h_holds
    exact c.soundness offset env input_var.1 pub (eval_pair_fst env input_var pub u h_eval) h_pub h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, u⟩ h_eval ⟨h_pub, _⟩
    exact ⟨c.completeness offset env input_var.1 h_env pub (eval_pair_fst_prover env input_var pub u h_eval) h_pub, trivial⟩

/-- Wrap a `FormalCircuit` with all inputs private. Requires proving that `c.Assumptions`
    holds unconditionally on private inputs (since the verifier cannot check them). -/
def ofPrivate {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : FormalCircuit F Input Output)
    (hAssump : ∀ prv, c.Assumptions prv := by intros; trivial) :
    TopLevelCircuit F unit Input Output where
  base := mapBaseInput c.base (fun x => x.2) eval_pair_snd_of_eq
  Spec := fun _ prv out => c.Spec prv out
  soundness := by
    intro offset env input_var ⟨u, prv⟩ h_eval _ h_holds
    exact c.soundness offset env input_var.2 prv (eval_pair_snd env input_var u prv h_eval) (hAssump prv) h_holds
  completeness := by
    intro offset env input_var h_env ⟨u, prv⟩ h_eval _
    exact ⟨c.completeness offset env input_var.2 h_env prv (eval_pair_snd_prover env input_var u prv h_eval) (hAssump prv), trivial⟩

/-- Wrap a `FormalCircuit` over `ProvablePair Pub Prv`. Requires showing that
    `c.Assumptions` follows from `PublicAssumptions` on `Pub` alone. -/
def ofSplit {F : Type} [FiniteField F] {Pub Prv Output : TypeMap}
    [ProvableType Pub] [ProvableType Prv] [ProvableType Output]
    (c : FormalCircuit F (ProvablePair Pub Prv) Output)
    (PublicAssumptions : Pub F → Prop := fun _ => True)
    (hAssump : ∀ pub prv, PublicAssumptions pub → c.Assumptions (pub, prv) := by intros; trivial) :
    TopLevelCircuit F Pub Prv Output where
  base := c.base
  PublicAssumptions := PublicAssumptions
  Spec := fun pub prv out => c.Spec (pub, prv) out
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_eval h_pub h_holds
    exact c.soundness offset env input_var (pub, prv) h_eval (hAssump pub prv h_pub) h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, prv⟩ h_eval ⟨h_pub, _⟩
    exact ⟨c.completeness offset env input_var h_env (pub, prv) h_eval (hAssump pub prv h_pub), trivial⟩

/-! ### `GeneralFormalCircuit` constructors -/

/-- Wrap a `GeneralFormalCircuit` with all inputs public, preserving `c.ProverAssumptions`
    in `ProverAssumptions`. Requires showing that `c.Assumptions` depends only on `Pub`
    (not on `ProverData`). -/
def ofGeneralPublic {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : GeneralFormalCircuit F Input Output)
    (PublicAssumptions : Input F → Prop := fun _ => True)
    (hAssump : ∀ pub data, PublicAssumptions pub → c.Assumptions pub data := by intros; trivial) :
    TopLevelCircuit F Input unit Output where
  base := mapBaseInput c.base (fun x => x.1) eval_pair_fst_of_eq
  PublicAssumptions := PublicAssumptions
  ProverAssumptions := fun pub _ => ∀ data hint, c.ProverAssumptions pub data hint
  Spec := fun pub _ out => ∃ data, c.Spec pub out data
  soundness := by
    intro offset env input_var ⟨pub, u⟩ h_eval h_pub h_holds
    have ⟨h_spec, h_req⟩ :=
      c.soundness offset env input_var.1 pub (eval_pair_fst env input_var pub u h_eval) (hAssump pub env.data h_pub) h_holds
    exact ⟨⟨env.data, h_spec⟩, h_req⟩
  completeness := by
    intro offset env input_var h_env ⟨pub, u⟩ h_eval ⟨_, h_prover⟩
    have ⟨h_comp, _⟩ :=
      c.completeness offset env input_var.1 h_env pub (eval_pair_fst_prover env input_var pub u h_eval) (h_prover env.data env.hint)
    exact ⟨h_comp, trivial⟩

/-- Wrap a `GeneralFormalCircuit` with all inputs private, preserving `c.ProverAssumptions`
    in `ProverAssumptions`. Requires showing that `c.Assumptions` holds unconditionally
    (without assuming anything on `Prv` or `ProverData`). -/
def ofGeneralPrivate {F : Type} [FiniteField F] {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    (c : GeneralFormalCircuit F Input Output)
    (hAssump : ∀ prv data, c.Assumptions prv data := by intros; trivial) :
    TopLevelCircuit F unit Input Output where
  base := mapBaseInput c.base (fun x => x.2) eval_pair_snd_of_eq
  ProverAssumptions := fun _ prv => ∀ data hint, c.ProverAssumptions prv data hint
  Spec := fun _ prv out => ∃ data, c.Spec prv out data
  soundness := by
    intro offset env input_var ⟨u, prv⟩ h_eval _ h_holds
    have ⟨h_spec, h_req⟩ :=
      c.soundness offset env input_var.2 prv (eval_pair_snd env input_var u prv h_eval) (hAssump prv env.data) h_holds
    exact ⟨⟨env.data, h_spec⟩, h_req⟩
  completeness := by
    intro offset env input_var h_env ⟨u, prv⟩ h_eval ⟨_, h_prover⟩
    have ⟨h_comp, _⟩ :=
      c.completeness offset env input_var.2 h_env prv (eval_pair_snd_prover env input_var u prv h_eval) (h_prover env.data env.hint)
    exact ⟨h_comp, trivial⟩

/-- Wrap a `GeneralFormalCircuit` over `ProvablePair Pub Prv`, preserving
    `c.ProverAssumptions` in `ProverAssumptions`. Requires showing that `c.Assumptions`
    depends only on `Pub` (not on `Prv` or `ProverData`). -/
def ofGeneralSplit {F : Type} [FiniteField F] {Pub Prv Output : TypeMap}
    [ProvableType Pub] [ProvableType Prv] [ProvableType Output]
    (c : GeneralFormalCircuit F (ProvablePair Pub Prv) Output)
    (PublicAssumptions : Pub F → Prop := fun _ => True)
    (hAssump : ∀ pub prv data, PublicAssumptions pub → c.Assumptions (pub, prv) data := by intros; trivial) :
    TopLevelCircuit F Pub Prv Output where
  base := c.base
  PublicAssumptions := PublicAssumptions
  ProverAssumptions := fun pub prv => ∀ data hint, c.ProverAssumptions (pub, prv) data hint
  Spec := fun pub prv out => ∃ data, c.Spec (pub, prv) out data
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_eval h_pub h_holds
    have ⟨h_spec, h_req⟩ :=
      c.soundness offset env input_var (pub, prv) h_eval (hAssump pub prv env.data h_pub) h_holds
    exact ⟨⟨env.data, h_spec⟩, h_req⟩
  completeness := by
    intro offset env input_var h_env ⟨pub, prv⟩ h_eval ⟨_, h_prover⟩
    have ⟨h_comp, _⟩ :=
      c.completeness offset env input_var h_env (pub, prv) h_eval (h_prover env.data env.hint)
    exact ⟨h_comp, trivial⟩

/-! ### `FormalAssertion` constructors -/

/-- Wrap a `FormalAssertion` with all inputs public (`Output := unit`,
    `ProverAssumptions` includes `c.Spec`). -/
def ofAssertionPublic {F : Type} [FiniteField F] {Input : TypeMap} [ProvableType Input]
    (c : FormalAssertion F Input) :
    TopLevelCircuit F Input unit unit where
  base := mapBaseInput c.base (fun x => x.1) eval_pair_fst_of_eq
  PublicAssumptions := c.Assumptions
  ProverAssumptions := fun pub _ => c.Spec pub
  Spec := fun pub _ _ => c.Spec pub
  soundness := by
    intro offset env input_var ⟨pub, u⟩ h_eval h_pub h_holds
    exact c.soundness offset env input_var.1 pub (eval_pair_fst env input_var pub u h_eval) h_pub h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, u⟩ h_eval ⟨h_pub, h_spec⟩
    exact ⟨c.completeness offset env input_var.1 h_env pub (eval_pair_fst_prover env input_var pub u h_eval) h_pub h_spec, trivial⟩

/-- Wrap a `FormalAssertion` with all inputs private (`Output := unit`,
    `ProverAssumptions` includes `c.Spec`). Requires proving `c.Assumptions`
    unconditionally on private inputs. -/
def ofAssertionPrivate {F : Type} [FiniteField F] {Input : TypeMap} [ProvableType Input]
    (c : FormalAssertion F Input)
    (hAssump : ∀ prv, c.Assumptions prv := by intros; trivial) :
    TopLevelCircuit F unit Input unit where
  base := mapBaseInput c.base (fun x => x.2) eval_pair_snd_of_eq
  ProverAssumptions := fun _ prv => c.Spec prv
  Spec := fun _ prv _ => c.Spec prv
  soundness := by
    intro offset env input_var ⟨u, prv⟩ h_eval _ h_holds
    exact c.soundness offset env input_var.2 prv (eval_pair_snd env input_var u prv h_eval) (hAssump prv) h_holds
  completeness := by
    intro offset env input_var h_env ⟨u, prv⟩ h_eval ⟨_, h_spec⟩
    exact ⟨c.completeness offset env input_var.2 h_env prv (eval_pair_snd_prover env input_var u prv h_eval) (hAssump prv) h_spec, trivial⟩

/-- Wrap a `FormalAssertion` over `ProvablePair Pub Prv` (`Output := unit`,
    `ProverAssumptions` includes `c.Spec`). Requires showing that `c.Assumptions`
    follows from `PublicAssumptions` on `Pub` alone. -/
def ofAssertionSplit {F : Type} [FiniteField F] {Pub Prv : TypeMap}
    [ProvableType Pub] [ProvableType Prv]
    (c : FormalAssertion F (ProvablePair Pub Prv))
    (PublicAssumptions : Pub F → Prop := fun _ => True)
    (hAssump : ∀ pub prv, PublicAssumptions pub → c.Assumptions (pub, prv) := by intros; trivial) :
    TopLevelCircuit F Pub Prv unit where
  base := c.base
  PublicAssumptions := PublicAssumptions
  ProverAssumptions := fun pub prv => c.Spec (pub, prv)
  Spec := fun pub prv _ => c.Spec (pub, prv)
  soundness := by
    intro offset env input_var ⟨pub, prv⟩ h_eval h_pub h_holds
    exact c.soundness offset env input_var (pub, prv) h_eval (hAssump pub prv h_pub) h_holds
  completeness := by
    intro offset env input_var h_env ⟨pub, prv⟩ h_eval ⟨h_pub, h_spec⟩
    exact ⟨c.completeness offset env input_var h_env (pub, prv) h_eval (hAssump pub prv h_pub) h_spec, trivial⟩

end TopLevelCircuit

end Backends.Circom
