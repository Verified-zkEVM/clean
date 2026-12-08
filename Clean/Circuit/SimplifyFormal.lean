/-
Certified simplification of formal circuits.

`FormalCircuit.simplify` turns a formal circuit into another formal circuit with the same
`Assumptions` and `Spec` and fewer constraints: the operations are flattened and the
asserts are simplified by the certified multi-round pass of `Clean.Circuit.Simplify`. The
soundness, completeness, and `computableWitnesses` proofs of the result are derived from
those of the original.

## Scope

The pass only rewrites asserts, and the packaging applies it when the flattened operations
contain no lookups and no interactions. Otherwise the circuit's operations are left
unchanged, so `FormalCircuit.simplify` is total and needs no hypotheses.

## What is preserved

Witness operations are untouched, so witness generators, variable numbering, `localLength`,
and `computableWitnesses` are unchanged; only asserts are removed or rewritten. The
forbidden variables (backed by an O(1) `Std.HashSet ℕ`) are those occurring in the
circuit's input and output, which is exactly what `Spec` talks about.
-/
module

public import Clean.Circuit.Simplify
public import Clean.Circuit.Formal
public import Clean.Circuit.Theorems
public import Clean.Circuit.Subcircuit
public import Std.Data.HashSet

@[expose] public section

namespace Clean

variable {F : Type} [FiniteField F]

namespace Circuit.Simplify

/-! ## Flat operations as subcircuit-free operations -/

def ofFlat : List (FlatOperation F) → Operations F
  | [] => []
  | .witness m c :: ops => .witness m c :: ofFlat ops
  | .assert e :: ops => .assert e :: ofFlat ops
  | .lookup l :: ops => .lookup l :: ofFlat ops
  | .interact i :: ops => .interact i :: ofFlat ops

theorem toFlat_ofFlat : ∀ l : List (FlatOperation F), (ofFlat l).toFlat = l
  | [] => rfl
  | .witness _ _ :: ops => by simp [ofFlat, Operations.toFlat, toFlat_ofFlat ops]
  | .assert _ :: ops => by simp [ofFlat, Operations.toFlat, toFlat_ofFlat ops]
  | .lookup _ :: ops => by simp [ofFlat, Operations.toFlat, toFlat_ofFlat ops]
  | .interact _ :: ops => by simp [ofFlat, Operations.toFlat, toFlat_ofFlat ops]

theorem localLength_ofFlat : ∀ l : List (FlatOperation F),
    Operations.localLength (ofFlat l) = FlatOperation.localLength l
  | [] => rfl
  | .witness _ _ :: ops => by
    simp [ofFlat, Operations.localLength, FlatOperation.localLength, localLength_ofFlat ops]
  | .assert _ :: ops => by
    simp [ofFlat, Operations.localLength, FlatOperation.localLength, localLength_ofFlat ops]
  | .lookup _ :: ops => by
    simp [ofFlat, Operations.localLength, FlatOperation.localLength, localLength_ofFlat ops]
  | .interact _ :: ops => by
    simp [ofFlat, Operations.localLength, FlatOperation.localLength, localLength_ofFlat ops]

theorem interactions_ofFlat : ∀ l : List (FlatOperation F),
    Operations.interactions (ofFlat l) = FlatOperation.interactions l
  | [] => rfl
  | .witness _ _ :: ops => by
    simp [ofFlat, Operations.interactions, FlatOperation.interactions, interactions_ofFlat ops]
  | .assert _ :: ops => by
    simp [ofFlat, Operations.interactions, FlatOperation.interactions, interactions_ofFlat ops]
  | .lookup _ :: ops => by
    simp [ofFlat, Operations.interactions, FlatOperation.interactions, interactions_ofFlat ops]
  | .interact _ :: ops => by
    simp [ofFlat, Operations.interactions, FlatOperation.interactions, interactions_ofFlat ops]

theorem subcircuits_ofFlat : ∀ l : List (FlatOperation F), Operations.subcircuits (ofFlat l) = []
  | [] => rfl
  | .witness _ _ :: ops => by simp [ofFlat, Operations.subcircuits, subcircuits_ofFlat ops]
  | .assert _ :: ops => by simp [ofFlat, Operations.subcircuits, subcircuits_ofFlat ops]
  | .lookup _ :: ops => by simp [ofFlat, Operations.subcircuits, subcircuits_ofFlat ops]
  | .interact _ :: ops => by simp [ofFlat, Operations.subcircuits, subcircuits_ofFlat ops]

theorem subcircuitChannelsWithGuarantees_ofFlat (l : List (FlatOperation F)) :
    Operations.subcircuitChannelsWithGuarantees (ofFlat l) = [] := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [ofFlat, Operations.subcircuitChannelsWithGuarantees] at ih ⊢ <;> exact ih

theorem subcircuitChannelsWithRequirements_ofFlat (l : List (FlatOperation F)) :
    Operations.subcircuitChannelsWithRequirements (ofFlat l) = [] := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [ofFlat, Operations.subcircuitChannelsWithRequirements] at ih ⊢ <;> exact ih

theorem shallowChannels_ofFlat (l : List (FlatOperation F))
    (h : FlatOperation.interactions l = []) : Operations.shallowChannels (ofFlat l) = [] := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | interact i => simp [FlatOperation.interactions] at h
    | witness m c =>
      simp only [FlatOperation.interactions] at h
      simp [ofFlat, Operations.shallowChannels] at ih ⊢
      exact ih h
    | assert e =>
      simp only [FlatOperation.interactions] at h
      simp [ofFlat, Operations.shallowChannels] at ih ⊢
      exact ih h
    | lookup l =>
      simp only [FlatOperation.interactions] at h
      simp [ofFlat, Operations.shallowChannels] at ih ⊢
      exact ih h

theorem shallowConstraints_ofFlat (l : List (FlatOperation F)) :
    Operations.shallowConstraints (ofFlat l) = FlatOperation.constraints l := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [ofFlat, Operations.shallowConstraints, FlatOperation.constraints] at ih ⊢ <;> exact ih

theorem shallowLookups_ofFlat (l : List (FlatOperation F)) :
    Operations.shallowLookups (ofFlat l) = FlatOperation.lookups l := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [ofFlat, Operations.shallowLookups, FlatOperation.lookups] at ih ⊢ <;> exact ih

theorem shallowInteractions_ofFlat (l : List (FlatOperation F)) :
    Operations.shallowInteractions (ofFlat l) = FlatOperation.interactions l := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [ofFlat, Operations.shallowInteractions, FlatOperation.interactions] at ih ⊢ <;> exact ih

theorem shallowWitnessOperations_ofFlat (l : List (FlatOperation F)) :
    Operations.shallowWitnessOperations (ofFlat l) = FlatOperation.witnessOperations l := by
  induction l with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [ofFlat, Operations.shallowWitnessOperations, FlatOperation.witnessOperations] at ih ⊢ <;> exact ih

/-- `forAllNoOffset` on subcircuit-free operations is `forAllNoOffset` on the flat ones. -/
theorem forAllNoOffset_ofFlat (cond : ConditionNoOffset F) (l : List (FlatOperation F)) :
    Operations.forAllNoOffset cond (ofFlat l) ↔
      FlatOperation.forAllNoOffset
        { witness := cond.witness, assert := cond.assert, lookup := cond.lookup,
          interact := cond.interact } l := by
  rw [Operations.forAllNoOffset_iff_forall_mem, FlatOperation.forAllNoOffset_iff_forall_mem,
    shallowConstraints_ofFlat, shallowLookups_ofFlat, shallowInteractions_ofFlat,
    shallowWitnessOperations_ofFlat, subcircuits_ofFlat]
  simp

/-- With no lookups and no interactions, only the assert condition matters. -/
theorem forAllNoOffset_ofFlat_of_noChannels (cond : ConditionNoOffset F)
    {l : List (FlatOperation F)} (hl : FlatOperation.lookups l = [])
    (hi : FlatOperation.interactions l = []) (hw : ∀ m c, cond.witness m c) :
    Operations.forAllNoOffset cond (ofFlat l) ↔ ∀ e ∈ FlatOperation.constraints l, cond.assert e := by
  rw [forAllNoOffset_ofFlat, FlatOperation.forAllNoOffset_iff_forall_mem, hl, hi]
  simp [hw]

theorem forAll_ofFlat_iff (cond : Condition F) :
    ∀ (n : ℕ) (l : List (FlatOperation F)),
      Operations.forAll n cond (ofFlat l) ↔ FlatOperation.forAll n cond l
  | _, [] => Iff.rfl
  | n, .witness m c :: ops => by
    simp only [ofFlat, Operations.forAll, FlatOperation.forAll, forAll_ofFlat_iff cond _ ops]
  | n, .assert e :: ops => by
    simp only [ofFlat, Operations.forAll, FlatOperation.forAll, forAll_ofFlat_iff cond _ ops]
  | n, .lookup l :: ops => by
    simp only [ofFlat, Operations.forAll, FlatOperation.forAll, forAll_ofFlat_iff cond _ ops]
  | n, .interact i :: ops => by
    simp only [ofFlat, Operations.forAll, FlatOperation.forAll, forAll_ofFlat_iff cond _ ops]

theorem forAll_ofFlat_trivial (cond : Condition F) (hw : ∀ n m c, cond.witness n m c)
    (ha : ∀ n e, cond.assert n e) (hl : ∀ n l, cond.lookup n l) (hi : ∀ n i, cond.interact n i) :
    ∀ (n : ℕ) (l : List (FlatOperation F)), Operations.forAll n cond (ofFlat l)
  | _, [] => trivial
  | _, .witness _ _ :: ops => ⟨hw _ _ _, forAll_ofFlat_trivial cond hw ha hl hi _ ops⟩
  | _, .assert _ :: ops => ⟨ha _ _, forAll_ofFlat_trivial cond hw ha hl hi _ ops⟩
  | _, .lookup _ :: ops => ⟨hl _ _, forAll_ofFlat_trivial cond hw ha hl hi _ ops⟩
  | _, .interact _ :: ops => ⟨hi _ _, forAll_ofFlat_trivial cond hw ha hl hi _ ops⟩

theorem subcircuitsConsistent_ofFlat (n : ℕ) (l : List (FlatOperation F)) :
    Operations.SubcircuitsConsistent n (ofFlat l) :=
  forAll_ofFlat_trivial _ (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => trivial) n l

theorem usesLocalWitnessesCompleteness_ofFlat (env : ProverEnvironment F) :
    ∀ (n : ℕ) (l : List (FlatOperation F)),
      env.UsesLocalWitnessesCompleteness n (ofFlat l) ↔ env.UsesLocalWitnessesFlat n l
  | n, [] => by simp [ofFlat, ProverEnvironment.UsesLocalWitnessesCompleteness,
      ProverEnvironment.UsesLocalWitnessesFlat, FlatOperation.forAll]
  | n, .witness m c :: ops => by
    simp only [ofFlat, ProverEnvironment.UsesLocalWitnessesCompleteness,
      ProverEnvironment.UsesLocalWitnessesFlat, FlatOperation.forAll]
    rw [← ProverEnvironment.UsesLocalWitnessesFlat, usesLocalWitnessesCompleteness_ofFlat env, Nat.add_comm]
  | n, .assert _ :: ops => by
    simp only [ofFlat, ProverEnvironment.UsesLocalWitnessesCompleteness,
      ProverEnvironment.UsesLocalWitnessesFlat, FlatOperation.forAll]
    rw [← ProverEnvironment.UsesLocalWitnessesFlat, usesLocalWitnessesCompleteness_ofFlat env]
    simp
  | n, .lookup _ :: ops => by
    simp only [ofFlat, ProverEnvironment.UsesLocalWitnessesCompleteness,
      ProverEnvironment.UsesLocalWitnessesFlat, FlatOperation.forAll]
    rw [← ProverEnvironment.UsesLocalWitnessesFlat, usesLocalWitnessesCompleteness_ofFlat env]
    simp
  | n, .interact _ :: ops => by
    simp only [ofFlat, ProverEnvironment.UsesLocalWitnessesCompleteness,
      ProverEnvironment.UsesLocalWitnessesFlat, FlatOperation.forAll]
    rw [← ProverEnvironment.UsesLocalWitnessesFlat, usesLocalWitnessesCompleteness_ofFlat env]
    simp

/-! ## Facts about the pass that the packaging needs -/

omit [FiniteField F] in
theorem interactions_dropAsserts : ∀ ops : List (FlatOperation F),
    FlatOperation.interactions (dropAsserts ops) = FlatOperation.interactions ops
  | [] => rfl
  | .assert _ :: ops => by simp [dropAsserts, FlatOperation.interactions, interactions_dropAsserts ops]
  | .witness _ _ :: ops => by simp [dropAsserts, FlatOperation.interactions, interactions_dropAsserts ops]
  | .lookup _ :: ops => by simp [dropAsserts, FlatOperation.interactions, interactions_dropAsserts ops]
  | .interact _ :: ops => by simp [dropAsserts, FlatOperation.interactions, interactions_dropAsserts ops]

omit [FiniteField F] in
theorem localLength_dropAsserts : ∀ ops : List (FlatOperation F),
    FlatOperation.localLength (dropAsserts ops) = FlatOperation.localLength ops
  | [] => rfl
  | .assert _ :: ops => by simp [dropAsserts, FlatOperation.localLength, localLength_dropAsserts ops]
  | .witness _ _ :: ops => by simp [dropAsserts, FlatOperation.localLength, localLength_dropAsserts ops]
  | .lookup _ :: ops => by simp [dropAsserts, FlatOperation.localLength, localLength_dropAsserts ops]
  | .interact _ :: ops => by simp [dropAsserts, FlatOperation.localLength, localLength_dropAsserts ops]

theorem forAll_dropAsserts (cond : Condition F) (ha : ∀ n e, cond.assert n e) :
    ∀ (n : ℕ) (ops : List (FlatOperation F)),
      FlatOperation.forAll n cond (dropAsserts ops) ↔ FlatOperation.forAll n cond ops
  | _, [] => Iff.rfl
  | n, .assert e :: ops => by
    simp only [dropAsserts, FlatOperation.forAll, forAll_dropAsserts cond ha n ops, ha n e, true_and]
  | n, .witness _ _ :: ops => by
    simp only [dropAsserts, FlatOperation.forAll, forAll_dropAsserts cond ha _ ops]
  | n, .lookup _ :: ops => by
    simp only [dropAsserts, FlatOperation.forAll, forAll_dropAsserts cond ha _ ops]
  | n, .interact _ :: ops => by
    simp only [dropAsserts, FlatOperation.forAll, forAll_dropAsserts cond ha _ ops]

theorem localLength_simplifyFlat (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (maxRounds : ℕ) :
    FlatOperation.localLength (simplifyFlat fb m ops maxRounds) = FlatOperation.localLength ops := by
  rw [← localLength_dropAsserts, dropAsserts_simplifyFlat, localLength_dropAsserts]

theorem lookups_simplifyFlat (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (maxRounds : ℕ) :
    FlatOperation.lookups (simplifyFlat fb m ops maxRounds) = FlatOperation.lookups ops := by
  rw [← lookups_dropAsserts, dropAsserts_simplifyFlat, lookups_dropAsserts]

theorem interactions_simplifyFlat (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (maxRounds : ℕ) :
    FlatOperation.interactions (simplifyFlat fb m ops maxRounds) = FlatOperation.interactions ops := by
  rw [← interactions_dropAsserts, dropAsserts_simplifyFlat, interactions_dropAsserts]

theorem usesLocalWitnessesFlat_simplifyFlat (env : ProverEnvironment F) (fb : ℕ → Bool) (m : ℕ)
    (n : ℕ) (ops : List (FlatOperation F)) (maxRounds : ℕ) :
    env.UsesLocalWitnessesFlat n (simplifyFlat fb m ops maxRounds) ↔ env.UsesLocalWitnessesFlat n ops := by
  simp only [ProverEnvironment.UsesLocalWitnessesFlat]
  rw [← forAll_dropAsserts _ (fun _ _ => trivial) n (simplifyFlat fb m ops maxRounds),
    dropAsserts_simplifyFlat, forAll_dropAsserts _ (fun _ _ => trivial)]

/-! ## Variables of circuit values and O(1) forbidden set -/

section
variable {M : TypeMap} [ProvableType M]

/-- Variables occurring in a circuit value made of expressions. -/
def varsOf (x : M (Expression F)) : List ℕ :=
  (toElements x).toList.flatMap Expression.vars

/-- Evaluation of a circuit value only depends on the variables that occur in it. -/
theorem eval_congr_of_vars {env env' : Environment F} {x : M (Expression F)}
    (h : ∀ v ∈ varsOf x, env.get v = env'.get v) :
    (Eval.eval env x : M F) = Eval.eval env' x := by
  rw [← fromElements_eval_toElements, ← fromElements_eval_toElements]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_map]
  apply Expression.eval_congr
  intro v hv
  apply h
  simp only [varsOf, List.mem_flatMap]
  exact ⟨(toElements x)[i], by simp, hv⟩

end

private theorem foldl_insert_contains (l : List ℕ) (s : Std.HashSet ℕ) (v : ℕ) :
    (l.foldl (fun acc x => acc.insert x) s).contains v = true ↔ s.contains v = true ∨ v ∈ l := by
  induction l generalizing s with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq,
      List.mem_cons]
    tauto

section
variable {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]

/-- O(1)-lookup forbidden predicate backed by a `Std.HashSet ℕ` containing all variables
of `input` and `out`. -/
def forbiddenOf (input : Var Input F) (out : Var Output F) : ℕ → Bool :=
  let s : Std.HashSet ℕ :=
    (varsOf (M := Input) input ++ varsOf (M := Output) out).foldl (fun acc x => acc.insert x) ∅
  fun v => s.contains v

omit [FiniteField F] in
theorem forbiddenOf_input {input : Var Input F} {out : Var Output F} {v : ℕ}
    (h : v ∈ varsOf (M := Input) input) : forbiddenOf input out v = true := by
  unfold forbiddenOf
  rw [foldl_insert_contains]
  exact .inr (List.mem_append_left _ h)

omit [FiniteField F] in
theorem forbiddenOf_output {input : Var Input F} {out : Var Output F} {v : ℕ}
    (h : v ∈ varsOf (M := Output) out) : forbiddenOf input out v = true := by
  unfold forbiddenOf
  rw [foldl_insert_contains]
  exact .inr (List.mem_append_right _ h)

/-- Whether flat operations are in the simplifier's scope: no lookups and no interactions. -/
def inScope (l : List (FlatOperation F)) : Bool :=
  (FlatOperation.lookups l).isEmpty && (FlatOperation.interactions l).isEmpty

omit [FiniteField F] in
theorem inScope_iff {l : List (FlatOperation F)} :
    inScope l = true ↔ FlatOperation.lookups l = [] ∧ FlatOperation.interactions l = [] := by
  simp [inScope, List.isEmpty_iff]

/-- Simplify one run of a circuit: flatten and simplify the asserts when in scope,
leave the operations unchanged otherwise. -/
def simplifyOps (input : Var Input F) (out : Var Output F) (maxVars : ℕ) (maxRounds : ℕ)
    (ops : Operations F) : Operations F :=
  if inScope ops.toFlat then ofFlat (simplifyFlat (forbiddenOf input out) maxVars ops.toFlat maxRounds)
  else ops

theorem localLength_simplifyOps (input : Var Input F) (out : Var Output F)
    (maxVars maxRounds : ℕ) (ops : Operations F) :
    Operations.localLength (simplifyOps input out maxVars maxRounds ops) = ops.localLength := by
  unfold simplifyOps
  split_ifs
  · rw [localLength_ofFlat, localLength_simplifyFlat, FlatOperation.localLength_toFlat]
  · rfl

/-- The main function of the simplified circuit. -/
def simplifyMain (c : FormalCircuit F Input Output) (maxVars : ℕ) (maxRounds : ℕ := 10) :
    Var Input F → Circuit F (Var Output F) :=
  fun input offset =>
    ((c.main input offset).1,
      simplifyOps input (c.output input offset) maxVars maxRounds (c.main input offset).2)

theorem simplifyMain_operations (c : FormalCircuit F Input Output) (maxVars maxRounds : ℕ)
    (input : Var Input F) (offset : ℕ) :
    (simplifyMain c maxVars maxRounds input).operations offset =
      simplifyOps input (c.output input offset) maxVars maxRounds ((c.main input).operations offset) :=
  rfl

theorem simplifyMain_output (c : FormalCircuit F Input Output) (maxVars maxRounds : ℕ)
    (input : Var Input F) (offset : ℕ) :
    (simplifyMain c maxVars maxRounds input).output offset = c.output input offset :=
  c.elaborated.output_eq input offset

private theorem flatForAll_imp_of_forall {P : Prop}
    {w : ℕ → (m : ℕ) → WitgenIR F m → Prop}
    {sc : (n : ℕ) → (m : ℕ) → Subcircuit F m → Prop} :
    ∀ (n : ℕ) (l : List (FlatOperation F)),
      (P → FlatOperation.forAll n { witness := w } l) →
      FlatOperation.forAll n { witness n' m c := P → w n' m c, subcircuit := sc } l
  | _, [], _ => trivial
  | n, .witness m _ :: ops, h =>
    ⟨fun hp => (h hp).1, flatForAll_imp_of_forall (n + m) ops (fun hp => (h hp).2)⟩
  | n, .assert _ :: ops, h =>
    ⟨trivial, flatForAll_imp_of_forall n ops (fun hp => (h hp).2)⟩
  | n, .lookup _ :: ops, h =>
    ⟨trivial, flatForAll_imp_of_forall n ops (fun hp => (h hp).2)⟩
  | n, .interact _ :: ops, h =>
    ⟨trivial, flatForAll_imp_of_forall n ops (fun hp => (h hp).2)⟩

end

end Circuit.Simplify

/-! ## The simplified formal circuit -/

section
open Circuit.Simplify
variable {Input Output : TypeMap} [ProvableType Input] [ProvableType Output]

/-- **Certified simplification of a formal circuit.** Same input and output types, same
`Assumptions` and `Spec`; the operations are flattened and their asserts simplified via
multi-round substitution (when in scope). -/
def FormalCircuit.simplify (c : FormalCircuit F Input Output)
    (maxVars : ℕ := 1) (maxRounds : ℕ := 10) : FormalCircuit F Input Output where
  name := c.name ++ " (simplified)"
  main := simplifyMain c maxVars maxRounds
  elaborated := {
    localLength := c.elaborated.localLength
    localLength_eq := fun input offset => by
      show Operations.localLength ((simplifyMain c maxVars maxRounds input).operations offset) = _
      rw [simplifyMain_operations, localLength_simplifyOps]
      exact c.elaborated.localLength_eq input offset
    output := c.elaborated.output
    output_eq := fun input offset => simplifyMain_output c maxVars maxRounds input offset
    subcircuitsConsistent := fun input offset => by
      rw [simplifyMain_operations]
      unfold simplifyOps
      split_ifs
      · exact subcircuitsConsistent_ofFlat _ _
      · exact c.elaborated.subcircuitsConsistent input offset
    channelsWithGuarantees := c.elaborated.channelsWithGuarantees
    channelsLawful := fun input offset => by
      rw [simplifyMain_operations]
      unfold simplifyOps
      split_ifs with h
      · obtain ⟨_, hi⟩ := inScope_iff.mp h
        have hi' : FlatOperation.interactions
            (simplifyFlat (forbiddenOf input (c.output input offset)) maxVars
              ((c.main input).operations offset).toFlat maxRounds) = [] := by
          rw [interactions_simplifyFlat]; exact hi
        unfold Operations.ChannelsLawful
        refine ⟨by simp [subcircuitChannelsWithGuarantees_ofFlat], fun env => ?_, ?_⟩
        · rw [Operations.InChannelsOrGuarantees, forAllNoOffset_ofFlat,
            FlatOperation.forAllNoOffset_iff_forall_mem, hi']
          simp
        · simp [Operations.SubcircuitChannelsLawful, subcircuits_ofFlat]
      · exact c.elaborated.channelsLawful input offset
  }
  exposedChannels := c.exposedChannels
  exposedChannels_eq := fun input offset => by
    rw [simplifyMain_operations]
    unfold simplifyOps
    split_ifs with h
    · intro exposed hexp
      have horig := c.exposedChannels_eq input offset exposed hexp
      rw [← horig]
      simp only [Operations.interactionsWith, interactions_ofFlat, interactions_simplifyFlat,
        Operations.interactions_toFlat]
    · exact c.exposedChannels_eq input offset
  channelsWithRequirements := c.channelsWithRequirements
  requirementsChannelsLawful := fun input offset => by
    rw [simplifyMain_operations]
    unfold simplifyOps
    split_ifs with h
    · obtain ⟨_, hi⟩ := inScope_iff.mp h
      have hi' : FlatOperation.interactions
          (simplifyFlat (forbiddenOf input (c.output input offset)) maxVars
            ((c.main input).operations offset).toFlat maxRounds) = [] := by
        rw [interactions_simplifyFlat]; exact hi
      unfold Operations.RequirementsChannelsLawful
      refine ⟨by simp [subcircuitChannelsWithRequirements_ofFlat], ?_, fun env _ => ?_⟩
      · rw [shallowChannels_ofFlat _ hi']
        simp
      · rw [Operations.InChannelsOrRequirements, forAllNoOffset_ofFlat,
          FlatOperation.forAllNoOffset_iff_forall_mem, hi']
        simp
    · exact c.requirementsChannelsLawful input offset
  computableWitnesses := by
    intro n input env env'
    refine ⟨?_, ?_⟩
    · rw [simplifyMain_operations]
      unfold simplifyOps
      split_ifs with h
      · rw [forAll_ofFlat_iff]
        apply flatForAll_imp_of_forall
        intro hinput
        rw [← forAll_dropAsserts _ (fun _ _ => trivial) n, dropAsserts_simplifyFlat,
          forAll_dropAsserts _ (fun _ _ => trivial)]
        have hc := (c.base.computableWitnesses' (n := n) hinput).1
        change ((c.main input).operations n).forAllFlat n
          { witness n' _ compute := env.AgreesBelow n' env' → compute.eval env = compute.eval env' } at hc
        exact (Operations.forAll_toFlat_iff n _ _).mpr hc
      · exact (c.computableWitnesses n input env env').1
    · intro hinput
      have hlen : (simplifyMain c maxVars maxRounds input).localLength n =
          (c.main input).localLength n :=
        localLength_simplifyOps input (c.output input n) maxVars maxRounds _
      have hout : (simplifyMain c maxVars maxRounds input).output n = (c.main input).output n := by
        rw [simplifyMain_output, c.elaborated.output_eq]
        rfl
      rw [hlen, hout]
      exact (c.computableWitnesses n input env env').2 hinput
  Assumptions := c.Assumptions
  Spec := c.Spec
  soundness := by
    intro offset env input_var input hinput hA hholds
    rw [simplifyMain_operations] at hholds ⊢
    unfold simplifyOps at hholds ⊢
    split_ifs at hholds ⊢ with h
    · obtain ⟨hl, hi⟩ := inScope_iff.mp h
      have hl' : FlatOperation.lookups
          (simplifyFlat (forbiddenOf input_var (c.output input_var offset)) maxVars
            ((c.main input_var).operations offset).toFlat maxRounds) = [] := by
        rw [lookups_simplifyFlat]; exact hl
      have hi' : FlatOperation.interactions
          (simplifyFlat (forbiddenOf input_var (c.output input_var offset)) maxVars
            ((c.main input_var).operations offset).toFlat maxRounds) = [] := by
        rw [interactions_simplifyFlat]; exact hi
      have hasserts := (forAllNoOffset_ofFlat_of_noChannels _ hl' hi' (fun _ _ => trivial)).mp hholds
      have hflat' : ConstraintsHoldFlat env
          (simplifyFlat (forbiddenOf input_var (c.output input_var offset)) maxVars
            ((c.main input_var).operations offset).toFlat maxRounds) := by
        rw [FlatOperation.constraintsHoldFlat_iff_forall_mem, hl']
        exact ⟨hasserts, by simp⟩
      obtain ⟨env', hagree, _, hflat⟩ :=
        simplifyFlat_sound (forbiddenOf input_var (c.output input_var offset)) maxVars
          ((c.main input_var).operations offset).toFlat (by rw [hl]; simp) env maxRounds hflat'
      have hhold := Circuit.constraintsHold_toFlat_iff.mp hflat
      have hg : ((c.main input_var).operations offset).FullGuarantees env' := by
        intro i hi''
        rw [← Operations.interactions_toFlat, hi] at hi''
        simp at hi''
      have hs := Circuit.can_replace_soundness hhold hg
      have hin : Eval.eval env' input_var = Eval.eval env input_var :=
        eval_congr_of_vars (M := Input) fun v hv =>
          hagree v (forbiddenOf_input (out := c.output input_var offset) hv)
      have hout : Eval.eval env' (c.output input_var offset) = Eval.eval env (c.output input_var offset) :=
        eval_congr_of_vars (M := Output) fun v hv =>
          hagree v (forbiddenOf_output (input := input_var) hv)
      have hspec := c.soundness offset env' input_var input (hin.trans hinput) hA hs
      refine ⟨?_, ?_⟩
      · show c.Spec input (Eval.eval env (c.output input_var offset))
        rw [← hout]
        exact hspec.1
      · rw [Operations.Requirements, forAllNoOffset_ofFlat, FlatOperation.forAllNoOffset_iff_forall_mem, hi']
        simp
    · exact c.soundness offset env input_var input hinput hA hholds
  completeness := by
    intro offset env input_var henv input hinput hA
    rw [simplifyMain_operations] at henv ⊢
    unfold simplifyOps at henv ⊢
    split_ifs at henv ⊢ with h
    · obtain ⟨hl, hi⟩ := inScope_iff.mp h
      have hl' : FlatOperation.lookups
          (simplifyFlat (forbiddenOf input_var (c.output input_var offset)) maxVars
            ((c.main input_var).operations offset).toFlat maxRounds) = [] := by
        rw [lookups_simplifyFlat]; exact hl
      have hi' : FlatOperation.interactions
          (simplifyFlat (forbiddenOf input_var (c.output input_var offset)) maxVars
            ((c.main input_var).operations offset).toFlat maxRounds) = [] := by
        rw [interactions_simplifyFlat]; exact hi
      have hconsistent := c.elaborated.subcircuitsConsistent input_var offset
      have hw : env.UsesLocalWitnesses offset ((c.main input_var).operations offset) := by
        rw [ProverEnvironment.usesLocalWitnesses_iff_flat, ← usesLocalWitnessesFlat_simplifyFlat env
          (forbiddenOf input_var (c.output input_var offset)) maxVars _ _ maxRounds]
        exact (usesLocalWitnessesCompleteness_ofFlat env _ _).mp henv
      have hwc := env.can_replace_usesLocalWitnessesCompleteness hconsistent hw
      have hc := c.completeness offset env input_var hwc input hinput hA
      have hhold := Circuit.can_replace_completeness hconsistent hw hc
      have hflat := Circuit.constraintsHold_toFlat_iff.mpr hhold
      have hflat' := simplifyFlat_complete (forbiddenOf input_var (c.output input_var offset)) maxVars
        ((c.main input_var).operations offset).toFlat env.toEnvironment hflat maxRounds
      rw [ConstraintsHold.Completeness, forAllNoOffset_ofFlat_of_noChannels _ hl' hi' (fun _ _ => trivial)]
      exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp hflat').1
    · exact c.completeness offset env input_var henv input hinput hA

end

end Clean
