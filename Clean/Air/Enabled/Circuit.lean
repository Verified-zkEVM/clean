module

public import Clean.Air.FlatComponent
public import Clean.Gadgets.Boolean

@[expose] public section

/-!
# Enabling a row circuit

Gate a bundled circuit's assertions and channel multiplicities, retaining its witness programs.
The selector is the last witness, so every existing variable keeps its index. The wrapper's
honest witness program sets the selector to one. Padding supplies complete rows separately.
-/

namespace Clean.Air.Flat.Enabled
variable {F : Type} {n : ℕ}

def gateInteraction (e : Expression F) (i : AbstractInteraction F) : AbstractInteraction F :=
  { i with mult := e.mul i.mult }

def gate (e : Expression F) : FlatOperation F → FlatOperation F
  | .assert f => .assert (e.mul f)
  | .interact i => .interact (gateInteraction e i)
  | op => op

variable (e : Expression F) (ops : List (FlatOperation F))

lemma constraints_gate :
    FlatOperation.constraints (ops.map (gate e)) = (FlatOperation.constraints ops).map (e.mul ·) := by
  induction ops using FlatOperation.induct <;> simp_all [gate, FlatOperation.constraints]

lemma interactions_gate :
    FlatOperation.interactions (ops.map (gate e)) =
      (FlatOperation.interactions ops).map (gateInteraction e) := by
  induction ops using FlatOperation.induct <;> simp_all [gate, FlatOperation.interactions]

lemma lookups_gate :
    FlatOperation.lookups (ops.map (gate e)) = FlatOperation.lookups ops := by
  induction ops using FlatOperation.induct <;> simp_all [gate, FlatOperation.lookups]

lemma length_gate :
    FlatOperation.localLength (ops.map (gate e)) = FlatOperation.localLength ops := by
  induction ops using FlatOperation.induct <;> simp_all [gate, FlatOperation.localLength]

variable [FiniteField F]

lemma witnesses_gate (P : ℕ → (m : ℕ) → WitgenIR F m → Prop) (offset : ℕ) :
    FlatOperation.forAll offset { witness := P } (ops.map (gate e)) ↔
      FlatOperation.forAll offset { witness := P } ops := by
  induction ops using FlatOperation.induct generalizing offset <;>
    simp_all [gate, FlatOperation.forAll]

lemma constraints_gate_one {env : Environment F} (h : e.eval env = 1) :
    ConstraintsHoldFlat env (ops.map (gate e)) ↔ ConstraintsHoldFlat env ops := by
  simp [FlatOperation.constraintsHoldFlat_iff_forall_mem, constraints_gate, lookups_gate, eval_mul, h]

lemma guarantees_gate_one {env : Environment F} (h : e.eval env = 1) :
    FlatOperation.Guarantees env (ops.map (gate e)) ↔ FlatOperation.Guarantees env ops := by
  simp [FlatOperation.guarantees_iff_forall_mem, interactions_gate, AbstractInteraction.Guarantees,
    gateInteraction, eval_mul, h]

def gatedOps (s : Subcircuit F n) : NestedOperations F :=
  .nested ("enabled", (s.ops.toFlat.map (gate e)).map NestedOperations.single)

lemma gatedOps_flat (s : Subcircuit F n) :
    (gatedOps e s).toFlat = s.ops.toFlat.map (gate e) := by
  simp [gatedOps, NestedOperations.toFlat, List.flatMap_map, Function.comp_def, ← List.map_eq_flatMap]

/-- At zero multiplicity, typed channels impose no requirements. Raw channels can have
arbitrary predicates, so the component states this assumption explicitly. -/
def Inactive (channels : List (RawChannel F)) (data : ProverData F) :=
  ∀ ch ∈ channels, ∀ dir msg, ch.Requirements dir 0 msg data

def gated (s : Subcircuit F n) (law : s.ChannelsLawful) : Subcircuit F n where
  ops := gatedOps e s
  localLength := s.localLength
  localLength_eq := by rw [gatedOps_flat, length_gate, s.localLength_eq]
  channelsWithGuarantees := s.channelsWithGuarantees ++ s.channelsWithRequirements
  channelsWithRequirements := s.channelsWithGuarantees ++ s.channelsWithRequirements
  Assumptions env := IsBool (e.eval env) ∧ s.Assumptions env ∧
    Inactive (s.channelsWithGuarantees ++ s.channelsWithRequirements) env.data
  Spec env := e.eval env = 1 → s.Spec env
  ProverAssumptions env := e.eval env = 1 ∧ s.ProverAssumptions env
  ProverSpec := s.ProverSpec
  soundness := by
    rintro env ⟨hb, ha, hz⟩ hc hg
    rw [gatedOps_flat] at hc hg ⊢
    rw [FlatOperation.requirements_iff_forall_mem, interactions_gate, List.forall_mem_map]
    rcases hb with h | h
    · refine ⟨by simp [h], ?_⟩
      intro i hi
      simp only [gateInteraction, AbstractInteraction.Requirements, eval_mul, h, zero_mul]
      exact hz _ (law.2.2 (List.mem_map_of_mem hi)) _ _
    · obtain ⟨spec, req⟩ := s.soundness env ha ((constraints_gate_one e _ h).mp hc)
        ((guarantees_gate_one e _ h).mp hg)
      rw [FlatOperation.requirements_iff_forall_mem] at req
      exact ⟨fun _ => spec, fun i hi => by
        simp only [gateInteraction, AbstractInteraction.Requirements, eval_mul, h, one_mul]
        exact req i hi⟩
  completeness := by
    intro env hw
    rw [gatedOps_flat, ← ProverEnvironment.usesLocalWitnessesFlat_iff_extends,
      ProverEnvironment.UsesLocalWitnessesFlat, witnesses_gate] at hw
    obtain ⟨hc, hp⟩ := s.completeness env
      ((ProverEnvironment.usesLocalWitnessesFlat_iff_extends n).mp hw)
    refine ⟨?_, hp⟩
    rintro ⟨he, ha⟩
    rw [gatedOps_flat, constraints_gate_one e _ he, guarantees_gate_one e _ he]
    exact hc ha

lemma gated_lawful (s : Subcircuit F n) (law : s.ChannelsLawful) :
    (gated e s law).ChannelsLawful := by
  have sub : FlatOperation.channels (gatedOps e s).toFlat ⊆
      s.channelsWithGuarantees ++ s.channelsWithRequirements := by
    rw [gatedOps_flat, FlatOperation.channels, interactions_gate, List.map_map]
    exact law.2.2
  simp only [Subcircuit.ChannelsLawful, gated, FlatOperation.inChannelsOrGuarantees_iff_forall_mem,
    FlatOperation.inChannelsOrRequirements_iff_forall_mem]
  exact ⟨fun _ _ hi => Or.inl (sub (List.mem_map_of_mem hi)),
    fun _ _ _ hi => Or.inl (sub (List.mem_map_of_mem hi)),
    fun _ hi => List.mem_append_left _ (sub hi)⟩

variable {I O : TypeMap} [ProvableType I] [ProvableType O] (c : GeneralFormalCircuit F I O)

def main (input : Var I F) : Circuit F (Var field F) := fun offset =>
  let flag : Expression F := .var ⟨offset + c.localLength input⟩
  let child := gated flag (c.toSubcircuit offset input) c.toSubcircuit_channelsLawful
  (flag, [.assert (flag.mul (flag - .const 1)), .subcircuit child,
    .witness 1 (.ir [] (.lit #v[.const 1]))])

@[instance_reducible] def elaborated : ElaboratedCircuit F I field (main c) where
  localLength input := c.localLength input + 1
  channelsWithGuarantees := c.channels
  channelsLawful := by
    intro input offset
    simp only [main, Circuit.operations, Operations.ChannelsLawful, Operations.SubcircuitChannelsLawful,
      Operations.forAllNoOffset, Operations.InChannelsOrGuarantees,
      Operations.subcircuitChannelsWithGuarantees]
    exact ⟨by simp [gated, GeneralFormalCircuit.channels, GeneralFormalCircuit.toSubcircuit,
      GeneralFormalCircuit.WithHint.toSubcircuit, GeneralFormalCircuit.toWithHint],
      by simp, by simp [Operations.subcircuits, gated_lawful]⟩

def circuit : GeneralFormalCircuit F I field where
  name := c.name
  main := main c
  elaborated := elaborated c
  channelsWithRequirements := c.channels
  requirementsChannelsLawful := by
    intro input offset
    simp [main, Operations.RequirementsChannelsLawful, Operations.subcircuitChannelsWithRequirements,
      Operations.shallowChannels, Operations.InChannelsOrRequirements,
      Operations.forAllNoOffset, Circuit.operations, gated, GeneralFormalCircuit.channels,
      GeneralFormalCircuit.toSubcircuit, GeneralFormalCircuit.WithHint.toSubcircuit,
      GeneralFormalCircuit.toWithHint]
  computableWitnesses := by
    intro offset input env env'
    simp only [main, Circuit.operations, Circuit.localLength, Circuit.output, Operations.forAll,
      Operations.localLength, ProverEnvironment.OnlyAccessedBelow]
    refine ⟨⟨trivial, fun h => ?_, fun _ _ => ?_, trivial⟩, fun _ h => ?_⟩
    · simp only [Subcircuit.ComputableWitnesses, gated, gatedOps_flat, witnesses_gate]
      rw [CircuitType.eval_var_prover_to_verifier, CircuitType.eval_var_prover_to_verifier] at h
      exact c.toSubcircuit_computableWitnesses rfl (fun _ => h)
    · simp [Witgen.WitgenIROver.eval, Witgen.VExprOver.eval, Witgen.FExprOver.eval, Witgen.evalSteps]
    · simp only [circuit_norm]
      exact h.1 _ (by change offset + c.localLength input < offset + (c.localLength input + 1); omega)
  Assumptions input data := c.Assumptions input data ∧ Inactive c.channels data
  Spec input flag data := IsBool flag ∧ (flag = 1 → ∃ output, c.Spec input output data)
  ProverAssumptions := c.ProverAssumptions
  ProverSpec _ flag _ := flag = 1
  soundness := by
    circuit_proof_start [main, gated, elaborated]
    have hb : IsBool (env.get (i₀ + c.localLength input_var)) := by
      have h := h_holds.1
      simp only [mul_eq_zero, sub_eq_zero] at h
      exact h
    exact ⟨⟨hb, fun h => ⟨_, h_holds.2 ⟨hb, h_assumptions⟩ h⟩⟩, Or.inr ⟨hb, h_assumptions⟩⟩
  completeness := by
    circuit_proof_start [main, gated, elaborated]
    simp [h_env.2, h_assumptions]

end Clean.Air.Flat.Enabled
