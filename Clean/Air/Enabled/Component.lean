module

public import Clean.Air.Enabled.Circuit
public import Clean.Air.FlatEnsemble
public import Clean.Circuit.ExpressionPolynomial

@[expose] public section

/-!
# Optional enabled rows for flat AIRs

`Ensemble.enable` transforms dynamically sized demand components into ordinary components with
a selector and a fixed public capacity. Fixed-height components and the verifier are unchanged.
-/

namespace Clean.Air.Flat
variable {F : Type} [FiniteField F] {PublicIO : TypeMap} [ProvableType PublicIO]

/-- Public capacities of dynamic demand tables, indexed by component name. -/
abbrev CapacityProfile := String → Capacity

namespace Enabled

def dynamic (c : Component F) : Bool :=
  match c.generation with
  | .demand mode => match mode.padding with
    | .input _ => true
    | .fixed _ => false
  | .preallocated _ => false

def height (profile : CapacityProfile) (c : Component F) : ℕ :=
  match c.generation with
  | .demand mode => match mode.padding with
    | .input _ => (profile c.circuit.name).height
    | .fixed cap => cap.height
  | .preallocated mode => mode.height.toNat

def heights (ens : Ensemble F PublicIO) (p : CapacityProfile) := ens.tables.map (height p)

def selector (c : Component F) : Expression F := .var ⟨c.width⟩

end Enabled

open Enabled

def Component.enable (c : Component F) (p : CapacityProfile) : Component F :=
  if dynamic c then
    { circuit := Enabled.circuit c.circuit
      generation := match c.generation with
        | .demand mode => .demand { mode with padding := .fixed (p c.circuit.name) }
        | g => g
      Assumptions := (Enabled.circuit c.circuit).Assumptions
      circuit_assumptions_of_assumptions := fun _ _ _ _ _ h => h }
  else c

@[simp] lemma Component.enable_name (c : Component F) (p : CapacityProfile) :
    (c.enable p).circuit.name = c.circuit.name := by
  by_cases h : dynamic c
  · rw [enable, ite_eq_left h]; rfl
  · rw [enable, ite_eq_right h]

lemma Component.enable_channels (c : Component F) (p : CapacityProfile) :
    (c.enable p).circuit.channels ⊆ c.circuit.channels := by
  by_cases h : dynamic c
  · rw [enable, ite_eq_left h]
    change c.circuit.channels ++ c.circuit.channels ⊆ c.circuit.channels
    exact List.append_subset.mpr ⟨List.Subset.refl _, List.Subset.refl _⟩
  · rw [enable, ite_eq_right h]

/-- Fix the public shape of the ensemble before generation and extraction. -/
def Ensemble.enable (ens : Ensemble F PublicIO) (p : CapacityProfile) : Ensemble F PublicIO :=
  { ens with
    tables := ens.tables.map (·.enable p)
    unique_names := by simp [Function.comp_def, ens.unique_names]
    tables_channels := by
      rw [List.forall_mem_map]
      exact fun c hc => List.Subset.trans (c.enable_channels p) (ens.tables_channels c hc) }

namespace Enabled
variable (c : Component F) (p : CapacityProfile)

lemma width_enable :
    (c.enable p).width = if dynamic c then c.width + 1 else c.width := by
  unfold Component.enable
  split
  · change size c.Input + (c.circuit.localLength c.rowInputVar + 1) =
      size c.Input + c.circuit.localLength c.rowInputVar + 1
    rw [Nat.add_assoc]
  · rfl

lemma constraints_enable :
    (c.enable p).operations.constraints = if dynamic c then
      (selector c).mul (selector c - .const 1) ::
        c.rowOperations.constraints.map ((selector c).mul ·)
      else c.rowOperations.constraints := by
  rw [Component.constraints_eq]
  unfold Component.enable
  split
  · simp only [Component.rowOperations, circuit, main, Circuit.operations, Operations.constraints,
      gated, gatedOps_flat, constraints_gate, GeneralFormalCircuit.toSubcircuit,
      GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit,
      Operations.toNested_toFlat, Operations.constraints_toFlat, List.append_nil]
    rfl
  · rfl

lemma interactions_enable :
    (c.enable p).operations.interactions = if dynamic c then
      c.rowOperations.interactions.map (gateInteraction (selector c))
      else c.rowOperations.interactions := by
  rw [Component.interactions_eq]
  unfold Component.enable
  split
  · simp only [Component.rowOperations, circuit, main, Circuit.operations, Operations.interactions,
      gated, gatedOps_flat, interactions_gate, GeneralFormalCircuit.toSubcircuit,
      GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit,
      Operations.toNested_toFlat, Operations.interactions_toFlat, List.append_nil]
    rfl
  · rfl

lemma lookups_enable : (c.enable p).operations.lookups = c.rowOperations.lookups := by
  rw [Component.lookups_eq]
  unfold Component.enable
  split
  · simp only [Component.rowOperations, circuit, main, Circuit.operations, Operations.lookups,
      gated, gatedOps_flat, lookups_gate, GeneralFormalCircuit.toSubcircuit,
      GeneralFormalCircuit.toWithHint, GeneralFormalCircuit.WithHint.toSubcircuit,
      Operations.toNested_toFlat, Operations.lookups_toFlat, List.append_nil]
  · rfl

lemma fixed_enable (rows : List (Array F)) :
    (c.enable p).FixedRowsMatch rows ↔ rows.length = height p c ∧ c.FixedRowsMatch rows := by
  by_cases hd : dynamic c
  · rw [Component.enable, ite_eq_left hd]
    cases hg : c.generation with
    | preallocated => simp [dynamic, hg] at hd
    | demand mode =>
      cases hp : mode.padding <;>
        simp_all [Component.FixedRowsMatch, dynamic, height]
  · rw [Component.enable, ite_eq_right hd]
    cases hg : c.generation with
    | preallocated => simp [Component.FixedRowsMatch, height, hg]
    | demand mode =>
      cases hp : mode.padding <;>
        simp_all [Component.FixedRowsMatch, dynamic, height]

lemma interaction_count (name : String) :
    (c.enable p).operations.interactions.countP (·.channel.name == name) =
      c.operations.interactions.countP (·.channel.name == name) := by
  rw [interactions_enable, Component.interactions_eq]
  split
  · rw [List.countP_map]
    rfl
  · rfl

end Enabled
end Clean.Air.Flat
