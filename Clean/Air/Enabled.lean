module

public import Clean.Air.FlatEnsemble
public import Clean.Circuit.ExpressionPolynomial

@[expose] public section

/-!
# Optional enabled rows for flat AIRs

A demand row gets one extra witness cell. A zero disables every constraint and every channel
interaction, including auxiliary lookups. A one recovers the original row. Preallocated tables
retain their fixed cells and their original constraints. There are no adjacent-row constraints,
so deleting inactive rows works even when they are interleaved with real rows.
-/

namespace Clean.Air.Flat

/-- Public capacities of demand tables, indexed by component name. -/
structure Capacity where
  height : ℕ
  power : ∃ k : ℕ, height = 2 ^ k
  fits : height < UInt64.size

abbrev CapacityProfile := String → Capacity

/-- A protocol chooses its padding policy in Lean, before extraction. -/
inductive Padding where
  | circuit
  | enabled (profile : CapacityProfile)

namespace Enabled
variable {F : Type} [FiniteField F]

def demand (c : Component F) : Bool :=
  match c.generation with
  | .demand _ => true
  | .preallocated _ => false

def height (profile : CapacityProfile) (c : Component F) : ℕ :=
  match c.generation with
  | .demand _ => (profile c.circuit.name).height
  | .preallocated mode => mode.height.toNat

def width (c : Component F) := if demand c then c.width + 1 else c.width

def selector (c : Component F) : Expression F := .var ⟨c.width⟩

def constraints (c : Component F) : List (Expression F) :=
  if demand c then
    let e := selector c
    e.mul (e - .const 1) :: c.rowOperations.constraints.map (e.mul ·)
  else c.rowOperations.constraints

def interactions (c : Component F) : List (AbstractInteraction F) :=
  if demand c then
    c.rowOperations.interactions.map fun i => { i with mult := (selector c).mul i.mult }
  else c.rowOperations.interactions

/-- Gating changes multiplicities but preserves the public channel inventory per row. -/
lemma interaction_count (c : Component F) (name : String) :
    (interactions c).countP (·.channel.name == name) =
      c.operations.interactions.countP (·.channel.name == name) := by
  rw [Component.interactions_eq]
  unfold interactions
  split
  · rw [List.countP_map]
    rfl
  · rfl

/-- The same restrictions as for extraction. In particular the fresh column must not alias
a variable in the original AIR. -/
def Supported (c : Component F) : Prop :=
  c.rowOperations.lookups.isEmpty ∧
  (∀ e ∈ c.rowOperations.constraints, e.WithinWidth c.width) ∧
  (∀ i ∈ c.rowOperations.interactions, i.mult.WithinWidth c.width ∧
    ∀ e ∈ i.msg.toList, e.WithinWidth c.width)

instance (c : Component F) : Decidable (Supported c) := by
  unfold Supported
  infer_instance

def env (row : Array F) := Environment.fromArray row (.empty F)

def active (c : Component F) (row : Array F) : Bool :=
  !demand c || (selector c).eval (env row) == 1

def strip (c : Component F) (row : Array F) := if demand c then row.pop else row

def projectRows (c : Component F) (rows : List (Array F)) :=
  (rows.filter (active c)).map (strip c)

def rowConstraints (c : Component F) (row : Array F) : Prop :=
  ∀ e ∈ constraints c, e.eval (env row) = 0

def rowInteractions (c : Component F) (row : Array F) :=
  (interactions c).map (AbstractInteraction.eval (env row))

variable {c : Component F} {row : Array F}

lemma eval_strip (hw : row.size = width c) (data : ProverData F)
    {e : Expression F} (he : e.WithinWidth c.width) :
    e.eval (env row) = e.eval (.fromArray (strip c row) data) := by
  induction e with
  | const => rfl
  | var v =>
    change v.index < c.width at he
    by_cases hd : demand c
    · simp [width, hd] at hw
      have h : v.index < row.pop.size := by simp [hw, he]
      have h' : v.index < row.size := by omega
      simp [strip, hd, Expression.eval, env, Array.getElem?_eq_getElem h,
        Array.getElem?_eq_getElem h']
    · simp [strip, hd, Expression.eval, env]
  | add a b ha hb | mul a b ha hb =>
    simp only [Expression.WithinWidth] at he
    simp only [Expression.eval, ha he.1, hb he.2]

lemma rowConstraints_iff (hs : Supported c) (hw : row.size = width c) (data : ProverData F) :
    rowConstraints c row ↔
      (demand c → IsBool ((selector c).eval (env row))) ∧
      (active c row → c.operations.ConstraintsHold (.fromArray (strip c row) data)) := by
  rw [Component.constraintsHold_iff]
  simp only [Operations.ConstraintsHold, List.isEmpty_iff.mp hs.1, List.not_mem_nil, false_implies,
    implies_true, and_true]
  have congr : (∀ e ∈ c.rowOperations.constraints, e.eval (env row) = 0) ↔
      (∀ e ∈ c.rowOperations.constraints, e.eval (.fromArray (strip c row) data) = 0) :=
    forall_congr' fun e => forall_congr' fun he => by rw [eval_strip hw data (hs.2.1 e he)]
  rw [← congr]
  by_cases hd : demand c
  · simp only [rowConstraints, constraints, hd, ite_true, List.forall_mem_cons, List.forall_mem_map,
      eval_sub, Expression.eval, mul_eq_zero, sub_eq_zero,
      active, Bool.not_true, Bool.false_or, beq_iff_eq, IsBool, true_implies]
    grind
  · simp [rowConstraints, constraints, active, hd]

def nonzero (i : Interaction F) : Bool := i.mult != 0

lemma rowInteractions_eq (hs : Supported c) (hw : row.size = width c) (data : ProverData F)
    (hc : rowConstraints c row) :
    (rowInteractions c row).filter nonzero =
      if active c row then
        (c.operations.interactionValues (.fromArray (strip c row) data)).filter nonzero
      else [] := by
  rw [Component.interactionsValues_eq]
  have agree (i : AbstractInteraction F) (hi : i ∈ c.rowOperations.interactions) :
      i.eval (env row) = i.eval (.fromArray (strip c row) data) := by
    obtain ⟨hm, hmsg⟩ := hs.2.2 i hi
    simp only [AbstractInteraction.eval, eval_strip hw data hm]
    congr 1
    apply Array.ext (by simp)
    intro j hj _
    simp only [Vector.size_toArray] at hj
    simp only [Vector.getElem_toArray, Vector.getElem_map]
    exact eval_strip hw data (hmsg _ (by simp [Vector.getElem_mem]))
  have eq := List.map_congr_left agree
  by_cases hd : demand c
  · rcases (rowConstraints_iff hs hw data |>.mp hc).1 hd with h | h
    · simp [rowInteractions, interactions, hd, active, h, List.filter_eq_nil_iff,
        nonzero, AbstractInteraction.eval, eval_mul]
    · simp only [rowInteractions, interactions, hd, ite_true, List.map_map, active, h,
        beq_self_eq_true, Bool.or_true, Operations.interactionValues, ← eq]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [AbstractInteraction.eval, eval_mul, h]
  · simp [rowInteractions, interactions, hd, active, Operations.interactionValues, eq]

/-- A physical table. The fixed-row condition is vacuous for demand tables. -/
structure Trace (F : Type) [FiniteField F] where
  component : Component F
  rows : List (Array F)
  uniform : ∀ row ∈ rows, row.size = width component
  length_le : rows.length ≤ UInt64.size
  fixed : component.FixedRowsMatch rows

lemma projectRows_preallocated (hd : ¬ demand c) (rows : List (Array F)) :
    projectRows c rows = rows := by
  have ha : active c = fun _ => true := by funext r; simp [active, hd]
  have hs : strip c = id := by funext r; simp [strip, hd]
  simp [projectRows, ha, hs]

namespace Trace

def project (t : Trace F) : Table F where
  component := t.component
  table := projectRows t.component t.rows
  data := {
    tables _ n := ((projectRows t.component t.rows).map (rowPrefix n)).toArray
    publicInput := #[] }
  uniform_width := by
    simp only [projectRows, List.forall_mem_map, List.mem_filter, and_imp]
    intro row hr _
    by_cases h : demand t.component <;> simp [strip, h, t.uniform row hr, width]
  length_le := by
    rw [projectRows, List.length_map]
    exact (List.length_filter_le _ _).trans t.length_le
  fixed_rows_match := by
    by_cases hd : demand t.component
    · cases hg : t.component.generation <;> simp_all [Component.FixedRowsMatch, demand]
    · rw [projectRows_preallocated hd]
      exact t.fixed
  data_consistent := rfl

def Constraints (t : Trace F) := ∀ row ∈ t.rows, rowConstraints t.component row

def values (t : Trace F) := t.rows.flatMap (rowInteractions t.component)

def Boolean (t : Trace F) :=
  ∀ row ∈ t.rows, demand t.component → IsBool ((selector t.component).eval (env row))

lemma constraints_iff (t : Trace F) (hs : Supported t.component) (data : ProverData F) :
    t.Constraints ↔ t.Boolean ∧
      ∀ row ∈ t.project.table, t.component.operations.ConstraintsHold (.fromArray row data) := by
  simp only [Constraints, Boolean, project, projectRows, List.forall_mem_map, List.mem_filter,
    and_imp, ← forall_and]
  exact forall_congr' fun row => forall_congr' fun hr => rowConstraints_iff hs (t.uniform row hr) data

lemma values_eq (t : Trace F) (hs : Supported t.component) (hc : t.Constraints)
    (data : ProverData F) :
    t.values.filter nonzero =
      (t.project.table.flatMap fun row =>
        t.component.operations.interactionValues (.fromArray row data)).filter nonzero := by
  simp only [values, project, projectRows, List.flatMap_map, List.filter_flatMap]
  generalize he : t.rows = rows
  have hw := t.uniform
  unfold Constraints at hc
  rw [he] at hw hc
  clear he
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.forall_mem_cons] at hw hc
    rw [List.flatMap_cons, rowInteractions_eq hs hw.1 data hc.1, ih hc.2 hw.2]
    cases h : active t.component row <;> simp [h]

def dummy (c : Component F) : Array F := (Array.replicate c.width 0).push 0

/-- Pad to a public capacity. A too-small capacity never truncates the source witness. -/
def padRows (p : CapacityProfile) (c : Component F) (rows : List (Array F)) :=
  if demand c then
    rows.map (·.push 1) ++ List.replicate (height p c - rows.length) (dummy c)
  else rows

def pad (p : CapacityProfile) (t : Table F) : Trace F where
  component := t.component
  rows := padRows p t.component t.table
  uniform := by
    by_cases hd : demand t.component
    · simp [padRows, dummy, hd, width, List.mem_replicate, or_imp]
      grind [Table.uniform_width, Array.size_push, Array.size_replicate]
    · simp only [padRows, hd, width]
      exact t.uniform_width
  length_le := by
    have h := t.length_le
    cases hg : t.component.generation with
    | preallocated => simp [padRows, demand, hg, h]
    | demand =>
      have := (p t.component.circuit.name).fits
      simp only [padRows, demand, height, hg, ite_true, List.length_append, List.length_map,
        List.length_replicate]
      omega
  fixed := by
    have h := t.fixed_rows_match
    cases hg : t.component.generation <;>
      simp_all [Component.FixedRowsMatch, padRows, demand]

lemma selector_push {x : F} (h : row.size = c.width) :
    (selector c).eval (env (row.push x)) = x := by
  simp [selector, env, Expression.eval, ← h]

lemma pad_boolean (p : CapacityProfile) (t : Table F) : (pad p t).Boolean := by
  intro row hr hd
  change demand t.component = true at hd
  simp only [pad, padRows, dummy, hd, ite_true, List.mem_append, List.mem_map, List.mem_replicate] at hr
  rcases hr with ⟨r, hr, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inr (selector_push (t.uniform_width r hr))
  · exact Or.inl (selector_push (c := t.component) (by simp))

lemma project_pad (p : CapacityProfile) (t : Table F) :
    (pad p t).project.table = t.table := by
  change projectRows t.component (padRows p t.component t.table) = _
  by_cases hd : demand t.component
  · have real : (t.table.map (·.push 1)).filter (active t.component) = t.table.map (·.push 1) := by
      apply List.filter_eq_self.mpr
      simp only [List.forall_mem_map]
      intro row hr
      simp [active, selector_push (t.uniform_width row hr)]
    have inactive : active t.component (dummy t.component) = false := by
      have hw : (Array.replicate t.component.width (0 : F)).size = t.component.width := by simp
      simp [active, hd, dummy, selector_push hw]
    simp [projectRows, padRows, hd, List.filter_append, real, inactive,
      Function.comp_def, strip]
  · simp [projectRows_preallocated hd, padRows, hd]

end Trace

end Enabled

variable {F : Type} [FiniteField F]

/-- Either complete a padding input with the usual witness code, or fill to a fixed height
with a complete, interaction-free row. -/
inductive PaddingProgram (F : Type) where
  | input (cells : Array F)
  | fixed (height : ℕ) (row : Array F)

/-- The row AIR and witness code after choosing the layout in Clean. -/
structure RowLayout (F : Type) where
  width : ℕ
  /-- Witness operations appended after the circuit completes a real row. -/
  extraWitnesses : List (FlatOperation F)
  constraints : List (Expression F)
  interactions : List (AbstractInteraction F)

def Padding.layout (policy : Padding) (c : Component F) : RowLayout F :=
  let ops := c.rowOperations
  match policy with
  | .circuit => ⟨c.width, [], ops.constraints, ops.interactions⟩
  | .enabled _ =>
    let one : FlatOperation F := .witness 1 (.ir [] (.lit #v[.const 1]))
    let extra := if Enabled.demand c then [one] else []
    ⟨Enabled.width c, extra, Enabled.constraints c, Enabled.interactions c⟩

def Padding.program (policy : Padding) (c : Component F) (input : c.Input F) :
    PaddingProgram F :=
  match policy with
  | .circuit => .input (toElements input).toArray
  | .enabled p => .fixed (Enabled.height p c) (Enabled.Trace.dummy c)

end Clean.Air.Flat
