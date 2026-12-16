module

public import Clean.Air.Enabled.Component

@[expose] public section

namespace Clean.Air.Flat.Enabled
variable {F : Type} [FiniteField F] {p : CapacityProfile}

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
  !dynamic c || (selector c).eval (env row) == 1

def strip (c : Component F) (row : Array F) := if dynamic c then row.pop else row

def projectRows (c : Component F) (rows : List (Array F)) :=
  (rows.filter (active c)).map (strip c)

variable {c : Component F} {row : Array F}

lemma eval_strip (hw : row.size = (c.enable p).width)
    (data : ProverData F) {d : ProverData F}
    {e : Expression F} (he : e.WithinWidth c.width) :
    e.eval (.fromArray row d) = e.eval (.fromArray (strip c row) data) := by
  induction e with
  | const => rfl
  | var v =>
    change v.index < c.width at he
    by_cases hd : dynamic c
    · simp [width_enable, hd] at hw
      have h : v.index < row.pop.size := by simp [hw, he]
      have h' : v.index < row.size := by omega
      simp [strip, hd, Expression.eval, Array.getElem?_eq_getElem h,
        Array.getElem?_eq_getElem h']
    · simp [strip, hd, Expression.eval]
  | add a b ha hb | mul a b ha hb =>
    simp only [Expression.WithinWidth] at he
    simp only [Expression.eval, ha he.1, hb he.2]

lemma rowConstraints_iff (hs : Supported c) (hw : row.size = (c.enable p).width)
    (data : ProverData F) {d : ProverData F} :
    ((c.enable p).operations.ConstraintsHold (.fromArray row d)) ↔
      (dynamic c → IsBool ((selector c).eval (env row))) ∧
      (active c row → c.operations.ConstraintsHold (.fromArray (strip c row) data)) := by
  rw [Component.constraintsHold_iff (component := c)]
  simp only [Operations.ConstraintsHold, constraints_enable, lookups_enable, List.isEmpty_iff.mp hs.1,
    List.not_mem_nil, false_implies, implies_true, and_true]
  have congr : (∀ e ∈ c.rowOperations.constraints, e.eval (.fromArray row d) = 0) ↔
      (∀ e ∈ c.rowOperations.constraints, e.eval (.fromArray (strip c row) data) = 0) :=
    forall_congr' fun e => forall_congr' fun he => by rw [eval_strip (d := d) hw data (hs.2.1 e he)]
  rw [← congr]
  have flag : (selector c).eval (.fromArray row d) = (selector c).eval (env row) := rfl
  by_cases hd : dynamic c
  · simp only [flag, hd, ite_true, List.forall_mem_cons, List.forall_mem_map,
      eval_sub, Expression.eval, mul_eq_zero, sub_eq_zero,
      active, Bool.not_true, Bool.false_or, beq_iff_eq, IsBool, true_implies]
    grind
  · simp [active, hd]

def nonzero (i : Interaction F) : Bool := i.mult != 0

lemma rowInteractions_eq (hs : Supported c) (hw : row.size = (c.enable p).width)
    (data : ProverData F) {d : ProverData F}
    (hc : ((c.enable p).operations.ConstraintsHold (.fromArray row d))) :
    ((c.enable p).operations.interactionValues (.fromArray row d)).filter nonzero =
      if active c row then
        (c.operations.interactionValues (.fromArray (strip c row) data)).filter nonzero
      else [] := by
  rw [Component.interactionsValues_eq (component := c)]
  simp only [Operations.interactionValues, interactions_enable]
  have flag : (selector c).eval (.fromArray row d) = (selector c).eval (env row) := rfl
  have agree (i : AbstractInteraction F) (hi : i ∈ c.rowOperations.interactions) :
      i.eval (.fromArray row d) = i.eval (.fromArray (strip c row) data) := by
    obtain ⟨hm, hmsg⟩ := hs.2.2 i hi
    simp only [AbstractInteraction.eval, eval_strip (d := d) hw data hm]
    congr 1
    apply Array.ext (by simp)
    intro j hj _
    simp only [Vector.size_toArray] at hj
    simp only [Vector.getElem_toArray, Vector.getElem_map]
    exact eval_strip (d := d) hw data (hmsg _ (by simp [Vector.getElem_mem]))
  have eq := List.map_congr_left agree
  by_cases hd : dynamic c
  · rcases (rowConstraints_iff hs hw data |>.mp hc).1 hd with h | h
    · simp [gateInteraction, flag, hd, active, h, List.filter_eq_nil_iff,
        nonzero, AbstractInteraction.eval, eval_mul]
    · simp only [hd, ite_true, List.map_map, active, h,
        beq_self_eq_true, Bool.or_true, ← eq]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [gateInteraction, AbstractInteraction.eval, eval_mul, flag, h]
  · simp [hd, active, eq]

lemma projectRows_fixed (hd : ¬ dynamic c) (rows : List (Array F)) :
    projectRows c rows = rows := by
  have ha : active c = fun _ => true := by funext r; simp [active, hd]
  have hs : strip c = id := by funext r; simp [strip, hd]
  simp [projectRows, ha, hs]

lemma fixed_dynamic (hd : dynamic c) (rows : List (Array F)) : c.FixedRowsMatch rows := by
  cases hg : c.generation with
  | preallocated => simp [dynamic, hg] at hd
  | demand mode => cases hp : mode.padding <;> simp_all [dynamic, Component.FixedRowsMatch]

/-- A padded table projects to the source by deleting disabled rows anywhere in the table. -/
def Related (p : CapacityProfile) (a b : Table F) : Prop :=
  b.component = a.component.enable p ∧ a.table = projectRows a.component b.table ∧
  ∀ r ∈ b.table, dynamic a.component → IsBool ((selector a.component).eval (env r))

variable {a b : Table F}

lemma Related.constraints_iff (h : Related p a b) (hs : Supported a.component) :
    b.Constraints ↔ a.Constraints := by
  have hw := b.uniform_width
  rw [h.1] at hw
  rw [Table.Constraints, Table.Constraints, h.1, h.2.1]
  simp only [projectRows, List.forall_mem_map, List.mem_filter, and_imp, Table.environment]
  exact forall_congr' fun row => forall_congr' fun hr =>
    (rowConstraints_iff hs (hw row hr) a.data).trans (and_iff_right (h.2.2 row hr))

lemma Related.values_eq (h : Related p a b) (hs : Supported a.component) (hc : b.Constraints) :
    b.interactions.filter nonzero = a.interactions.filter nonzero := by
  have hw := b.uniform_width
  unfold Table.Constraints Table.environment at hc
  rw [h.1] at hw hc
  rw [Table.interactions, Table.interactions, h.1, h.2.1]
  simp only [Table.environment, projectRows, List.flatMap_map, List.filter_flatMap]
  generalize b.table = rows at hw hc ⊢
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.forall_mem_cons] at hw hc
    rw [List.flatMap_cons, rowInteractions_eq hs hw.1 a.data hc.1, ih hw.2 hc.2]
    cases h : active a.component row <;> simp [h]

lemma project_table (h : b.component = c.enable p) (hs : Supported c) (hc : b.Constraints) :
    ∃ a : Table F, a.component = c ∧ Related p a b := by
  have hw := b.uniform_width
  have hf := b.fixed_rows_match
  unfold Table.Constraints at hc
  rw [h] at hw hf hc
  refine ⟨Table.ofRows c (projectRows c b.table) ?_ ?_ ?_, rfl, h, rfl, ?_⟩
  · simp only [projectRows, List.forall_mem_map, List.mem_filter, and_imp]
    intro row hr _
    by_cases hd : dynamic c <;> simp [strip, hd, hw row hr, width_enable]
  · rw [projectRows, List.length_map]
    exact (List.length_filter_le _ _).trans b.length_le
  · by_cases hd : dynamic c
    · exact fixed_dynamic hd _
    · rw [projectRows_fixed hd]
      exact ((fixed_enable _ _ _).mp hf).2
  · exact fun row hr => ((rowConstraints_iff hs (hw row hr) b.data).mp (hc row hr)).1

def dummy (c : Component F) : Array F := (Array.replicate c.width 0).push 0

/-- Pad to a public capacity. A too-small capacity never truncates the source witness. -/
def padRows (p : CapacityProfile) (c : Component F) (rows : List (Array F)) :=
  if dynamic c then
    rows.map (·.push 1) ++ List.replicate (height p c - rows.length) (dummy c)
  else rows

lemma selector_push {x : F} (h : row.size = c.width) :
    (selector c).eval (env (row.push x)) = x := by
  simp [selector, env, Expression.eval, ← h]

lemma pad_boolean (p : CapacityProfile) (t : Table F) :
    ∀ row ∈ padRows p t.component t.table, dynamic t.component →
      IsBool ((selector t.component).eval (env row)) := by
  intro row hr hd
  change dynamic t.component = true at hd
  simp only [padRows, dummy, hd, ite_true, List.mem_append, List.mem_map, List.mem_replicate] at hr
  rcases hr with ⟨r, hr, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inr (selector_push (t.uniform_width r hr))
  · exact Or.inl (selector_push (c := t.component) (by simp))

lemma project_pad (p : CapacityProfile) (t : Table F) :
    projectRows t.component (padRows p t.component t.table) = t.table := by
  by_cases hd : dynamic t.component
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
  · simp [projectRows_fixed hd, padRows, hd]

lemma pad_table (bound : a.table.length ≤ height p a.component) :
    ∃ b : Table F, Related p a b := by
  by_cases hd : dynamic a.component
  · have len : (padRows p a.component a.table).length = height p a.component := by
      simp only [padRows, hd, ite_true, List.length_append, List.length_map, List.length_replicate]
      omega
    refine ⟨Table.ofRows (a.component.enable p) (padRows p a.component a.table) ?_ ?_ ?_, rfl,
      (project_pad p a).symm, pad_boolean p a⟩
    · simp [padRows, dummy, hd, width_enable, List.mem_replicate, or_imp]
      grind [Table.uniform_width, Array.size_push, Array.size_replicate]
    · rw [len]
      cases hg : a.component.generation with
      | preallocated => simp [dynamic, hg] at hd
      | demand mode =>
        cases hp : mode.padding <;> simp only [height, hg, hp] <;> exact Capacity.fits _ |>.le
    · exact (fixed_enable _ _ _).mpr ⟨len, fixed_dynamic hd _⟩
  · exact ⟨a, by simp [Component.enable, hd], (projectRows_fixed hd _).symm, by simp [hd]⟩

end Clean.Air.Flat.Enabled
