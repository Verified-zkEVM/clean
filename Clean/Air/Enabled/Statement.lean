module

public import Clean.Air.Enabled

@[expose] public section

/-!
# Soundness and completeness of enabled AIRs

Projection rebuilds the prover data from the active rows. The verifier checks the
interaction budget on the full physical heights. The source statement uses the projected
heights, which may be zero even when every physical table is present.
-/

namespace Clean.Air.Flat.Enabled
variable {F : Type} [FiniteField F] {PublicIO : TypeMap} [ProvableType PublicIO]
variable {ens : Ensemble F PublicIO}

structure Witness (ens : Ensemble F PublicIO) where
  traces : List (Trace F)
  same : traces.map (·.component) = ens.tables
  publicInput : PublicIO F

namespace Witness

lemma unique (w : Witness ens) :
    ((w.traces.map Trace.project).map fun t => t.component.circuit.name).Nodup := by
  have h := ens.unique_names
  rw [← w.same] at h
  simp only [List.map_map, Function.comp_def] at h ⊢
  exact h

def project (w : Witness ens) : EnsembleWitness ens where
  publicInput := w.publicInput
  tables := withDerivedData (w.traces.map Trace.project) w.unique (toElements w.publicInput).toArray
  same_length := by simp [← w.same, withDerivedData]
  same_circuits := by
    intro i hi
    have h := List.getElem_of_eq w.same.symm hi
    simp [withDerivedData, h, Trace.project]
  same_data := withDerivedData_data _ _ _

def Constraints (w : Witness ens) := ∀ t ∈ w.traces, t.Constraints

def interactions (w : Witness ens) :=
  ens.verifierOperations.interactionValues (Environment.fromArray (toElements w.publicInput).toArray
    (.empty F)) ++ w.traces.flatMap Trace.values

def Balanced (w : Witness ens) (b : Balance F) : Prop :=
  ∀ ch ∈ ens.channels, b.Balanced (w.interactions.filter (·.channel.name == ch.name))

lemma supported (w : Witness ens) (hs : ∀ c ∈ ens.tables, Supported c)
    (t : Trace F) (ht : t ∈ w.traces) : Supported t.component :=
  hs t.component (w.same ▸ List.mem_map_of_mem ht)

lemma project_map (w : Witness ens) {α : Type} (f : Component F → List (Array F) → ProverData F → α) :
    w.project.tables.map (fun t => f t.component t.table t.data) =
      w.traces.map (fun t => f t.component t.project.table w.project.data) := by
  calc
    _ = w.project.tables.map (fun t => f t.component t.table w.project.data) :=
      List.map_congr_left fun t ht => by rw [w.project.same_data t ht]; rfl
    _ = _ := by
      conv => lhs; arg 2; unfold project
      simp only [withDerivedData, List.map_attach_eq_pmap, List.map_pmap, List.pmap_eq_map,
        List.map_map, Function.comp_def]
      rfl

lemma constraints_iff (w : Witness ens) (hs : ∀ c ∈ ens.tables, Supported c) :
    w.Constraints ↔ (∀ t ∈ w.traces, t.Boolean) ∧ w.project.Constraints := by
  have eq := w.project_map fun c rows data =>
    ∀ row ∈ rows, c.operations.ConstraintsHold (.fromArray row data)
  change w.project.tables.map Table.Constraints = _ at eq
  have hw : w.project.Constraints ↔ ∀ p ∈ w.project.tables.map Table.Constraints, p := by
    simp only [EnsembleWitness.Constraints, List.forall_mem_map]
  rw [hw, eq]
  simp only [Constraints, List.forall_mem_map, ← forall_and]
  exact forall_congr' fun t => forall_congr' fun ht =>
    t.constraints_iff (w.supported hs t ht) _

lemma interactions_eq (w : Witness ens) (hs : ∀ c ∈ ens.tables, Supported c)
    (hc : w.Constraints) :
    w.interactions.filter nonzero = w.project.interactions.filter nonzero := by
  unfold interactions EnsembleWitness.interactions
  rw [List.filter_append, List.filter_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro i _
    have eq : Expression.eval (Environment.fromArray (toElements w.publicInput).toArray
        (.empty F)) = Expression.eval w.project.data.publicEnvironment := by
      funext e
      induction e <;> simp_all only [Expression.eval]
      rfl
    simp [AbstractInteraction.eval, eq]
  · have eq := w.project_map fun c rows data =>
      rows.flatMap fun row => c.operations.interactionValues (.fromArray row data)
    change w.project.tables.map Table.interactions = _ at eq
    simp only [List.flatMap_def, eq, List.filter_flatten, List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro t ht
    exact t.values_eq (w.supported hs t ht) (hc t ht) _

end Witness

/-- Two properties a balance check needs for padding. -/
class Compatible (b : Balance F) : Prop where
  filter : ∀ l, b.Balanced (l.filter nonzero) ↔ b.Balanced l
  smaller : ∀ {m n}, m ≤ n → b.fits n → b.fits m

lemma balanceOf_filter (is : List (Interaction F)) (msg : Array F) :
    balanceOf (is.filter nonzero) msg = balanceOf is msg := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i.mult = 0
    · cases hd : i.direction <;>
        simp [nonzero, h, balanceOf_cons, Interaction.signedMult, hd, ih]
    · simp [List.filter_cons, nonzero, h, balanceOf_cons, ih]

instance [ComputableRingChar F] : Compatible (Balance.logUp (F := F)) where
  filter l := by simp [Balance.logUp, LogUpBalanced, balanceOf_filter]
  smaller h hn := decide_eq_true (lt_of_le_of_lt h (of_decide_eq_true hn))

instance : Compatible (Balance.multiset (F := F)) where
  filter l := by
    have msgs (d : Channel.Direction) : activeMessages (l.filter nonzero) d = activeMessages l d := by
      unfold activeMessages
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro i _
      simp [nonzero]
    simp only [Balance.multiset, msgs, List.mem_filter, nonzero, bne_iff_ne, and_imp, IsBool]
    grind
  smaller _ _ := rfl

namespace Witness

lemma balanced_iff {b : Balance F} [Compatible b] (w : Witness ens)
    (hs : ∀ c ∈ ens.tables, Supported c) (hc : w.Constraints) :
    w.Balanced b ↔ w.project.Balanced b := by
  apply forall_congr'
  intro ch
  apply forall_congr'
  intro hch
  rw [EnsembleWitness.interactionsWith_eq_filter_name hch, ← Compatible.filter, List.filter_comm,
    w.interactions_eq hs hc, List.filter_comm, Compatible.filter]

def pad (p : CapacityProfile) (w : EnsembleWitness ens) : Witness ens where
  publicInput := w.publicInput
  traces := w.tables.map (Trace.pad p)
  same := by
    rw [List.map_map]
    exact w.tables_map_component

lemma pad_boolean (p : CapacityProfile) (w : EnsembleWitness ens) :
    ∀ t ∈ (pad p w).traces, t.Boolean := by
  simp only [pad, List.forall_mem_map]
  exact fun t _ => Trace.pad_boolean p t

lemma project_pad (p : CapacityProfile) (w : EnsembleWitness ens) :
    (pad p w).project = w := by
  have h : (pad p w).project.tables.map (fun t => (t.component, t.table)) =
      w.tables.map (fun t => (t.component, t.table)) := by
    rw [project, withDerivedData_map]
    simp only [pad, List.map_map, Function.comp_def, Trace.project_pad]
    rfl
  have hd : (pad p w).project.data = w.data := by
    unfold EnsembleWitness.data deriveProverData
    rw [deriveTables_congr h]
    rfl
  have ht : (pad p w).project.tables = w.tables := by
    apply List.ext_getElem (by simpa using congrArg List.length h)
    intro i hi hi'
    have pair := List.getElem_of_eq h (i := i) (by simp [hi])
    simp only [List.getElem_map, Prod.mk.injEq] at pair
    rw [Table.ext_iff]
    exact ⟨pair.1, pair.2, ((pad p w).project.same_data _ (List.getElem_mem hi)).trans
      (hd.trans (w.same_data _ (List.getElem_mem hi')).symm)⟩
  cases w
  exact EnsembleWitness.mk.injEq .. |>.mpr ⟨ht, rfl⟩

end Witness

def heights (ens : Ensemble F PublicIO) (p : CapacityProfile) := ens.tables.map (height p)

/-- The bounds include the preallocated heights, already exact in a source witness. -/
def Fits (ens : Ensemble F PublicIO) (p : CapacityProfile) (sizes : List ℕ) :=
  List.Forall₂ (· ≤ ·) sizes (heights ens p)

lemma fits_iff (p : CapacityProfile) (w : EnsembleWitness ens) :
    Fits ens p w.heights ↔ ∀ t ∈ w.tables, t.table.length ≤ height p t.component := by
  rw [Fits, heights, ← w.tables_map_component, EnsembleWitness.heights, List.map_map]
  induction w.tables with
  | nil => simp
  | cons t ts ih => simp [ih]

def Witness.Shape (w : Witness ens) (p : CapacityProfile) :=
  ∀ t ∈ w.traces, t.rows.length = height p t.component

lemma Witness.fits_project {p : CapacityProfile} {w : Witness ens} (h : w.Shape p) :
    Fits ens p w.project.heights := by
  rw [fits_iff]
  intro t ht
  simp only [project, withDerivedData, List.mem_map, List.mem_attach, true_and] at ht
  obtain ⟨⟨t, ht⟩, rfl⟩ := ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  change (projectRows r.component r.rows).length ≤ height p r.component
  rw [← h r hr, projectRows, List.length_map]
  exact List.length_filter_le _ _

lemma Witness.shape_pad {p : CapacityProfile} {w : EnsembleWitness ens}
    (h : Fits ens p w.heights) : (pad p w).Shape p := by
  simp only [Shape, pad, List.forall_mem_map]
  intro t ht
  have bound := (fits_iff p w).mp h t ht
  have fixed := t.fixed_rows_match
  cases hg : t.component.generation with
  | demand =>
    simp only [Trace.pad, Trace.padRows, demand, hg, ite_true, List.length_append, List.length_map,
      List.length_replicate]
    omega
  | preallocated =>
    simp only [Component.FixedRowsMatch, hg] at fixed
    simp [Trace.pad, Trace.padRows, demand, height, hg, fixed.1]

lemma count_le {sizes caps : List ℕ} (h : List.Forall₂ (· ≤ ·) sizes caps) (name : String) :
    ens.interactionCount name sizes ≤ ens.interactionCount name caps := by
  unfold Ensemble.interactionCount
  apply Nat.add_le_add_left
  generalize ens.tables = cs
  induction h generalizing cs with
  | nil => simp
  | cons h _ ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      simp only [List.zipWith_cons_cons, List.sum_cons]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ h) (ih cs)

/-- Every interaction still occupies one slot in the budget, even with zero multiplicity. -/
def Statement (ens : Ensemble F PublicIO) (b : Balance F) (p : CapacityProfile) (x : PublicIO F) : Prop :=
  ens.interactionsFit b (heights ens p) ∧
  ∃ w : Witness ens, w.publicInput = x ∧ w.Shape p ∧ w.Constraints ∧ w.Balanced b

variable {b : Balance F} [Compatible b]

/-- Exactly the original relation restricted to witnesses that fit the public capacities. -/
theorem statement_iff (hs : ∀ c ∈ ens.tables, Supported c) (p : CapacityProfile) (x : PublicIO F) :
    Statement ens b p x ↔ ens.interactionsFit b (heights ens p) ∧
      ∃ sizes, Fits ens p sizes ∧ ens.Statement b x sizes := by
  constructor
  · rintro ⟨budget, w, hx, shape, hc, hb⟩
    have fit := Witness.fits_project shape
    refine ⟨budget, w.project.heights, fit, ?_, w.project, hx, rfl,
      ((w.constraints_iff hs).mp hc).2, (w.balanced_iff hs hc).mp hb⟩
    simp only [Ensemble.interactionsFit, List.all_eq_true] at budget ⊢
    exact fun ch hch => Compatible.smaller (b := b) (count_le fit _) (budget ch hch)
  · rintro ⟨budget, sizes, fit, _, w, hx, rfl, hc, hb⟩
    have constraints := ((Witness.pad p w).constraints_iff hs).mpr
      ⟨Witness.pad_boolean p w, by rw [Witness.project_pad]; exact hc⟩
    refine ⟨budget, Witness.pad p w, hx, Witness.shape_pad fit, constraints, ?_⟩
    rw [(Witness.pad p w).balanced_iff hs constraints, Witness.project_pad]
    exact hb

/-- A height-dependent source assumption must hold for all possible active heights. -/
theorem soundness {A : PublicIO F → List ℕ → Prop} {S : PublicIO F → Prop}
    (hs : ∀ c ∈ ens.tables, Supported c) (sound : ens.Soundness b A S)
    {p : CapacityProfile} {x : PublicIO F} (ha : ∀ sizes, Fits ens p sizes → A x sizes)
    (h : Statement ens b p x) : S x := by
  obtain ⟨_, sizes, fit, statement⟩ := (statement_iff hs p x).mp h
  exact sound x sizes (ha sizes fit) statement

/-- Completeness requires a source witness within the chosen profile and a valid budget
for the entire padded interaction count. -/
theorem completeness {S : PublicIO F → Prop} {p : CapacityProfile}
    (hs : ∀ c ∈ ens.tables, Supported c) (budget : ens.interactionsFit b (heights ens p))
    (complete : ens.Completeness b (fun _ => Fits ens p) S)
    {x : PublicIO F} (hx : S x) : Statement ens b p x :=
  (statement_iff hs p x).mpr ⟨budget, complete x hx⟩

end Clean.Air.Flat.Enabled
