module

public import Clean.Air.Enabled.Table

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

/-- The bounds include the preallocated heights, already exact in a source witness. -/
def Fits (ens : Ensemble F PublicIO) (p : CapacityProfile) (sizes : List ℕ) :=
  List.Forall₂ (· ≤ ·) sizes (heights ens p)

lemma fits_iff (p : CapacityProfile) (w : EnsembleWitness ens) :
    Fits ens p w.heights ↔ ∀ t ∈ w.tables, t.table.length ≤ height p t.component := by
  rw [Fits, heights, ← w.tables_map_component, EnsembleWitness.heights, List.map_map]
  induction w.tables with
  | nil => simp
  | cons t ts ih => simp [ih]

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

variable {p : CapacityProfile}

lemma project (hs : ∀ c ∈ ens.tables, Supported c) (v : EnsembleWitness (ens.enable p))
    (hc : v.Constraints) :
    ∃ w : EnsembleWitness ens, w.publicInput = v.publicInput ∧
      List.Forall₂ (Related p) w.tables v.tables := by
  have aux (cs : List (Component F)) (bs : List (Table F))
      (hs : ∀ c ∈ cs, Supported c) (hc : ∀ b ∈ bs, b.Constraints)
      (hm : bs.map (·.component) = cs.map (·.enable p)) :
      ∃ ts : List (Table F), ts.map (·.component) = cs ∧ List.Forall₂ (Related p) ts bs := by
    induction cs generalizing bs with
    | nil => simp at hm; subst bs; exact ⟨[], rfl, .nil⟩
    | cons c cs ih =>
      cases bs with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons] at hm hs hc
        obtain ⟨a, ha, rel⟩ := project_table hm.1 hs.1 hc.1
        obtain ⟨ts, ht, rest⟩ := ih bs hs.2 hc.2 hm.2
        exact ⟨a :: ts, by simp [ha, ht], .cons rel rest⟩
  obtain ⟨ts, same, rel⟩ := aux ens.tables v.tables hs hc v.tables_map_component
  refine ⟨.ofTables v.publicInput ts same, rfl, ?_⟩
  simp [List.forall₂_iff_get, EnsembleWitness.ofTables, withDerivedData, Related] at rel ⊢
  exact rel

lemma pad (w : EnsembleWitness ens) (fit : Fits ens p w.heights) :
    ∃ v : EnsembleWitness (ens.enable p), v.publicInput = w.publicInput ∧
      List.Forall₂ (Related p) w.tables v.tables := by
  have aux (ts : List (Table F)) (bound : ∀ a ∈ ts, a.table.length ≤ height p a.component) :
      ∃ bs : List (Table F), bs.map (·.component) = ts.map (fun t => t.component.enable p) ∧
        List.Forall₂ (Related p) ts bs := by
    induction ts with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons a ts ih =>
      rw [List.forall_mem_cons] at bound
      obtain ⟨b, rel⟩ := pad_table bound.1
      obtain ⟨bs, ht, rest⟩ := ih bound.2
      exact ⟨b :: bs, by simp [rel.1, ht], .cons rel rest⟩
  obtain ⟨bs, same, rel⟩ := aux w.tables ((fits_iff p w).mp fit)
  have he : bs.map (·.component) = (ens.enable p).tables := by
    change _ = ens.tables.map (·.enable p)
    rw [← w.tables_map_component, List.map_map]
    exact same
  refine ⟨.ofTables w.publicInput bs he, rfl, ?_⟩
  simp [List.forall₂_iff_get, EnsembleWitness.ofTables, withDerivedData, Related] at rel ⊢
  exact rel

variable {w : EnsembleWitness ens} {v : EnsembleWitness (ens.enable p)}

lemma shape (rel : List.Forall₂ (Related p) w.tables v.tables) :
    v.heights = heights ens p ∧ Fits ens p w.heights := by
  rw [fits_iff, heights, ← w.tables_map_component, List.map_map, EnsembleWitness.heights]
  generalize w.tables = ts, v.tables = bs at rel ⊢
  induction rel with
  | nil => simp
  | @cons a b as bs h _ ih =>
    have hf := b.fixed_rows_match
    rw [h.1, fixed_enable] at hf
    have le : a.table.length ≤ height p a.component := by
      rw [h.2.1, ← hf.1, projectRows, List.length_map]
      exact List.length_filter_le _ _
    simp [hf.1, le, ih.1]
    exact ih.2

lemma constraints_iff (hs : ∀ c ∈ ens.tables, Supported c)
    (rel : List.Forall₂ (Related p) w.tables v.tables) : v.Constraints ↔ w.Constraints := by
  rw [← w.tables_map_component, List.forall_mem_map] at hs
  unfold EnsembleWitness.Constraints
  generalize w.tables = ts, v.tables = bs at rel hs ⊢
  induction rel with
  | nil => simp
  | cons h _ ih =>
    rw [List.forall_mem_cons] at hs
    rw [List.forall_mem_cons, List.forall_mem_cons, h.constraints_iff hs.1, ih hs.2]

lemma interactions_eq (hs : ∀ c ∈ ens.tables, Supported c)
    (rel : List.Forall₂ (Related p) w.tables v.tables)
    (hx : w.publicInput = v.publicInput) (hc : v.Constraints) :
    v.interactions.filter nonzero = w.interactions.filter nonzero := by
  unfold EnsembleWitness.interactions
  rw [List.filter_append, List.filter_append]
  congr 1
  · have eq : Expression.eval v.data.publicEnvironment = Expression.eval w.data.publicEnvironment := by
      funext e
      induction e <;> simp_all only [Expression.eval]
      simp [EnsembleWitness.data, deriveProverData, hx]
    change (ens.verifierOperations.interactionValues _).filter _ = _
    congr 1
    apply List.map_congr_left
    intro i _
    simp [AbstractInteraction.eval, eq]
  · rw [← w.tables_map_component, List.forall_mem_map] at hs
    unfold EnsembleWitness.Constraints at hc
    generalize w.tables = ts, v.tables = bs at rel hs hc ⊢
    induction rel with
    | nil => rfl
    | cons h _ ih =>
      rw [List.forall_mem_cons] at hs hc
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_append, List.filter_append,
        h.values_eq hs.1 hc.1, ih hs.2 hc.2]

variable {b : Balance F} [Compatible b]

lemma balanced_iff (hs : ∀ c ∈ ens.tables, Supported c)
    (rel : List.Forall₂ (Related p) w.tables v.tables)
    (hx : w.publicInput = v.publicInput) (hc : v.Constraints) :
    v.Balanced b ↔ w.Balanced b := by
  apply forall_congr'
  intro ch
  apply forall_congr'
  intro hch
  rw [EnsembleWitness.interactionsWith_eq_filter_name (witness := v) hch,
    EnsembleWitness.interactionsWith_eq_filter_name (witness := w) hch,
    ← Compatible.filter, List.filter_comm, interactions_eq hs rel hx hc, List.filter_comm,
    Compatible.filter]

omit [Compatible b] in
lemma interactionsFit_enable (ens : Ensemble F PublicIO) (p : CapacityProfile) (sizes : List ℕ) :
    (ens.enable p).interactionsFit b sizes = ens.interactionsFit b sizes := by
  simp only [Ensemble.interactionsFit, Ensemble.interactionCount, Ensemble.enable,
    List.zipWith_map_left, interaction_count]

/-- The transformed statement fixes the public heights, charges all slots to the budget, and
accepts exactly when some source witness fits the profile. -/
theorem statement_iff (hs : ∀ c ∈ ens.tables, Supported c) (p : CapacityProfile)
    (x : PublicIO F) (sizes : List ℕ) :
    (ens.enable p).Statement b x sizes ↔ sizes = heights ens p ∧
      ens.interactionsFit b (heights ens p) ∧
      ∃ active, Fits ens p active ∧ ens.Statement b x active := by
  rw [Ensemble.Statement, interactionsFit_enable]
  constructor
  · rintro ⟨budget, v, hx, rfl, hc, hb⟩
    obtain ⟨w, hw, rel⟩ := project hs v hc
    obtain ⟨he, fit⟩ := shape rel
    rw [he] at budget
    refine ⟨he, budget, w.heights, fit, ?_, w, hw.trans hx, rfl,
      (constraints_iff hs rel).mp hc, (balanced_iff hs rel hw hc).mp hb⟩
    simp only [Ensemble.interactionsFit, List.all_eq_true] at budget ⊢
    exact fun ch hch => Compatible.smaller (b := b) (count_le fit _) (budget ch hch)
  · rintro ⟨rfl, budget, active, fit, _, w, hx, rfl, hc, hb⟩
    obtain ⟨v, hv, rel⟩ := pad w fit
    have valid := (constraints_iff hs rel).mpr hc
    exact ⟨budget, v, hv.trans hx, (shape rel).1, valid, (balanced_iff hs rel hv.symm valid).mpr hb⟩

variable {A : PublicIO F → List ℕ → Prop} {S : PublicIO F → Prop}

/-- A height-dependent source assumption must hold for all possible active heights. -/
theorem soundness (hs : ∀ c ∈ ens.tables, Supported c) (sound : ens.Soundness b A S) :
    (ens.enable p).Soundness b (fun x _ => ∀ sizes, Fits ens p sizes → A x sizes) S := by
  intro x sizes ha h
  obtain ⟨_, _, active, fit, statement⟩ := (statement_iff hs p x sizes).mp h
  exact sound x active (ha active fit) statement

/-- Completeness requires a source witness within the chosen profile and a valid budget
for the entire padded interaction count. -/
theorem completeness (hs : ∀ c ∈ ens.tables, Supported c)
    (budget : ens.interactionsFit b (heights ens p))
    (complete : ens.Completeness b (fun _ => Fits ens p) S) :
    (ens.enable p).Completeness b (fun _ sizes => sizes = heights ens p) S :=
  fun x hx => ⟨_, rfl, (statement_iff hs p x _).mpr ⟨rfl, budget, complete x hx⟩⟩

end Clean.Air.Flat.Enabled

namespace Clean.Air.Flat
variable {F : Type} [FiniteField F] {PublicIO : TypeMap} [ProvableType PublicIO]
variable {b : Balance F} [Enabled.Compatible b]

/-- Retain the specification of a formal ensemble with public capacities. -/
def FormalEnsemble.enable (ens : FormalEnsemble F PublicIO b) (p : CapacityProfile)
    (hs : ∀ c ∈ ens.ensemble.tables, Enabled.Supported c) : FormalEnsemble F PublicIO b where
  ensemble := ens.ensemble.enable p
  Assumptions x _ := ∀ sizes, Enabled.Fits ens.ensemble p sizes → ens.Assumptions x sizes
  Spec := ens.Spec
  soundness := Enabled.soundness hs ens.soundness
  ProverAssumptions := ens.ProverAssumptions

end Clean.Air.Flat
