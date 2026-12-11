/-
R1CS semantics (`Sat`, `Equisat`, `RenumberEquisat`), wire renumbering, and
canonical row deduplication for Clean's exported R1CS constraints.
-/
module

public import Clean.Backends.Circom.Compile
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Backends.Circom

variable {F : Type} [FiniteField F]

/-! ## Linear combinations -/

/-- Evaluate a linear combination `Σ cᵢ · w(i)` under a witness `w`. -/
def evalLC (w : ℕ → F) (lc : List (ℕ × F)) : F :=
  (lc.map fun (i, c) => c * w i).sum

@[simp] theorem evalLC_nil (w : ℕ → F) : evalLC w [] = 0 := rfl

@[simp] theorem evalLC_cons (w : ℕ → F) (i : ℕ) (c : F) (lc : List (ℕ × F)) :
    evalLC w ((i, c) :: lc) = c * w i + evalLC w lc := by
  simp [evalLC]

@[simp] theorem evalLC_append (w : ℕ → F) (a b : List (ℕ × F)) :
    evalLC w (a ++ b) = evalLC w a + evalLC w b := by
  simp [evalLC, List.map_append, List.sum_append]

/-- Filtering out zero coefficients does not change linear combination evaluation. -/
theorem evalLC_normLinComb (w : ℕ → F) (lc : List (ℕ × F)) :
    evalLC w (normLinComb lc) = evalLC w lc := by
  induction lc with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    unfold normLinComb at ih ⊢
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with h
    · rw [evalLC_cons, evalLC_cons, ih]
    · have hc0 : c = 0 := Classical.not_not.mp h
      rw [ih, evalLC_cons, hc0]
      ring

theorem mem_normLinComb {i : ℕ} {c : F} {lc : List (ℕ × F)} (h : (i, c) ∈ normLinComb lc) :
    (i, c) ∈ lc :=
  (List.mem_filter.mp h).1

/-- Evaluate a scaled linear combination `k * lc` equals `k` times `evalLC w lc`. -/
theorem evalLC_scaleLinComb (w : ℕ → F) (k : F) (lc : List (ℕ × F)) :
    evalLC w (scaleLinComb k lc) = k * evalLC w lc := by
  unfold scaleLinComb
  split_ifs with hk
  · subst hk; simp
  · rw [evalLC_normLinComb]
    induction lc with
    | nil => simp
    | cons hd tl ih =>
      obtain ⟨i, c⟩ := hd
      simp only [List.map_cons, evalLC_cons, ih]
      ring

/-- Evaluate the sum of two linear combinations equals the sum of their evaluations. -/
theorem evalLC_addLinCombs (w : ℕ → F) :
    ∀ (a b : List (ℕ × F)), evalLC w (addLinCombs a b) = evalLC w a + evalLC w b
  | [], b => by simp [addLinCombs]
  | (i1, c1) :: xs, [] => by simp [addLinCombs]
  | (i1, c1) :: xs, (i2, c2) :: ys => by
    simp only [addLinCombs]
    split_ifs with h1 h2 h3
    · rw [evalLC_cons, evalLC_addLinCombs w xs ((i2, c2) :: ys)]
      simp only [evalLC_cons]
      ring
    · subst h2
      rw [evalLC_addLinCombs w xs ys]
      simp only [evalLC_cons]
      linear_combination -(w i1) * h3
    · subst h2
      rw [evalLC_cons, evalLC_addLinCombs w xs ys]
      simp only [evalLC_cons]
      ring
    · rw [evalLC_cons, evalLC_addLinCombs w ((i1, c1) :: xs) ys]
      simp only [evalLC_cons]
      ring

/-- Membership in a merged linear combination comes from one of the inputs. -/
theorem mem_addLinCombs {i : ℕ} {c : F} :
    ∀ {a b : List (ℕ × F)}, (i, c) ∈ addLinCombs a b →
      (∃ c', (i, c') ∈ a) ∨ (∃ c', (i, c') ∈ b)
  | [], b, h => by simp only [addLinCombs] at h; exact .inr ⟨c, h⟩
  | (i1, c1) :: xs, [], h => by simp only [addLinCombs] at h; exact .inl ⟨c, h⟩
  | (i1, c1) :: xs, (i2, c2) :: ys, h => by
    simp only [addLinCombs] at h
    split_ifs at h with h1 h2 h3
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inl ⟨_, List.mem_cons_self ..⟩
      · rcases mem_addLinCombs h with ⟨c', hc'⟩ | ⟨c', hc'⟩
        · exact .inl ⟨c', List.mem_cons_of_mem _ hc'⟩
        · exact .inr ⟨c', hc'⟩
    · rcases mem_addLinCombs h with ⟨c', hc'⟩ | ⟨c', hc'⟩
      · exact .inl ⟨c', List.mem_cons_of_mem _ hc'⟩
      · exact .inr ⟨c', List.mem_cons_of_mem _ hc'⟩
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inl ⟨_, List.mem_cons_self ..⟩
      · rcases mem_addLinCombs h with ⟨c', hc'⟩ | ⟨c', hc'⟩
        · exact .inl ⟨c', List.mem_cons_of_mem _ hc'⟩
        · exact .inr ⟨c', List.mem_cons_of_mem _ hc'⟩
    · rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inr ⟨_, List.mem_cons_self ..⟩
      · rcases mem_addLinCombs h with ⟨c', hc'⟩ | ⟨c', hc'⟩
        · exact .inl ⟨c', hc'⟩
        · exact .inr ⟨c', List.mem_cons_of_mem _ hc'⟩

/-- Membership in a scaled linear combination comes from the original linear combination. -/
theorem mem_scaleLinComb {i : ℕ} {c k : F} {lc : List (ℕ × F)} (h : (i, c) ∈ scaleLinComb k lc) :
    ∃ c', (i, c') ∈ lc := by
  unfold scaleLinComb at h
  split_ifs at h with hk
  · simp at h
  · have hmap := mem_normLinComb h
    simp only [List.mem_map, Prod.ext_iff] at hmap
    obtain ⟨⟨i', c'⟩, hmem, hi, _⟩ := hmap
    exact ⟨c', hi ▸ hmem⟩

/-- Evaluation only depends on the witness at the signals that occur. -/
theorem evalLC_congr {w w' : ℕ → F} {lc : List (ℕ × F)}
    (h : ∀ i c, (i, c) ∈ lc → w i = w' i) : evalLC w lc = evalLC w' lc := by
  induction lc with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    rw [evalLC_cons, evalLC_cons, h i c (List.mem_cons_self ..),
      ih (fun j d hj => h j d (List.mem_cons_of_mem _ hj))]

/-! ## Constraints and satisfaction -/

/-- `(a, b, c)` holds under `w` iff `⟨a, w⟩ · ⟨b, w⟩ = ⟨c, w⟩`. -/
def Constraint.Holds (w : ℕ → F) : Constraint F → Prop
  | (a, b, c) => evalLC w a * evalLC w b = evalLC w c

/-- Signal `s` occurs in linear combination `lc`. -/
def LinComb.OccursIn (s : ℕ) (lc : List (ℕ × F)) : Prop :=
  ∃ c, (s, c) ∈ lc

/-- Signal `s` occurs in constraint `(a, b, c)`. -/
def Constraint.OccursIn (s : ℕ) : Constraint F → Prop
  | (a, b, c) => LinComb.OccursIn s a ∨ LinComb.OccursIn s b ∨ LinComb.OccursIn s c

theorem holds_congr {w w' : ℕ → F} {con : Constraint F}
    (h : ∀ s, Constraint.OccursIn s con → w s = w' s) :
    Constraint.Holds w con ↔ Constraint.Holds w' con := by
  rcases con with ⟨a, b, c⟩
  have ha : evalLC w a = evalLC w' a := evalLC_congr fun i k hi => h i (.inl ⟨k, hi⟩)
  have hb : evalLC w b = evalLC w' b := evalLC_congr fun i k hi => h i (.inr (.inl ⟨k, hi⟩))
  have hc : evalLC w c = evalLC w' c := evalLC_congr fun i k hi => h i (.inr (.inr ⟨k, hi⟩))
  simp only [Constraint.Holds, ha, hb, hc]

/-- A witness satisfies an R1CS: signal `0` is the constant `1`, and every constraint holds. -/
def Sat (w : ℕ → F) (cs : List (Constraint F)) : Prop :=
  w 0 = 1 ∧ ∀ c ∈ cs, Constraint.Holds w c

theorem sat_append_singleton {w : ℕ → F} {cs : List (Constraint F)} {c : Constraint F} :
    Sat w (cs ++ [c]) ↔ Sat w cs ∧ Constraint.Holds w c := by
  simp only [Sat, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨⟨h0, fun c hc => h c (.inl hc)⟩, h c (.inr rfl)⟩
  · rintro ⟨⟨h0, h⟩, hc⟩
    refine ⟨h0, fun c' hc' => ?_⟩
    rcases hc' with hc' | rfl
    · exact h c' hc'
    · exact hc

/-- The relation an R1CS defines on the public signals `P`: an assignment `v` of the
public signals is accepted iff it extends to a full satisfying witness. -/
def Rel (P : ℕ → Prop) (cs : List (Constraint F)) (v : ℕ → F) : Prop :=
  ∃ w, (∀ p, P p → w p = v p) ∧ Sat w cs

/-- `cs'` is a correct simplification of `cs` with respect to the public signals `P`,
preserving witnesses in the forward direction without renumbering wires. -/
structure Equisat (P : ℕ → Prop) (cs cs' : List (Constraint F)) : Prop where
  /-- Honest witnesses of the original still satisfy the simplified system. -/
  forward : ∀ w, Sat w cs → Sat w cs'
  /-- Witnesses of the simplified system extend (agreeing on `P`) to witnesses of the original. -/
  backward : ∀ w', Sat w' cs' → ∃ w, (∀ p, P p → w p = w' p) ∧ Sat w cs

/-- Equivalence of R1CS systems with respect to public signals. -/
theorem Equisat.rel_iff {P : ℕ → Prop} {cs cs' : List (Constraint F)}
    (h : Equisat P cs cs') (v : ℕ → F) : Rel P cs v ↔ Rel P cs' v := by
  constructor
  · rintro ⟨w, hw, hsat⟩
    exact ⟨w, hw, h.forward w hsat⟩
  · rintro ⟨w', hw', hsat'⟩
    obtain ⟨w, hagree, hsat⟩ := h.backward w' hsat'
    exact ⟨w, fun p hp => (hagree p hp).trans (hw' p hp), hsat⟩

/-- Reflexivity of `Equisat`. -/
theorem Equisat.refl (P : ℕ → Prop) (cs : List (Constraint F)) : Equisat P cs cs where
  forward _ h := h
  backward w' h := ⟨w', fun _ _ => rfl, h⟩

/-- Transitivity of `Equisat`. -/
theorem Equisat.trans {P : ℕ → Prop} {cs cs' cs'' : List (Constraint F)}
    (h1 : Equisat P cs cs') (h2 : Equisat P cs' cs'') : Equisat P cs cs'' where
  forward w h := h2.forward w (h1.forward w h)
  backward w'' h := by
    obtain ⟨w', hw', hsat'⟩ := h2.backward w'' h
    obtain ⟨w, hw, hsat⟩ := h1.backward w' hsat'
    exact ⟨w, fun p hp => (hw p hp).trans (hw' p hp), hsat⟩

/-- Unsatisfiability is preserved by any `Equisat` transformation. -/
theorem Equisat.unsat_iff {P : ℕ → Prop} {cs cs' : List (Constraint F)}
    (h : Equisat P cs cs') : (∀ w, ¬ Sat w cs) ↔ (∀ w', ¬ Sat w' cs') := by
  constructor
  · intro hu w' hw'
    obtain ⟨w, _, hw⟩ := h.backward w' hw'
    exact hu w hw
  · intro hu w hw
    exact hu w (h.forward w hw)

/-- Monotonicity of `Equisat` in the public-signal predicate: strengthening `P` to `Q`
(preserving more signals) implies preserving fewer signals. -/
theorem Equisat.mono {P Q : ℕ → Prop} {cs cs' : List (Constraint F)}
    (hPQ : ∀ p, P p → Q p) (h : Equisat Q cs cs') : Equisat P cs cs' where
  forward := h.forward
  backward w' hw' := by
    obtain ⟨w, hagree, hsat⟩ := h.backward w' hw'
    exact ⟨w, fun p hp => hagree p (hPQ p hp), hsat⟩

/-! ## Constant linear combinations -/

/-- `some k` iff the linear combination is the constant `k` (i.e. `[(0, k)]`). -/
def isConstLC : List (ℕ × F) → Option F
  | [(0, k)] => some k
  | _ => none

omit [FiniteField F] in
theorem isConstLC_eq_some : ∀ {lc : List (ℕ × F)} {k : F}, isConstLC lc = some k → lc = [(0, k)]
  | [(0, k')], k, h => by simp [isConstLC] at h; subst h; rfl
  | [], _, h => by simp [isConstLC] at h
  | [(n + 1, _)], _, h => by simp [isConstLC] at h
  | _ :: _ :: _, _, h => by simp [isConstLC] at h

/-! ## Wire renumbering and compaction equisatisfiability -/

/-- Generalized equisatisfiability allowing private wire renumbering: both directions
allow existential private witnesses agreeing on the public signals `P`. -/
structure RenumberEquisat (P : ℕ → Prop) (cs cs' : List (Constraint F)) : Prop where
  forward : ∀ w, Sat w cs → ∃ w', (∀ p, P p → w' p = w p) ∧ Sat w' cs'
  backward : ∀ w', Sat w' cs' → ∃ w, (∀ p, P p → w p = w' p) ∧ Sat w cs

theorem Equisat.toRenumberEquisat {P : ℕ → Prop} {cs cs' : List (Constraint F)}
    (h : Equisat P cs cs') : RenumberEquisat P cs cs' where
  forward w hw := ⟨w, fun _ _ => rfl, h.forward w hw⟩
  backward := h.backward

theorem RenumberEquisat.rel_iff {P : ℕ → Prop} {cs cs' : List (Constraint F)}
    (h : RenumberEquisat P cs cs') (v : ℕ → F) : Rel P cs v ↔ Rel P cs' v := by
  constructor
  · rintro ⟨w, hw, hsat⟩
    obtain ⟨w', hagree, hsat'⟩ := h.forward w hsat
    exact ⟨w', fun p hp => (hagree p hp).trans (hw p hp), hsat'⟩
  · rintro ⟨w', hw', hsat'⟩
    obtain ⟨w, hagree, hsat⟩ := h.backward w' hsat'
    exact ⟨w, fun p hp => (hagree p hp).trans (hw' p hp), hsat⟩

theorem RenumberEquisat.unsat_iff {P : ℕ → Prop} {cs cs' : List (Constraint F)}
    (h : RenumberEquisat P cs cs') : (∀ w, ¬ Sat w cs) ↔ (∀ w', ¬ Sat w' cs') := by
  constructor
  · intro hu w' hw'
    obtain ⟨w, _, hw⟩ := h.backward w' hw'
    exact hu w hw
  · intro hu w hw
    obtain ⟨w', _, hw'⟩ := h.forward w hw
    exact hu w' hw'

theorem RenumberEquisat.refl (P : ℕ → Prop) (cs : List (Constraint F)) :
    RenumberEquisat P cs cs where
  forward w hw := ⟨w, fun _ _ => rfl, hw⟩
  backward w' hw' := ⟨w', fun _ _ => rfl, hw'⟩

theorem RenumberEquisat.symm {P : ℕ → Prop} {cs cs' : List (Constraint F)}
    (h : RenumberEquisat P cs cs') : RenumberEquisat P cs' cs where
  forward := h.backward
  backward := h.forward

theorem RenumberEquisat.trans {P : ℕ → Prop} {cs cs' cs'' : List (Constraint F)}
    (h1 : RenumberEquisat P cs cs') (h2 : RenumberEquisat P cs' cs'') :
    RenumberEquisat P cs cs'' where
  forward w hw := by
    obtain ⟨w', hw', hsat'⟩ := h1.forward w hw
    obtain ⟨w'', hw'', hsat''⟩ := h2.forward w' hsat'
    exact ⟨w'', fun p hp => (hw'' p hp).trans (hw' p hp), hsat''⟩
  backward w'' hw'' := by
    obtain ⟨w', hw', hsat'⟩ := h2.backward w'' hw''
    obtain ⟨w, hw, hsat⟩ := h1.backward w' hsat'
    exact ⟨w, fun p hp => (hw p hp).trans (hw' p hp), hsat⟩

/-- Renumber all signal indices in a linear combination via `f`. -/
def renumberLC (f : ℕ → ℕ) (lc : List (ℕ × F)) : List (ℕ × F) :=
  lc.map fun (i, c) => (f i, c)

/-- Renumber all signal indices in a constraint via `f`. -/
def renumberConstraint (f : ℕ → ℕ) : Constraint F → Constraint F
  | (a, b, c) => (renumberLC f a, renumberLC f b, renumberLC f c)

/-- Renumber all constraints in a system via `f`. -/
def renumberConstraints (f : ℕ → ℕ) (cs : List (Constraint F)) : List (Constraint F) :=
  cs.map (renumberConstraint f)

theorem evalLC_renumberLC (w' : ℕ → F) (f : ℕ → ℕ) (lc : List (ℕ × F)) :
    evalLC w' (renumberLC f lc) = evalLC (w' ∘ f) lc := by
  induction lc with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    simp only [renumberLC, List.map_cons, evalLC_cons, Function.comp_apply]
    rw [← renumberLC, ih]

theorem holds_renumberConstraint (w' : ℕ → F) (f : ℕ → ℕ) (c : Constraint F) :
    Constraint.Holds w' (renumberConstraint f c) ↔ Constraint.Holds (w' ∘ f) c := by
  rcases c with ⟨a, b, c⟩
  simp only [renumberConstraint, Constraint.Holds, evalLC_renumberLC]

/-- If `g` is a left inverse of `f` on every signal occurring in `cs` and `g 0 = 0`,
then pulling back a satisfying witness `w` via `w ∘ g` satisfies the renumbered
system. (Used to certify WASM `getWitness(i) = signal[wireToOrig[i]]`.) -/
theorem sat_renumberConstraints_of_leftInv {f g : ℕ → ℕ} {cs : List (Constraint F)}
    (hg0 : g 0 = 0)
    (hinv : ∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → g (f s) = s)
    {w : ℕ → F} (hw : Sat w cs) :
    Sat (w ∘ g) (renumberConstraints f cs) := by
  refine ⟨by simp [hg0, hw.1], fun c' hc' => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
  rw [holds_renumberConstraint]
  refine (holds_congr fun s hs => ?_).mpr (hw.2 c hc)
  simp [hinv c hc s hs]

/-- **Wire renumbering equisatisfiability theorem.** If `f` fixes `0` and all public
signals `P`, and has a left inverse `g` on all occurring signals that also fixes `0`
and `P`, then renumbering `cs` by `f` preserves `Rel P` via `RenumberEquisat`. -/
theorem renumber_equisat {P : ℕ → Prop} (f g : ℕ → ℕ) (cs : List (Constraint F))
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hfP : ∀ p, P p → f p = p) (hgP : ∀ p, P p → g p = p)
    (hinv : ∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → g (f s) = s) :
    RenumberEquisat P cs (renumberConstraints f cs) where
  forward w hw :=
    ⟨w ∘ g, fun p hp => by simp [hgP p hp], sat_renumberConstraints_of_leftInv hg0 hinv hw⟩
  backward w' hw' := by
    refine ⟨w' ∘ f, fun p hp => by simp [hfP p hp], ?_, fun c hc => ?_⟩
    · simp [hf0, hw'.1]
    · exact (holds_renumberConstraint w' f c).mp (hw'.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-! ## Certified O(M) canonical row deduplication -/

theorem lcKey_inj {a b : LinComb F} (h : lcKey a = lcKey b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [lcKey] at h
  | cons hd tl ih =>
    cases b with
    | nil => simp [lcKey] at h
    | cons hd' tl' =>
      obtain ⟨i, c⟩ := hd
      obtain ⟨i', c'⟩ := hd'
      simp only [lcKey, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, hval⟩, hrest⟩ := h
      rw [FiniteField.val_injective hval, ih hrest]

theorem constraintKey_inj {c₁ c₂ : Constraint F} (h : constraintKey c₁ = constraintKey c₂) :
    c₁ = c₂ := by
  rcases c₁ with ⟨a₁, b₁, d₁⟩
  rcases c₂ with ⟨a₂, b₂, d₂⟩
  simp only [constraintKey, Prod.mk.injEq] at h
  rw [lcKey_inj h.1, lcKey_inj h.2.1, lcKey_inj h.2.2]

theorem mem_dedupConstraintsAux_sub {seen : Std.HashSet (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))}
    {acc rest : List (Constraint F)} {c : Constraint F}
    (hc : c ∈ dedupConstraintsAux seen acc rest) :
    c ∈ acc ∨ c ∈ rest := by
  induction rest generalizing seen acc with
  | nil =>
    simp only [dedupConstraintsAux, List.mem_reverse] at hc
    exact .inl hc
  | cons hd tl ih =>
    unfold dedupConstraintsAux at hc
    dsimp only at hc
    split_ifs at hc with hmem
    · rcases ih hc with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
    · rcases ih hc with h | h
      · rcases List.mem_cons.mp h with rfl | hacc
        · exact .inr (List.mem_cons_self ..)
        · exact .inl hacc
      · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_dedupConstraintsAux_of_mem_acc
    {seen : Std.HashSet (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))}
    {acc rest : List (Constraint F)} {c : Constraint F}
    (hc : c ∈ acc) : c ∈ dedupConstraintsAux seen acc rest := by
  induction rest generalizing seen acc with
  | nil =>
    simp only [dedupConstraintsAux, List.mem_reverse]
    exact hc
  | cons hd tl ih =>
    unfold dedupConstraintsAux
    dsimp only
    split_ifs
    · exact ih hc
    · exact ih (List.mem_cons_of_mem _ hc)

theorem holds_of_dedupConstraintsAux
    {seen : Std.HashSet (List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ))}
    {acc rest : List (Constraint F)} {w : ℕ → F}
    (hseen : ∀ k ∈ seen, ∃ c₀, constraintKey c₀ = k ∧ Constraint.Holds w c₀)
    (hacc : ∀ c ∈ acc, Constraint.Holds w c)
    (hres : ∀ c ∈ dedupConstraintsAux seen acc rest, Constraint.Holds w c) :
    ∀ c ∈ rest, Constraint.Holds w c := by
  induction rest generalizing seen acc with
  | nil => intro c hc; simp at hc
  | cons hd tl ih =>
    unfold dedupConstraintsAux at hres
    dsimp only at hres
    intro c hc
    split_ifs at hres with hmem
    · rcases List.mem_cons.mp hc with rfl | htl
      · have hkin : constraintKey c ∈ seen := Std.HashSet.mem_iff_contains.mpr hmem
        obtain ⟨c₀, hkey, hhold⟩ := hseen _ hkin
        rwa [constraintKey_inj hkey] at hhold
      · exact ih hseen hacc hres c htl
    · have hhd : Constraint.Holds w hd :=
        hres hd (mem_dedupConstraintsAux_of_mem_acc (List.mem_cons_self ..))
      rcases List.mem_cons.mp hc with rfl | htl
      · exact hhd
      · refine ih (seen := seen.insert (constraintKey hd)) (acc := hd :: acc) ?_ ?_ hres c htl
        · intro k hk
          rcases Std.HashSet.mem_insert.mp hk with hbeq | hold
          · exact ⟨hd, beq_iff_eq.mp hbeq, hhd⟩
          · exact hseen k hold
        · intro c' hc'
          rcases List.mem_cons.mp hc' with rfl | hacc'
          · exact hhd
          · exact hacc c' hacc'

/-- `dedupConstraints` preserves witness satisfaction identically (both directions, same witness). -/
theorem sat_dedupConstraints_iff (w : ℕ → F) (cs : List (Constraint F)) :
    Sat w (dedupConstraints cs) ↔ Sat w cs := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, holds_of_dedupConstraintsAux ?_ (fun _ hc => by simp at hc) h⟩
    intro k hk
    simp at hk
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun c hc => ?_⟩
    rcases mem_dedupConstraintsAux_sub hc with hnil | hmem
    · simp at hnil
    · exact h c hmem

/-- `dedupConstraints` is certified `Equisat` for every public-signal predicate `P`. -/
theorem dedupConstraints_equisat (P : ℕ → Prop) (cs : List (Constraint F)) :
    Equisat P cs (dedupConstraints cs) where
  forward w hw := (sat_dedupConstraints_iff w cs).mpr hw
  backward w' hw' := ⟨w', fun _ _ => rfl, (sat_dedupConstraints_iff w' cs).mp hw'⟩

end Backends.Circom
