/-
R1CS semantics and the certified optimization / wire-renumbering framework.

This module gives the exported R1CS constraints (`Constraint F`, see `Compile.lean`)
a meaning, and states what it means for an R1CS optimization or wire-compaction pass
to be correct.

## Semantics

A witness is an assignment `w : ℕ → F` of field elements to signal numbers. Signal
`0` is the constant `1` (the circom/snarkjs convention), which `Sat` enforces.
A constraint `(a, b, c)` holds when `⟨a, w⟩ · ⟨b, w⟩ = ⟨c, w⟩`.

## Equisatisfiability

A statement only talks about the *public* signals `P` (constant, outputs, public
inputs): "there exist values for the remaining signals such that all constraints
hold". So a pass may eliminate or rewrite private signals freely, as long as the
relation `Rel P cs` on public assignments is preserved:

* `Equisat P cs cs'`: every witness of `cs` satisfies `cs'` (forward), and every
  witness of `cs'` extends, agreeing on `P`, to a witness of `cs` (backward).
* `RenumberEquisat P cs cs'`: generalizes `Equisat` when private wires are
  compacted/renumbered — both directions allow an existential private witness
  agreeing on `P`, preserving `Rel P` and unsatisfiability identically.

## Substitutions

* Non-overlapping substitution (`Subst`, `NonOverlapping`, `equisat_of_subst`):
  simultaneous substitution where no eliminated signal occurs in any RHS.
* Acyclic substitution (`AcyclicSteps`, `extendAcyclic`, `equisat_of_acyclic`):
  elimination-order list of steps `(x, rhs)` where each `x` is absent from `rhs`
  and from all later RHSs and kept constraints; backward witness reconstruction
  unwinds the steps in reverse elimination order.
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

/-- Remove zero coefficients from a linear combination. -/
def dropZeros : List (ℕ × F) → List (ℕ × F)
  | [] => []
  | (i, c) :: rest => if c = 0 then dropZeros rest else (i, c) :: dropZeros rest

/-- Evaluation is unchanged if zero coefficients are removed. -/
theorem evalLC_dropZeros (w : ℕ → F) (lc : List (ℕ × F)) : evalLC w (dropZeros lc) = evalLC w lc := by
  induction lc with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    simp only [dropZeros]
    split_ifs with h
    · rw [ih, evalLC_cons, h]; ring
    · rw [evalLC_cons, evalLC_cons, ih]

theorem mem_dropZeros {i : ℕ} {c : F} {lc : List (ℕ × F)} (h : (i, c) ∈ dropZeros lc) :
    (i, c) ∈ lc := by
  induction lc with
  | nil => simp [dropZeros] at h
  | cons hd tl ih =>
    obtain ⟨j, d⟩ := hd
    simp only [dropZeros] at h
    split_ifs at h with hd
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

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

/-! ## Non-overlapping substitutions -/

/-- A substitution: a partial map from (eliminated) signals to linear combinations. -/
abbrev Subst (F : Type) := ℕ → Option (List (ℕ × F))

/-- `w` respects `s` if every eliminated signal equals its right-hand side under `w`. -/
def Respects (w : ℕ → F) (s : Subst F) : Prop :=
  ∀ i r, s i = some r → w i = evalLC w r

/-- No signal of `lc` is eliminated by `s`. -/
def KeyFree (s : Subst F) (lc : List (ℕ × F)) : Prop :=
  ∀ i c, (i, c) ∈ lc → s i = none

/-- No eliminated signal occurs in any right-hand side. -/
def NonOverlapping (s : Subst F) : Prop :=
  ∀ i r, s i = some r → KeyFree s r

/-- Replace one signal occurrence `c · i` by its right-hand side, if eliminated. -/
def substSig (s : Subst F) (i : ℕ) (c : F) : List (ℕ × F) :=
  match s i with
  | some r => scaleLinComb c r
  | none => [(i, c)]

/-- Apply a substitution to a linear combination. -/
def applySubst (s : Subst F) : List (ℕ × F) → List (ℕ × F)
  | [] => []
  | (i, c) :: rest => addLinCombs (substSig s i c) (applySubst s rest)

/-- Evaluation of a substituted signal equals the evaluation of its right-hand side. -/
theorem evalLC_substSig {w : ℕ → F} {s : Subst F} (hw : Respects w s) (i : ℕ) (c : F) :
    evalLC w (substSig s i c) = c * w i := by
  unfold substSig
  cases h : s i with
  | none => simp
  | some r => rw [evalLC_scaleLinComb, hw i r h]

/-- Evaluation of a substituted linear combination equals the evaluation of the original. -/
theorem evalLC_applySubst {w : ℕ → F} {s : Subst F} (hw : Respects w s) (lc : List (ℕ × F)) :
    evalLC w (applySubst s lc) = evalLC w lc := by
  induction lc with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    simp only [applySubst]
    rw [evalLC_addLinCombs, evalLC_substSig hw, ih, evalLC_cons]

/-- If no signal of `lc` is eliminated by `s`, the same holds for a scaled version of `lc`. -/
theorem keyFree_scaleLinComb {s : Subst F} {k : F} {lc : List (ℕ × F)} (h : KeyFree s lc) :
    KeyFree s (scaleLinComb k lc) := by
  intro i c hic
  obtain ⟨c', hc'⟩ := mem_scaleLinComb hic
  exact h i c' hc'

/-- If no signal of `a` and `b` is eliminated by `s`, the same holds for their sum. -/
theorem keyFree_addLinCombs {s : Subst F} {a b : List (ℕ × F)}
    (ha : KeyFree s a) (hb : KeyFree s b) : KeyFree s (addLinCombs a b) := by
  intro i c hic
  rcases mem_addLinCombs hic with ⟨c', hc'⟩ | ⟨c', hc'⟩
  · exact ha i c' hc'
  · exact hb i c' hc'

/-- If no signal of `lc` is eliminated by `s`, the same holds after removing zero coefficients. -/
theorem keyFree_dropZeros {s : Subst F} {lc : List (ℕ × F)} (h : KeyFree s lc) :
    KeyFree s (dropZeros lc) :=
  fun i c hic => h i c (mem_dropZeros hic)

omit [FiniteField F] in
theorem keyFree_nil (s : Subst F) : KeyFree s [] := fun _ _ h => by simp at h

/-- Applying `s` produces a combination whose signals are free of `t`, provided the
untouched signals of `lc` are free of `t` and every right-hand side of `s` is. -/
theorem keyFree_applySubst_of {s t : Subst F} {lc : List (ℕ × F)}
    (h1 : ∀ i c, (i, c) ∈ lc → s i = none → t i = none)
    (h2 : ∀ i r, s i = some r → KeyFree t r) : KeyFree t (applySubst s lc) := by
  induction lc with
  | nil => exact keyFree_nil t
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    simp only [applySubst]
    refine keyFree_addLinCombs ?_ (ih fun j d hj => h1 j d (List.mem_cons_of_mem _ hj))
    unfold substSig
    cases h : s i with
    | none =>
      intro j d hj
      simp only [List.mem_singleton, Prod.ext_iff] at hj
      obtain ⟨rfl, _⟩ := hj
      exact h1 j c (List.mem_cons_self ..) h
    | some r => exact keyFree_scaleLinComb (h2 i r h)

/-- Applying a substitution preserves the key-free property for non-overlapping substitutions. -/
theorem keyFree_applySubst {s : Subst F} (hNO : NonOverlapping s) (lc : List (ℕ × F)) :
    KeyFree s (applySubst s lc) :=
  keyFree_applySubst_of (fun _ _ _ h => h) hNO

/-! ## Witness extension -/

/-- Recompute eliminated signals from their right-hand sides: the canonical way to turn a
witness of the simplified system back into a witness of the original one. -/
def extend (s : Subst F) (w' : ℕ → F) : ℕ → F :=
  fun i => match s i with
    | some r => evalLC w' r
    | none => w' i

theorem extend_of_none {s : Subst F} {w' : ℕ → F} {i : ℕ} (h : s i = none) :
    extend s w' i = w' i := by
  simp [extend, h]

theorem evalLC_extend_of_keyFree {s : Subst F} {w' : ℕ → F} {lc : List (ℕ × F)}
    (h : KeyFree s lc) : evalLC (extend s w') lc = evalLC w' lc :=
  evalLC_congr fun i c hic => extend_of_none (h i c hic)

theorem respects_extend {s : Subst F} (hNO : NonOverlapping s) (w' : ℕ → F) :
    Respects (extend s w') s := by
  intro i r hi
  have h1 : extend s w' i = evalLC w' r := by simp [extend, hi]
  rw [h1, evalLC_extend_of_keyFree (hNO i r hi)]

/-! ## Substitution and normalization of constraints -/

/-- Apply a substitution to all three linear combinations of a constraint. -/
def applySubst3 (s : Subst F) : Constraint F → Constraint F
  | (a, b, c) => (applySubst s a, applySubst s b, applySubst s c)

def KeyFree3 (s : Subst F) : Constraint F → Prop
  | (a, b, c) => KeyFree s a ∧ KeyFree s b ∧ KeyFree s c

theorem holds_applySubst3 {w : ℕ → F} {s : Subst F} (hw : Respects w s) (c : Constraint F) :
    Constraint.Holds w (applySubst3 s c) ↔ Constraint.Holds w c := by
  rcases c with ⟨a, b, c⟩
  simp only [applySubst3, Constraint.Holds, evalLC_applySubst hw]

theorem keyFree3_applySubst3 {s : Subst F} (hNO : NonOverlapping s) (c : Constraint F) :
    KeyFree3 s (applySubst3 s c) := by
  rcases c with ⟨a, b, c⟩
  exact ⟨keyFree_applySubst hNO a, keyFree_applySubst hNO b, keyFree_applySubst hNO c⟩

theorem holds_extend_of_keyFree3 {s : Subst F} {w' : ℕ → F} {c : Constraint F}
    (h : KeyFree3 s c) : Constraint.Holds (extend s w') c ↔ Constraint.Holds w' c := by
  rcases c with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc⟩ := h
  simp only [Constraint.Holds, evalLC_extend_of_keyFree ha, evalLC_extend_of_keyFree hb,
    evalLC_extend_of_keyFree hc]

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

/-- Canonical form of `(a, b, c)` with zero coefficients already dropped: if
`a` or `b` is empty the product is `0`; if one factor is the constant `k`,
fold it into the linear part as `c - k·(other) = 0`. Linear constraints
are always represented as `([], [], lc)`, meaning `lc = 0`. -/
def normalizeCore (a b c : List (ℕ × F)) : Constraint F :=
  if a = [] ∨ b = [] then ([], [], c)
  else match isConstLC a with
    | some k => ([], [], dropZeros (addLinCombs c (scaleLinComb (-k) b)))
    | none => match isConstLC b with
      | some k => ([], [], dropZeros (addLinCombs c (scaleLinComb (-k) a)))
      | none => (a, b, c)

/-- Bring a constraint into canonical form: drop zero coefficients, then `normalizeCore`. -/
def normalize : Constraint F → Constraint F
  | (a, b, c) => normalizeCore (dropZeros a) (dropZeros b) (dropZeros c)

theorem holds_normalizeCore {w : ℕ → F} (h0 : w 0 = 1) (a b c : List (ℕ × F)) :
    Constraint.Holds w (normalizeCore a b c) ↔ evalLC w a * evalLC w b = evalLC w c := by
  by_cases hab : a = [] ∨ b = []
  · simp only [normalizeCore, hab, ↓reduceIte, Constraint.Holds]
    rcases hab with rfl | rfl <;> simp
  · simp only [normalizeCore, hab, ↓reduceIte]
    cases hka : isConstLC a with
    | some k =>
      obtain rfl := isConstLC_eq_some hka
      simp only [Constraint.Holds, evalLC_dropZeros, evalLC_addLinCombs, evalLC_scaleLinComb,
        evalLC_cons, evalLC_nil, h0, mul_one, add_zero, zero_mul]
      constructor <;> intro h <;> linear_combination h
    | none =>
      cases hkb : isConstLC b with
      | some k =>
        obtain rfl := isConstLC_eq_some hkb
        simp only [Constraint.Holds, evalLC_dropZeros, evalLC_addLinCombs, evalLC_scaleLinComb,
          evalLC_cons, evalLC_nil, h0, mul_one, add_zero, zero_mul]
        constructor <;> intro h <;> linear_combination h
      | none => exact Iff.rfl

/-- If a constraint is brought into canonical form by `normalize`, its evaluation is preserved. -/
theorem holds_normalize {w : ℕ → F} (h0 : w 0 = 1) (c : Constraint F) :
    Constraint.Holds w (normalize c) ↔ Constraint.Holds w c := by
  rcases c with ⟨a, b, c⟩
  show Constraint.Holds w (normalizeCore (dropZeros a) (dropZeros b) (dropZeros c)) ↔ _
  rw [holds_normalizeCore h0]
  simp only [Constraint.Holds, evalLC_dropZeros]

theorem keyFree3_normalizeCore {s : Subst F} {a b c : List (ℕ × F)}
    (ha : KeyFree s a) (hb : KeyFree s b) (hc : KeyFree s c) :
    KeyFree3 s (normalizeCore a b c) := by
  by_cases hab : a = [] ∨ b = []
  · simp only [normalizeCore, hab, ↓reduceIte]
    exact ⟨keyFree_nil s, keyFree_nil s, hc⟩
  · simp only [normalizeCore, hab, ↓reduceIte]
    cases hka : isConstLC a with
    | some k =>
      simp only [KeyFree3]
      exact ⟨keyFree_nil s, keyFree_nil s,
        keyFree_dropZeros (keyFree_addLinCombs hc (keyFree_scaleLinComb hb))⟩
    | none =>
      cases hkb : isConstLC b with
      | some k =>
        simp only [KeyFree3]
        exact ⟨keyFree_nil s, keyFree_nil s,
          keyFree_dropZeros (keyFree_addLinCombs hc (keyFree_scaleLinComb ha))⟩
      | none => exact ⟨ha, hb, hc⟩

/-- If a constraint is brought into canonical form by `normalize`, `KeyFree3` is preserved. -/
theorem keyFree3_normalize {s : Subst F} {c : Constraint F} (h : KeyFree3 s c) :
    KeyFree3 s (normalize c) := by
  rcases c with ⟨a, b, c⟩
  obtain ⟨ha, hb, hc⟩ := h
  exact keyFree3_normalizeCore (keyFree_dropZeros ha) (keyFree_dropZeros hb) (keyFree_dropZeros hc)

/-- Substitute, then normalize. -/
def simpConstraint (s : Subst F) (c : Constraint F) : Constraint F :=
  normalize (applySubst3 s c)

theorem holds_simpConstraint {w : ℕ → F} {s : Subst F} (h0 : w 0 = 1) (hw : Respects w s)
    (c : Constraint F) : Constraint.Holds w (simpConstraint s c) ↔ Constraint.Holds w c := by
  rw [simpConstraint, holds_normalize h0, holds_applySubst3 hw]

theorem keyFree3_simpConstraint {s : Subst F} (hNO : NonOverlapping s) (c : Constraint F) :
    KeyFree3 s (simpConstraint s c) :=
  keyFree3_normalize (keyFree3_applySubst3 hNO c)

/-! ## Generic substitution frame theorems -/

/--
**Non-overlapping substitution frame theorem.** A pass that eliminates private signals via a
non-overlapping substitution `s` and keeps the constraints `out` is correct, provided
`(s, out)` and the original system `cs` imply each other:

* `hFwd`: every witness of `cs` respects `s` and satisfies `out`;
* `hBwd`: every witness (with `w 0 = 1`) respecting `s` and satisfying `out` satisfies `cs`.

The simplified system is `out` with `s` applied. The backward witness is `extend s w'`.
-/
theorem equisat_of_subst {P : ℕ → Prop} (s : Subst F) (cs out : List (Constraint F))
    (hNO : NonOverlapping s) (hP : ∀ p, P p → s p = none) (h0 : P 0)
    (hFwd : ∀ w, Sat w cs → Respects w s ∧ ∀ c ∈ out, Constraint.Holds w c)
    (hBwd : ∀ w, w 0 = 1 → Respects w s → (∀ c ∈ out, Constraint.Holds w c) →
      ∀ c ∈ cs, Constraint.Holds w c) :
    Equisat P cs (out.map (simpConstraint s)) where
  forward w hw := by
    obtain ⟨hr, hout⟩ := hFwd w hw
    refine ⟨hw.1, fun c' hc' => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    exact (holds_simpConstraint hw.1 hr c).mpr (hout c hc)
  backward w' hw' := by
    have h0' : extend s w' 0 = 1 := (extend_of_none (hP 0 h0)).trans hw'.1
    have hr : Respects (extend s w') s := respects_extend hNO w'
    refine ⟨extend s w', fun p hp => extend_of_none (hP p hp), h0', hBwd _ h0' hr ?_⟩
    intro c hc
    have h1 : Constraint.Holds w' (simpConstraint s c) := hw'.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have h2 : Constraint.Holds (extend s w') (simpConstraint s c) :=
      (holds_extend_of_keyFree3 (keyFree3_simpConstraint hNO c)).mpr h1
    exact (holds_simpConstraint h0' hr c).mp h2

/-! ## Acyclic (elimination-order) substitutions -/

/-- A list of elimination equations `(x, rhs)` in elimination order (earliest first):
`x` is eliminated first and cannot appear in `rhs` or any later equation's RHS. -/
def AcyclicSteps : List (ℕ × List (ℕ × F)) → Prop
  | [] => True
  | (x, rhs) :: rest =>
    ¬ LinComb.OccursIn x rhs ∧
    (∀ y r, (y, r) ∈ rest → x ≠ y ∧ ¬ LinComb.OccursIn x r) ∧
    AcyclicSteps rest

/-- A witness satisfies every equation in an elimination list. -/
def RespectsSteps (w : ℕ → F) (steps : List (ℕ × List (ℕ × F))) : Prop :=
  ∀ x r, (x, r) ∈ steps → w x = evalLC w r

/-- Reconstruct eliminated signals by unwinding `steps` from last-eliminated back to
first-eliminated. -/
def extendAcyclic : List (ℕ × List (ℕ × F)) → (ℕ → F) → (ℕ → F)
  | [], w' => w'
  | (x, rhs) :: rest, w' =>
    let wRest := extendAcyclic rest w'
    fun i => if i = x then evalLC wRest rhs else wRest i

theorem extendAcyclic_of_not_mem {steps : List (ℕ × List (ℕ × F))} {w' : ℕ → F} {i : ℕ}
    (h : ∀ r, (i, r) ∉ steps) : extendAcyclic steps w' i = w' i := by
  induction steps with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨x, rhs⟩ := hd
    simp only [extendAcyclic]
    have hne : i ≠ x := fun heq => h rhs (heq ▸ List.mem_cons_self ..)
    simp only [hne, ↓reduceIte]
    exact ih fun r hr => h r (List.mem_cons_of_mem _ hr)

theorem respectsSteps_extendAcyclic {steps : List (ℕ × List (ℕ × F))}
    (hA : AcyclicSteps steps) (w' : ℕ → F) :
    RespectsSteps (extendAcyclic steps w') steps := by
  induction steps with
  | nil => intro x r hr; simp at hr
  | cons hd tl ih =>
    obtain ⟨x, rhs⟩ := hd
    obtain ⟨hNotSelf, hNotRest, hRestA⟩ := hA
    have ih' := ih hRestA
    intro y r hyr
    simp only [extendAcyclic]
    rcases List.mem_cons.mp hyr with hEq | hMem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      simp only [↓reduceIte]
      symm
      exact evalLC_congr fun i c hic => by
        have hne : i ≠ y := fun heq => hNotSelf ⟨c, heq ▸ hic⟩
        simp [hne]
    · obtain ⟨hxy, hNotR⟩ := hNotRest y r hMem
      simp only [hxy.symm, ↓reduceIte]
      rw [ih' y r hMem]
      symm
      exact evalLC_congr fun i c hic => by
        have hne : i ≠ x := fun heq => hNotR ⟨c, heq ▸ hic⟩
        simp [hne]

/--
**Acyclic substitution frame theorem.** Generalizes `equisat_of_subst` to lazy
elimination-order substitutions (such as sparse Gaussian elimination) without requiring
eager back-substitution into previously recorded RHSs.
-/
theorem equisat_of_acyclic {P : ℕ → Prop} (steps : List (ℕ × List (ℕ × F)))
    (cs cs' : List (Constraint F))
    (hA : AcyclicSteps steps)
    (hP : ∀ p, P p → ∀ r, (p, r) ∉ steps) (h0 : P 0)
    (hFree : ∀ c ∈ cs', ∀ x r, (x, r) ∈ steps → ¬ Constraint.OccursIn x c)
    (hFwd : ∀ w, Sat w cs → Sat w cs')
    (hBwd : ∀ w, w 0 = 1 → RespectsSteps w steps → (∀ c ∈ cs', Constraint.Holds w c) →
      ∀ c ∈ cs, Constraint.Holds w c) :
    Equisat P cs cs' where
  forward := hFwd
  backward w' hw' := by
    let w := extendAcyclic steps w'
    have h0' : w 0 = 1 := (extendAcyclic_of_not_mem (hP 0 h0)).trans hw'.1
    have hr : RespectsSteps w steps := respectsSteps_extendAcyclic hA w'
    have hcs' : ∀ c ∈ cs', Constraint.Holds w c := fun c hc => by
      refine (holds_congr fun s hs => ?_).mpr (hw'.2 c hc)
      exact extendAcyclic_of_not_mem fun r hr' => hFree c hc s r hr' hs
    exact ⟨w, fun p hp => extendAcyclic_of_not_mem (hP p hp), h0', hBwd w h0' hr hcs'⟩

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
