/-
Shared sparse linear-combination algebra, Markowitz pivot selection, and certified
acyclic triangular elimination used by both `Clean.Circuit.Simplify` and
`Backends.Circom.Optimize`.
-/
module

public import Clean.Utils.FiniteField
public import Std.Data.HashMap
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Clean.LinearElim

variable {F : Type} [FiniteField F]

/-! ## Canonical sorted sparse term lists -/

/-- Evaluate a sparse term list `Σ cᵢ · w(i)` under an assignment `w : ℕ → F`. -/
def evalTerms (w : ℕ → F) (lc : List (ℕ × F)) : F :=
  (lc.map fun (v, c) => c * w v).sum

@[simp] theorem evalTerms_nil (w : ℕ → F) : evalTerms w [] = 0 := rfl

@[simp] theorem evalTerms_cons (w : ℕ → F) (v : ℕ) (c : F) (lc : List (ℕ × F)) :
    evalTerms w ((v, c) :: lc) = c * w v + evalTerms w lc := by
  simp [evalTerms]

@[simp] theorem evalTerms_append (w : ℕ → F) (a b : List (ℕ × F)) :
    evalTerms w (a ++ b) = evalTerms w a + evalTerms w b := by
  simp [evalTerms]

theorem evalTerms_perm (w : ℕ → F) {a b : List (ℕ × F)} (h : a.Perm b) :
    evalTerms w a = evalTerms w b :=
  (h.map _).sum_eq

theorem evalTerms_reverse (w : ℕ → F) (lc : List (ℕ × F)) :
    evalTerms w lc.reverse = evalTerms w lc :=
  evalTerms_perm w (List.reverse_perm lc)

/-- Variable / signal indices appearing in a term list. -/
def keys (lc : List (ℕ × F)) : List ℕ := lc.map (·.1)

omit [FiniteField F] in
theorem mem_keys {lc : List (ℕ × F)} {v : ℕ} : v ∈ keys lc ↔ ∃ c, (v, c) ∈ lc := by
  simp [keys]

theorem evalTerms_congr {w w' : ℕ → F} : ∀ {lc : List (ℕ × F)},
    (∀ v ∈ keys lc, w v = w' v) → evalTerms w lc = evalTerms w' lc
  | [], _ => rfl
  | (v, c) :: rest, h => by
    simp only [evalTerms_cons]
    rw [h v (by simp [keys]),
      evalTerms_congr (fun u hu => h u (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr hu))]

/-- Strictly ascending indices (which implies `Nodup`). -/
def Sorted (lc : List (ℕ × F)) : Prop := (keys lc).Pairwise (· < ·)

/-- Strictly descending indices (for O(1) reverse accumulation of untouched terms). -/
def RevSorted (lc : List (ℕ × F)) : Prop := (keys lc).Pairwise (· > ·)

/-- Every coefficient in a term list is nonzero. -/
def Nonzero (lc : List (ℕ × F)) : Prop := ∀ v c, (v, c) ∈ lc → c ≠ 0

/-- Canonical sparse term list: strictly ascending indices and nonzero coefficients. -/
def TermsWF (lc : List (ℕ × F)) : Prop := Sorted lc ∧ Nonzero lc

omit [FiniteField F] in
theorem Sorted.nodup {lc : List (ℕ × F)} (h : Sorted lc) : (keys lc).Nodup :=
  h.imp fun hlt => Nat.ne_of_lt hlt

omit [FiniteField F] in
theorem sorted_nil : Sorted ([] : List (ℕ × F)) := List.Pairwise.nil

omit [FiniteField F] in
theorem sorted_singleton (v : ℕ) (c : F) : Sorted [(v, c)] := List.pairwise_singleton _ _

theorem nonzero_nil : Nonzero ([] : List (ℕ × F)) := fun _ _ h => by simp at h

theorem nonzero_singleton {v : ℕ} {c : F} (hc : c ≠ 0) : Nonzero [(v, c)] := by
  intro w d h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  rw [h.2]
  exact hc

theorem termsWF_nil : TermsWF ([] : List (ℕ × F)) := ⟨sorted_nil, nonzero_nil⟩

omit [FiniteField F] in
theorem sorted_reverse_of_revSorted {lc : List (ℕ × F)} (h : RevSorted lc) :
    Sorted lc.reverse := by
  simp only [Sorted, keys, List.map_reverse, List.pairwise_reverse]
  exact h

theorem nonzero_reverse {lc : List (ℕ × F)} (h : Nonzero lc) : Nonzero lc.reverse :=
  fun v c hvc => h v c (List.mem_reverse.mp hvc)

/-- Sorted merge of two term lists in O(|a| + |b|), combining like indices and dropping zeros. -/
def mergeTerms : List (ℕ × F) → List (ℕ × F) → List (ℕ × F)
  | [], bs => bs
  | as, [] => as
  | (va, ca) :: as, (vb, cb) :: bs =>
    if va < vb then (va, ca) :: mergeTerms as ((vb, cb) :: bs)
    else if vb < va then (vb, cb) :: mergeTerms ((va, ca) :: as) bs
    else if ca + cb = 0 then mergeTerms as bs
    else (va, ca + cb) :: mergeTerms as bs

theorem evalTerms_mergeTerms (w : ℕ → F) :
    ∀ (a b : List (ℕ × F)), evalTerms w (mergeTerms a b) = evalTerms w a + evalTerms w b
  | [], bs => by simp [mergeTerms]
  | a :: as, [] => by simp [mergeTerms]
  | (va, ca) :: as, (vb, cb) :: bs => by
    unfold mergeTerms
    split_ifs with h1 h2 h3
    · rw [evalTerms_cons, evalTerms_mergeTerms w as ((vb, cb) :: bs), evalTerms_cons, evalTerms_cons]
      ring
    · rw [evalTerms_cons, evalTerms_mergeTerms w ((va, ca) :: as) bs, evalTerms_cons, evalTerms_cons]
      ring
    · have hv : va = vb := by omega
      subst hv
      rw [evalTerms_mergeTerms w as bs, evalTerms_cons, evalTerms_cons]
      linear_combination -(w va) * h3
    · have hv : va = vb := by omega
      subst hv
      rw [evalTerms_cons, evalTerms_mergeTerms w as bs, evalTerms_cons, evalTerms_cons]
      ring

theorem mem_keys_mergeTerms :
    ∀ (a b : List (ℕ × F)) {v : ℕ}, v ∈ keys (mergeTerms a b) → v ∈ keys a ∨ v ∈ keys b
  | [], bs, v, hv => .inr (by unfold mergeTerms at hv; exact hv)
  | a :: as, [], v, hv => .inl (by unfold mergeTerms at hv; exact hv)
  | (va, ca) :: as, (vb, cb) :: bs, v, hv => by
    unfold mergeTerms at hv
    split_ifs at hv with h1 h2 h3
    · simp only [keys, List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact .inl (by simp [keys])
      · rcases mem_keys_mergeTerms as ((vb, cb) :: bs) hv with h | h
        · exact .inl (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)
        · exact .inr h
    · simp only [keys, List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact .inr (by simp [keys])
      · rcases mem_keys_mergeTerms ((va, ca) :: as) bs hv with h | h
        · exact .inl h
        · exact .inr (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)
    · rcases mem_keys_mergeTerms as bs hv with h | h
      · exact .inl (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)
      · exact .inr (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)
    · simp only [keys, List.map_cons, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact .inl (by simp [keys])
      · rcases mem_keys_mergeTerms as bs hv with h | h
        · exact .inl (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)
        · exact .inr (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)

theorem sorted_mergeTerms :
    ∀ {a b : List (ℕ × F)}, Sorted a → Sorted b → Sorted (mergeTerms a b)
  | [], bs, _, hb => by unfold mergeTerms; exact hb
  | a :: as, [], ha, _ => by unfold mergeTerms; exact ha
  | (va, ca) :: as, (vb, cb) :: bs, ha, hb => by
    simp only [Sorted, keys, List.map_cons, List.pairwise_cons] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    unfold mergeTerms
    split_ifs with h1 h2 h3
    · simp only [Sorted, keys, List.map_cons, List.pairwise_cons]
      refine ⟨fun w hw => ?_, sorted_mergeTerms ha2 (List.pairwise_cons.mpr ⟨hb1, hb2⟩)⟩
      rcases mem_keys_mergeTerms as ((vb, cb) :: bs) hw with h | h
      · exact ha1 w h
      · simp only [keys, List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact h1
        · exact Nat.lt_trans h1 (hb1 w h)
    · simp only [Sorted, keys, List.map_cons, List.pairwise_cons]
      refine ⟨fun w hw => ?_, sorted_mergeTerms (List.pairwise_cons.mpr ⟨ha1, ha2⟩) hb2⟩
      rcases mem_keys_mergeTerms ((va, ca) :: as) bs hw with h | h
      · simp only [keys, List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact h2
        · exact Nat.lt_trans h2 (ha1 w h)
      · exact hb1 w h
    · exact sorted_mergeTerms ha2 hb2
    · have hv : va = vb := by omega
      subst hv
      simp only [Sorted, keys, List.map_cons, List.pairwise_cons]
      refine ⟨fun w hw => ?_, sorted_mergeTerms ha2 hb2⟩
      rcases mem_keys_mergeTerms as bs hw with h | h
      · exact ha1 w h
      · exact hb1 w h

theorem nonzero_mergeTerms :
    ∀ {a b : List (ℕ × F)}, Nonzero a → Nonzero b → Nonzero (mergeTerms a b)
  | [], bs, _, hb => by unfold mergeTerms; exact hb
  | a :: as, [], ha, _ => by unfold mergeTerms; exact ha
  | (va, ca) :: as, (vb, cb) :: bs, ha, hb => by
    have ha' : Nonzero as := fun w d h => ha w d (List.mem_cons_of_mem _ h)
    have hb' : Nonzero bs := fun w d h => hb w d (List.mem_cons_of_mem _ h)
    unfold mergeTerms
    split_ifs with h1 h2 h3
    · intro w d h
      rcases List.mem_cons.mp h with h | h
      · injection h with _ hcd; rw [hcd]; exact ha va ca (List.mem_cons_self ..)
      · exact nonzero_mergeTerms ha' hb w d h
    · intro w d h
      rcases List.mem_cons.mp h with h | h
      · injection h with _ hcd; rw [hcd]; exact hb vb cb (List.mem_cons_self ..)
      · exact nonzero_mergeTerms ha hb' w d h
    · exact nonzero_mergeTerms ha' hb'
    · intro w d h
      rcases List.mem_cons.mp h with h | h
      · injection h with _ hcd; rw [hcd]; exact h3
      · exact nonzero_mergeTerms ha' hb' w d h

theorem termsWF_mergeTerms {a b : List (ℕ × F)} (ha : TermsWF a) (hb : TermsWF b) :
    TermsWF (mergeTerms a b) :=
  ⟨sorted_mergeTerms ha.1 hb.1, nonzero_mergeTerms ha.2 hb.2⟩

/-- Scale a term list by `k`, returning `[]` when `k = 0`. -/
def scaleTerms (k : F) (lc : List (ℕ × F)) : List (ℕ × F) :=
  if k = 0 then [] else lc.map fun (v, c) => (v, k * c)

theorem evalTerms_scaleTerms (w : ℕ → F) (k : F) (lc : List (ℕ × F)) :
    evalTerms w (scaleTerms k lc) = k * evalTerms w lc := by
  unfold scaleTerms
  split_ifs with hk
  · simp [hk]
  · induction lc with
    | nil => simp
    | cons hd tl ih =>
      obtain ⟨v, c⟩ := hd
      simp only [List.map_cons, evalTerms_cons, ih]
      ring

theorem keys_scaleTerms_subset (k : F) (lc : List (ℕ × F)) {v : ℕ}
    (hv : v ∈ keys (scaleTerms k lc)) : v ∈ keys lc := by
  unfold scaleTerms at hv
  split_ifs at hv with hk
  · simp [keys] at hv
  · simp only [keys, List.map_map] at hv ⊢
    exact hv

theorem sorted_scaleTerms (k : F) {lc : List (ℕ × F)} (h : Sorted lc) :
    Sorted (scaleTerms k lc) := by
  unfold scaleTerms
  split_ifs with hk
  · exact sorted_nil
  · simp only [Sorted, keys, List.map_map]
    exact h

theorem nonzero_scaleTerms (k : F) {lc : List (ℕ × F)} (h : Nonzero lc) :
    Nonzero (scaleTerms k lc) := by
  unfold scaleTerms
  split_ifs with hk
  · exact nonzero_nil
  · intro v d hv
    simp only [List.mem_map] at hv
    obtain ⟨⟨w, c⟩, hwc, heq⟩ := hv
    injection heq with _ hcd
    rw [← hcd]
    exact mul_ne_zero hk (h w c hwc)

theorem termsWF_scaleTerms (k : F) {lc : List (ℕ × F)} (h : TermsWF lc) :
    TermsWF (scaleTerms k lc) :=
  ⟨sorted_scaleTerms k h.1, nonzero_scaleTerms k h.2⟩

/-! ## Affine linear forms -/

/-- An affine linear form `k + Σ cᵢ · w(i)`. Homogeneous linear combinations use `k = 0`. -/
abbrev Aff (F : Type) := F × List (ℕ × F)

/-- Evaluate an affine linear form under `w : ℕ → F`. -/
def evalAff (w : ℕ → F) (l : Aff F) : F := l.1 + evalTerms w l.2

theorem evalAff_congr {w w' : ℕ → F} {l : Aff F}
    (h : ∀ v ∈ keys l.2, w v = w' v) : evalAff w l = evalAff w' l := by
  simp only [evalAff, evalTerms_congr h]

/-- Canonical affine form: strictly sorted indices and nonzero coefficients. -/
def AffWF (l : Aff F) : Prop := TermsWF l.2

/-- Add two affine linear forms in O(|a| + |b|). -/
def addAff (a b : Aff F) : Aff F := (a.1 + b.1, mergeTerms a.2 b.2)

/-- Scale an affine linear form by `k` in O(|l|). -/
def scaleAff (k : F) (l : Aff F) : Aff F := (k * l.1, scaleTerms k l.2)

theorem evalAff_addAff (w : ℕ → F) (a b : Aff F) :
    evalAff w (addAff a b) = evalAff w a + evalAff w b := by
  simp only [addAff, evalAff, evalTerms_mergeTerms]
  ring

theorem evalAff_scaleAff (w : ℕ → F) (k : F) (l : Aff F) :
    evalAff w (scaleAff k l) = k * evalAff w l := by
  simp only [scaleAff, evalAff, evalTerms_scaleTerms]
  ring

theorem affWF_addAff {a b : Aff F} (ha : AffWF a) (hb : AffWF b) : AffWF (addAff a b) :=
  termsWF_mergeTerms ha hb

theorem affWF_scaleAff (k : F) {l : Aff F} (hl : AffWF l) : AffWF (scaleAff k l) :=
  termsWF_scaleTerms k hl

theorem mem_keys_addAff {a b : Aff F} {v : ℕ} (hv : v ∈ keys (addAff a b).2) :
    v ∈ keys a.2 ∨ v ∈ keys b.2 :=
  mem_keys_mergeTerms a.2 b.2 hv

theorem mem_keys_scaleAff {k : F} {l : Aff F} {v : ℕ} (hv : v ∈ keys (scaleAff k l).2) :
    v ∈ keys l.2 :=
  keys_scaleTerms_subset k l.2 hv

/-! ## HashMap-backed one-hop substitution and bounded resolution -/

/-- `w` respects a substitution map `m` if `w x = evalAff w r` for every `x ↦ r`. -/
def RespectsMap (w : ℕ → F) (m : Std.HashMap ℕ (Aff F)) : Prop :=
  ∀ (x : ℕ) (r : Aff F), m[x]? = some r → w x = evalAff w r

/-- Every RHS in `m` has zero constant term (homogeneous R1CS mode, where signal `0` is `1`). -/
def ZeroConstMap (m : Std.HashMap ℕ (Aff F)) : Prop :=
  ∀ (x : ℕ) (r : Aff F), m[x]? = some r → r.1 = 0

/-- Single step of `substAff1`: collects strictly ascending untouched nonzero terms in reverse
into `keptRev` in O(1) each, and merges substituted RHSs (plus any out-of-order untouched
terms on non-canonical inputs) into `extra`. -/
def substAff1Step (m : Std.HashMap ℕ (Aff F))
    (acc : List (ℕ × F) × Aff F) (term : ℕ × F) : List (ℕ × F) × Aff F :=
  let (keptRev, extra) := acc
  let (v, c) := term
  match m[v]? with
  | some r => (keptRev, addAff extra (scaleAff c r))
  | none =>
    if c = 0 then (keptRev, extra)
    else match keptRev with
      | [] => ([(v, c)], extra)
      | (prev, _) :: _ =>
        if prev < v then ((v, c) :: keptRev, extra)
        else (keptRev, addAff extra (0, [(v, c)]))

/-- One-hop linear substitution producing a well-formed sorted `Aff F`. -/
def substAff1 (m : Std.HashMap ℕ (Aff F)) (l : Aff F) : Aff F :=
  let (keptRev, extra) := l.2.foldl (substAff1Step m) ([], (l.1, []))
  (extra.1, mergeTerms keptRev.reverse extra.2)

private theorem evalAff_foldl_substAff1 {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Aff F),
      let res := lc.foldl (substAff1Step m) (keptRev, extra)
      evalTerms w res.1 + evalAff w res.2 = evalTerms w keptRev + evalAff w extra + evalTerms w lc
  | [], _, _ => by simp
  | (v, c) :: tl, keptRev, extra => by
    simp only [List.foldl_cons, substAff1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      split_ifs with hc
      · rw [evalAff_foldl_substAff1 hm tl keptRev extra, evalTerms_cons, hc]
        ring
      · cases keptRev with
        | nil =>
          rw [evalAff_foldl_substAff1 hm tl [(v, c)] extra, evalTerms_cons, evalTerms_nil,
            evalTerms_cons]
          ring
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · rw [evalAff_foldl_substAff1 hm tl ((v, c) :: (prev, cp) :: rest) extra]
            simp only [evalTerms_cons]
            ring
          · rw [evalAff_foldl_substAff1 hm tl ((prev, cp) :: rest) (addAff extra (0, [(v, c)])),
              evalAff_addAff]
            simp only [evalAff, evalTerms_cons, evalTerms_nil]
            ring
    | some r =>
      dsimp only
      rw [evalAff_foldl_substAff1 hm tl keptRev (addAff extra (scaleAff c r)),
        evalAff_addAff, evalAff_scaleAff, evalTerms_cons, hm v r hv]
      ring

theorem evalAff_substAff1 {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) (l : Aff F) :
    evalAff w (substAff1 m l) = evalAff w l := by
  unfold substAff1
  dsimp only [evalAff]
  rw [evalTerms_mergeTerms, evalTerms_reverse]
  have h := evalAff_foldl_substAff1 hm l.2 [] (l.1, [])
  dsimp only [evalAff] at h
  rw [evalTerms_nil, zero_add, add_zero] at h
  linear_combination h

omit [FiniteField F] in
private theorem revSorted_cons {v prev : ℕ} {c cp : F} {rest : List (ℕ × F)}
    (hlt : prev < v) (h : RevSorted ((prev, cp) :: rest)) :
    RevSorted ((v, c) :: (prev, cp) :: rest) := by
  simp only [RevSorted, keys, List.map_cons, List.pairwise_cons] at h ⊢
  refine ⟨fun w hw => ?_, h⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact hlt
  · exact Nat.lt_trans (h.1 w hw) hlt

private theorem affWF_foldl_substAff1 {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r) :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Aff F),
      RevSorted keptRev → Nonzero keptRev → AffWF extra →
      let res := lc.foldl (substAff1Step m) (keptRev, extra)
      RevSorted res.1 ∧ Nonzero res.1 ∧ AffWF res.2
  | [], _, _, hs, hnz, hex => ⟨hs, hnz, hex⟩
  | (v, c) :: tl, keptRev, extra, hs, hnz, hex => by
    simp only [List.foldl_cons, substAff1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      split_ifs with hc
      · exact affWF_foldl_substAff1 hwf tl keptRev extra hs hnz hex
      · cases keptRev with
        | nil =>
          exact affWF_foldl_substAff1 hwf tl [(v, c)] extra
            (List.pairwise_singleton _ _) (nonzero_singleton hc) hex
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · refine affWF_foldl_substAff1 hwf tl ((v, c) :: (prev, cp) :: rest) extra
              (revSorted_cons hlt hs) ?_ hex
            intro w d hwd
            rcases List.mem_cons.mp hwd with heq | hmem
            · injection heq with _ hcd; rw [hcd]; exact hc
            · exact hnz w d hmem
          · exact affWF_foldl_substAff1 hwf tl ((prev, cp) :: rest) (addAff extra (0, [(v, c)]))
              hs hnz (affWF_addAff hex ⟨sorted_singleton v c, nonzero_singleton hc⟩)
    | some r =>
      dsimp only
      exact affWF_foldl_substAff1 hwf tl keptRev (addAff extra (scaleAff c r))
        hs hnz (affWF_addAff hex (affWF_scaleAff c (hwf v r hv)))

theorem affWF_substAff1 {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r) (l : Aff F) :
    AffWF (substAff1 m l) := by
  unfold substAff1
  have ⟨hs, hnz, hex⟩ := affWF_foldl_substAff1 hwf l.2 [] (l.1, [])
    List.Pairwise.nil nonzero_nil termsWF_nil
  exact termsWF_mergeTerms ⟨sorted_reverse_of_revSorted hs, nonzero_reverse hnz⟩ hex

private theorem mem_keys_foldl_substAff1 {m : Std.HashMap ℕ (Aff F)} {P : ℕ → Prop} :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Aff F),
      (∀ u ∈ keys keptRev, P u) →
      (∀ u ∈ keys extra.2, P u) →
      (∀ v ∈ keys lc, m[v]? = none → P v) →
      (∀ (v : ℕ) (r : Aff F), m[v]? = some r → ∀ u ∈ keys r.2, P u) →
      let res := lc.foldl (substAff1Step m) (keptRev, extra)
      (∀ u ∈ keys res.1, P u) ∧ (∀ u ∈ keys res.2.2, P u)
  | [], _, _, hk, he, _, _ => ⟨hk, he⟩
  | (v, c) :: tl, keptRev, extra, hk, he, hlc, hm => by
    have htl : ∀ w ∈ keys tl, m[w]? = none → P w :=
      fun w hw hmn => hlc w (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr hw) hmn
    simp only [List.foldl_cons, substAff1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      have hPv : P v := hlc v (by simp [keys]) hv
      split_ifs with hc
      · exact mem_keys_foldl_substAff1 tl keptRev extra hk he htl hm
      · cases keptRev with
        | nil =>
          refine mem_keys_foldl_substAff1 tl [(v, c)] extra ?_ he htl hm
          intro u hu
          simp only [keys, List.map_cons, List.map_nil, List.mem_singleton] at hu
          subst hu
          exact hPv
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · refine mem_keys_foldl_substAff1 tl ((v, c) :: (prev, cp) :: rest) extra ?_ he htl hm
            intro u hu
            rw [keys, List.map_cons] at hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hPv
            · exact hk u hu
          · refine mem_keys_foldl_substAff1 tl ((prev, cp) :: rest) (addAff extra (0, [(v, c)])) hk ?_ htl hm
            intro u hu
            rcases mem_keys_addAff hu with h | h
            · exact he u h
            · simp only [keys, List.map_cons, List.map_nil, List.mem_singleton] at h
              subst h
              exact hPv
    | some r =>
      dsimp only
      refine mem_keys_foldl_substAff1 tl keptRev (addAff extra (scaleAff c r)) hk ?_ htl hm
      intro u hu
      rcases mem_keys_addAff hu with h | h
      · exact he u h
      · exact hm v r hv u (mem_keys_scaleAff h)

theorem mem_keys_substAff1 {m : Std.HashMap ℕ (Aff F)} {P : ℕ → Prop} {l : Aff F}
    (hl : ∀ v ∈ keys l.2, m[v]? = none → P v)
    (hm : ∀ (v : ℕ) (r : Aff F), m[v]? = some r → ∀ u ∈ keys r.2, P u) :
    ∀ u ∈ keys (substAff1 m l).2, P u := by
  unfold substAff1
  have ⟨hk, he⟩ := mem_keys_foldl_substAff1 l.2 [] (l.1, [])
    (fun _ h => by simp [keys] at h) (fun _ h => by simp [keys] at h) hl hm
  intro u hu
  rcases mem_keys_mergeTerms _ _ hu with h | h
  · rw [keys, List.map_reverse, List.mem_reverse] at h
    exact hk u h
  · exact he u h

private theorem fst_foldl_substAff1_eq_zero {m : Std.HashMap ℕ (Aff F)} (hz : ZeroConstMap m) :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Aff F),
      extra.1 = 0 → (lc.foldl (substAff1Step m) (keptRev, extra)).2.1 = 0
  | [], _, _, hex => hex
  | (v, c) :: tl, keptRev, extra, hex => by
    simp only [List.foldl_cons, substAff1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      split_ifs with hc
      · exact fst_foldl_substAff1_eq_zero hz tl keptRev extra hex
      · cases keptRev with
        | nil => exact fst_foldl_substAff1_eq_zero hz tl [(v, c)] extra hex
        | cons hd rest =>
          dsimp only
          split_ifs
          · exact fst_foldl_substAff1_eq_zero hz tl _ extra hex
          · exact fst_foldl_substAff1_eq_zero hz tl _ (addAff extra (0, [(v, c)]))
              (by simp [addAff, hex])
    | some r =>
      dsimp only
      exact fst_foldl_substAff1_eq_zero hz tl keptRev (addAff extra (scaleAff c r))
        (by simp [addAff, scaleAff, hex, hz v r hv])

theorem substAff1_fst_eq_zero {m : Std.HashMap ℕ (Aff F)} (hz : ZeroConstMap m)
    {l : Aff F} (hl : l.1 = 0) : (substAff1 m l).1 = 0 :=
  fst_foldl_substAff1_eq_zero hz l.2 [] (l.1, []) hl

/-- Bounded-depth resolution of an affine form through an acyclic map. -/
def resolveAff (m : Std.HashMap ℕ (Aff F)) : ℕ → Aff F → Aff F
  | 0, l => l
  | fuel + 1, l =>
    if l.2.any (fun (v, _) => m.contains v) then
      resolveAff m fuel (substAff1 m l)
    else l

theorem evalAff_resolveAff {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) :
    ∀ (fuel : ℕ) (l : Aff F), evalAff w (resolveAff m fuel l) = evalAff w l
  | 0, _ => rfl
  | fuel + 1, l => by
    unfold resolveAff
    split_ifs
    · rw [evalAff_resolveAff hm fuel, evalAff_substAff1 hm]
    · rfl

theorem affWF_resolveAff {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r) :
    ∀ (fuel : ℕ) {l : Aff F}, AffWF l → AffWF (resolveAff m fuel l)
  | 0, _, hl => hl
  | fuel + 1, l, hl => by
    unfold resolveAff
    split_ifs
    · exact affWF_resolveAff hwf fuel (affWF_substAff1 hwf l)
    · exact hl

theorem resolveAff_fst_eq_zero {m : Std.HashMap ℕ (Aff F)} (hz : ZeroConstMap m) :
    ∀ (fuel : ℕ) {l : Aff F}, l.1 = 0 → (resolveAff m fuel l).1 = 0
  | 0, _, hl => hl
  | fuel + 1, l, hl => by
    unfold resolveAff
    split_ifs
    · exact resolveAff_fst_eq_zero hz fuel (substAff1_fst_eq_zero hz hl)
    · exact hl

/-- Look up variable `v` in `m`, chasing up to `fuel` hops. -/
def resolveVar (m : Std.HashMap ℕ (Aff F)) (fuel : ℕ) (v : ℕ) : Aff F :=
  match m[v]? with
  | some r => resolveAff m fuel r
  | none => (0, [(v, 1)])

theorem evalAff_resolveVar {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) (fuel : ℕ) (v : ℕ) :
    evalAff w (resolveVar m fuel v) = w v := by
  unfold resolveVar
  cases hv : m[v]? with
  | none => simp [evalAff]
  | some r => rw [evalAff_resolveAff hm, ← hm v r hv]

theorem affWF_resolveVar {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r) (fuel : ℕ) (v : ℕ) :
    AffWF (resolveVar m fuel v) := by
  unfold resolveVar
  cases hv : m[v]? with
  | none => exact ⟨sorted_singleton v 1, nonzero_singleton one_ne_zero⟩
  | some r => exact affWF_resolveAff hwf fuel (hwf v r hv)

/-- One-hop lookup function backed by a resolved `Std.HashMap`. -/
def lookupMap (m : Std.HashMap ℕ (Aff F)) (v : ℕ) : Aff F :=
  match m[v]? with
  | some r => r
  | none => (0, [(v, 1)])

theorem evalAff_lookupMap {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) (v : ℕ) : evalAff w (lookupMap m v) = w v := by
  unfold lookupMap
  cases hv : m[v]? with
  | none => simp [evalAff]
  | some r => exact (hm v r hv).symm

/-- Homogeneous one-hop substitution for zero-constant R1CS linear combinations. -/
def substLC1 (m : Std.HashMap ℕ (Aff F)) (lc : List (ℕ × F)) : List (ℕ × F) :=
  (substAff1 m (0, lc)).2

/-- Homogeneous bounded-depth resolution for zero-constant R1CS linear combinations. -/
def resolveLC (m : Std.HashMap ℕ (Aff F)) (fuel : ℕ) (lc : List (ℕ × F)) : List (ℕ × F) :=
  (resolveAff m fuel (0, lc)).2

theorem evalTerms_substLC1 {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) (hz : ZeroConstMap m) (lc : List (ℕ × F)) :
    evalTerms w (substLC1 m lc) = evalTerms w lc := by
  have h := evalAff_substAff1 hm (0, lc)
  have h0 := substAff1_fst_eq_zero hz (l := (0, lc)) rfl
  simp only [evalAff, h0, zero_add] at h
  exact h

theorem evalTerms_resolveLC {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (hm : RespectsMap w m) (hz : ZeroConstMap m) (fuel : ℕ) (lc : List (ℕ × F)) :
    evalTerms w (resolveLC m fuel lc) = evalTerms w lc := by
  have h := evalAff_resolveAff hm fuel (0, lc)
  have h0 := resolveAff_fst_eq_zero hz fuel (l := (0, lc)) rfl
  simp only [evalAff, h0, zero_add] at h
  exact h

theorem termsWF_substLC1 {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r) (lc : List (ℕ × F)) :
    TermsWF (substLC1 m lc) :=
  affWF_substAff1 hwf (0, lc)

theorem termsWF_resolveLC {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r)
    (fuel : ℕ) {lc : List (ℕ × F)} (h : TermsWF lc) :
    TermsWF (resolveLC m fuel lc) :=
  affWF_resolveAff hwf fuel h

/-! ## Pivot selection and solving linear equations -/

/-- Compare two candidate pivots by `(quadOcc, totOcc)` (minimized), tie-breaking by larger index. -/
def betterPivot (score : ℕ → ℕ × ℕ) (x y : ℕ) : Bool :=
  let (qx, tx) := score x
  let (qy, ty) := score y
  qx < qy || (qx == qy && (tx < ty || (tx == ty && y < x)))

/-- Pick the best non-forbidden pivot in `lc` according to `score`, preserving the order of the
remaining terms (`others.Sublist lc`). With constant `score`, picks the last (largest-index)
non-forbidden variable on a sorted list. -/
def pickPivot (fb : ℕ → Bool) (score : ℕ → ℕ × ℕ) :
    List (ℕ × F) → Option (ℕ × F × List (ℕ × F))
  | [] => none
  | (i, c) :: rest =>
    match pickPivot fb score rest with
    | none => if fb i = false then some (i, c, rest) else none
    | some (x, cx, others) =>
      if !fb i && betterPivot score i x then
        some (i, c, rest)
      else
        some (x, cx, (i, c) :: others)

omit [FiniteField F] in
theorem pickPivot_spec (fb : ℕ → Bool) (score : ℕ → ℕ × ℕ) :
    ∀ {lc : List (ℕ × F)} {x : ℕ} {cx : F} {others : List (ℕ × F)},
      pickPivot fb score lc = some (x, cx, others) →
        fb x = false ∧ others.Sublist lc ∧ lc.Perm ((x, cx) :: others)
  | [], _, _, _, h => by simp [pickPivot] at h
  | (i, c) :: rest, x, cx, others, h => by
    simp only [pickPivot] at h
    cases hp : pickPivot fb score rest with
    | none =>
      rw [hp] at h
      dsimp only at h
      split_ifs at h with hi
      · injection h with h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hi, List.Sublist.cons _ (List.Sublist.refl _), List.Perm.refl _⟩
    | some p =>
      obtain ⟨y, cy, ys⟩ := p
      obtain ⟨hy, hsub, hperm⟩ := pickPivot_spec fb score hp
      rw [hp] at h
      dsimp only at h
      split_ifs at h with hbetter
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbetter
        injection h with h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hbetter.1, List.Sublist.cons _ (List.Sublist.refl _), List.Perm.refl _⟩
      · injection h with h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hy, hsub.cons_cons _, (hperm.cons _).trans (List.Perm.swap _ _ _)⟩

/-- Solve `k + Σ cᵢ·w(i) = 0` for a non-forbidden pivot `x` in `lc`, returning
`x ↦ (-(k / cx), scaleTerms (-(1 / cx)) others)`. -/
def solvePivot (fb : ℕ → Bool) (score : ℕ → ℕ × ℕ) (k : F) (lc : List (ℕ × F)) :
    Option (ℕ × Aff F) :=
  match pickPivot fb score lc with
  | some (x, cx, others) => some (x, (-(k / cx), scaleTerms (-(1 / cx)) others))
  | none => none

theorem solvePivot_spec {fb inMap : ℕ → Bool} {score : ℕ → ℕ × ℕ}
    {k : F} {lc : List (ℕ × F)} {x : ℕ} {r : Aff F}
    (hlc : TermsWF lc)
    (hall : ∀ i ∈ keys lc, inMap i = false)
    (h : solvePivot fb score k lc = some (x, r)) :
    fb x = false ∧ inMap x = false ∧ x ∉ keys r.2 ∧
    (∀ v ∈ keys r.2, inMap v = false) ∧ AffWF r ∧ (k = 0 → r.1 = 0) ∧
    (∀ w : ℕ → F, k + evalTerms w lc = 0 ↔ w x = evalAff w r) := by
  unfold solvePivot at h
  cases hp : pickPivot fb score lc with
  | none => rw [hp] at h; cases h
  | some p =>
    obtain ⟨y, cy, others⟩ := p
    rw [hp] at h
    injection h with h
    injection h with hx hr
    subst hx; subst hr
    obtain ⟨hfb, hsub, hperm⟩ := pickPivot_spec fb score hp
    have hnodup : (keys ((y, cy) :: others)).Nodup :=
      (hperm.map _).nodup_iff.mp hlc.1.nodup
    have hy_others : y ∉ keys others := by
      simp only [keys, List.map_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hmem_y : (y, cy) ∈ lc := hperm.mem_iff.mpr (List.mem_cons_self ..)
    have hcy : cy ≠ 0 := hlc.2 y cy hmem_y
    have hin_y : inMap y = false := hall y (mem_keys.mpr ⟨cy, hmem_y⟩)
    have hwf_others : TermsWF others :=
      ⟨hlc.1.sublist (hsub.map _), fun i c hi => hlc.2 i c (hsub.subset hi)⟩
    refine ⟨hfb, hin_y, ?_, ?_, termsWF_scaleTerms _ hwf_others, ?_, ?_⟩
    · intro hy
      exact hy_others (keys_scaleTerms_subset _ others hy)
    · intro v hv
      have hv' := keys_scaleTerms_subset _ others hv
      obtain ⟨c, hvc⟩ := mem_keys.mp hv'
      exact hall v (mem_keys.mpr ⟨c, hsub.subset hvc⟩)
    · intro hk0
      simp [hk0]
    · intro w
      simp only [evalAff, evalTerms_scaleTerms]
      have hsum : evalTerms w lc = cy * w y + evalTerms w others := by
        rw [evalTerms_perm w hperm, evalTerms_cons]
      rw [hsum]
      constructor
      · intro heq
        linear_combination cy⁻¹ * heq - (w y) * (mul_inv_cancel₀ hcy)
      · intro heq
        rw [heq]
        linear_combination -(k + evalTerms w others) * (mul_inv_cancel₀ hcy)

/-! ## Acyclic elimination steps, witness extension, and single-sweep resolution -/

/-- Acyclic elimination list (newest-first): each eliminated variable `x` was not eliminated
earlier, and its RHS `r` mentions neither `x` nor any variable eliminated earlier. -/
def Acyclic : List (ℕ × Aff F) → Prop
  | [] => True
  | (x, r) :: rest =>
    Acyclic rest ∧
    (∀ y ry, (y, ry) ∈ rest → y ≠ x) ∧
    (∀ v ∈ keys r.2, v ≠ x ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ v)

/-- Recompute eliminated variables in reverse order of elimination (newest-first). -/
def extendAcyclic (w : ℕ → F) : List (ℕ × Aff F) → (ℕ → F)
  | [] => w
  | (x, r) :: rest => extendAcyclic (fun i => if i = x then evalAff w r else w i) rest

theorem extendAcyclic_of_not_mem (w : ℕ → F) :
    ∀ (steps : List (ℕ × Aff F)) {v : ℕ},
      (∀ y ry, (y, ry) ∈ steps → y ≠ v) → extendAcyclic w steps v = w v
  | [], _, _ => rfl
  | (x, r) :: rest, v, hv => by
    have hxv : x ≠ v := hv x r (List.mem_cons_self ..)
    have hrest : ∀ y ry, (y, ry) ∈ rest → y ≠ v :=
      fun y ry hy => hv y ry (List.mem_cons_of_mem _ hy)
    rw [extendAcyclic, extendAcyclic_of_not_mem _ rest hrest]
    simp [hxv.symm]

theorem respects_extendAcyclic :
    ∀ {steps : List (ℕ × Aff F)}, Acyclic steps → ∀ (w : ℕ → F) x r,
      (x, r) ∈ steps → extendAcyclic w steps x = evalAff (extendAcyclic w steps) r
  | [], _, _, _, _, h => by simp at h
  | (x, r) :: rest, ⟨hacyc, hx_rest, hr_free⟩, w, y, ry, hy => by
    rcases List.mem_cons.mp hy with heq | hmem
    · injection heq with hxy hry
      subst y; subst ry
      rw [extendAcyclic]
      have hget : extendAcyclic (fun i => if i = x then evalAff w r else w i) rest x = evalAff w r := by
        rw [extendAcyclic_of_not_mem _ rest hx_rest]
        simp
      have heval : evalAff (extendAcyclic (fun i => if i = x then evalAff w r else w i) rest) r = evalAff w r := by
        apply evalAff_congr
        intro v hv
        obtain ⟨hvx, hvrest⟩ := hr_free v hv
        rw [extendAcyclic_of_not_mem _ rest hvrest]
        simp [hvx]
      rw [hget, heval]
    · rw [extendAcyclic]
      exact respects_extendAcyclic hacyc _ y ry hmem

/-- Single linear reverse sweep resolving all substitution chains into a non-overlapping map. -/
def resolveAllAux (acc : Std.HashMap ℕ (Aff F)) :
    List (ℕ × Aff F) → Std.HashMap ℕ (Aff F)
  | [] => acc
  | (x, r) :: rest => resolveAllAux (acc.insert x (substAff1 acc r)) rest

/-- Resolve all substitutions in an acyclic elimination list into a non-overlapping `Std.HashMap`. -/
def resolveAll (steps : List (ℕ × Aff F)) : Std.HashMap ℕ (Aff F) :=
  resolveAllAux ∅ steps

private theorem resolveAllAux_spec :
    ∀ (tail : List (ℕ × Aff F)) (acc : Std.HashMap ℕ (Aff F)),
      Acyclic tail →
      (∀ (y : ℕ) (ry : Aff F), (y, ry) ∈ tail → acc[y]? = none) →
      (∀ (z : ℕ) (rz : Aff F), acc[z]? = some rz →
        ∀ v ∈ keys rz.2, acc[v]? = none ∧ ∀ (y : ℕ) (ry : Aff F), (y, ry) ∈ tail → y ≠ v) →
      let res := resolveAllAux acc tail
      (∀ (y : ℕ) (ry : Aff F), (y, ry) ∈ tail → res[y]?.isSome) ∧
      (∀ (z : ℕ), acc[z]?.isSome → res[z]?.isSome) ∧
      (∀ (u : ℕ), acc[u]? = none → (∀ (y : ℕ) (ry : Aff F), (y, ry) ∈ tail → y ≠ u) → res[u]? = none) ∧
      (∀ (z : ℕ) (rz : Aff F), res[z]? = some rz → ∀ v ∈ keys rz.2, res[v]? = none)
  | [], acc, _, _, hfree => by
    refine ⟨fun _ _ h => by simp at h, fun _ h => h, fun _ h _ => h,
      fun z rz hz v hv => (hfree z rz hz v hv).1⟩
  | (x, r) :: rest, acc, ⟨hacyc, hx_rest, hr_free⟩, hdisj, hfree => by
    set r' := substAff1 acc r
    set acc' := acc.insert x r'
    have hdisj' : ∀ y ry, (y, ry) ∈ rest → acc'[y]? = none := by
      intro y ry hy
      have hyx : (x == y) = false := beq_false_of_ne (hx_rest y ry hy).symm
      rw [Std.HashMap.getElem?_insert, hyx]
      exact hdisj y ry (List.mem_cons_of_mem _ hy)
    have hr'_free : ∀ v ∈ keys r'.2, acc'[v]? = none ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ v := by
      intro v hv
      have hprop : acc[v]? = none ∧ v ≠ x ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ v := by
        refine mem_keys_substAff1 (m := acc) (l := r)
          (P := fun u => acc[u]? = none ∧ u ≠ x ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ u) ?_ ?_ v hv
        · intro w hw hwn
          obtain ⟨hwx, hwrest⟩ := hr_free w hw
          exact ⟨hwn, hwx, hwrest⟩
        · intro z rz hz w hw
          obtain ⟨hwn, hwtail⟩ := hfree z rz hz w hw
          exact ⟨hwn, (hwtail x r (List.mem_cons_self ..)).symm,
            fun y ry hy => hwtail y ry (List.mem_cons_of_mem _ hy)⟩
      have hvx : (x == v) = false := beq_false_of_ne hprop.2.1.symm
      refine ⟨?_, hprop.2.2⟩
      rw [Std.HashMap.getElem?_insert, hvx]
      exact hprop.1
    have hfree' : ∀ (z : ℕ) (rz : Aff F), acc'[z]? = some rz →
        ∀ v ∈ keys rz.2, acc'[v]? = none ∧ ∀ (y : ℕ) (ry : Aff F), (y, ry) ∈ rest → y ≠ v := by
      intro z rz hz v hv
      rw [Std.HashMap.getElem?_insert] at hz
      by_cases hxz : x = z
      · subst hxz
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        exact hr'_free v hv
      · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
        obtain ⟨hvn, hvtail⟩ := hfree z rz hz v hv
        have hxv : (x == v) = false := beq_false_of_ne (hvtail x r (List.mem_cons_self ..))
        refine ⟨?_, fun y ry hy => hvtail y ry (List.mem_cons_of_mem _ hy)⟩
        rw [Std.HashMap.getElem?_insert, hxv]
        exact hvn
    obtain ⟨hmem_rest, hdom_acc', hnone_res, hres_free⟩ :=
      resolveAllAux_spec rest acc' hacyc hdisj' hfree'
    refine ⟨?_, ?_, ?_, hres_free⟩
    · intro y ry hy
      rcases List.mem_cons.mp hy with heq | hmem
      · injection heq with hxy _; subst hxy
        apply hdom_acc'
        simp [acc']
      · exact hmem_rest y ry hmem
    · intro z hz
      apply hdom_acc'
      rw [Std.HashMap.getElem?_insert]
      by_cases hxz : x = z
      · subst hxz; simp
      · simp [beq_false_of_ne hxz, hz]
    · intro u hu hnot
      apply hnone_res u
      · have hxu : (x == u) = false := beq_false_of_ne (hnot x r (List.mem_cons_self ..))
        rw [Std.HashMap.getElem?_insert, hxu]
        exact hu
      · exact fun y ry hy => hnot y ry (List.mem_cons_of_mem _ hy)

private theorem respects_resolveAllAux {w : ℕ → F} :
    ∀ (tail : List (ℕ × Aff F)) (acc : Std.HashMap ℕ (Aff F)),
      RespectsMap w acc →
      (∀ x r, (x, r) ∈ tail → w x = evalAff w r) →
      RespectsMap w (resolveAllAux acc tail)
  | [], acc, hacc, _ => hacc
  | (x, r) :: rest, acc, hacc, htail => by
    apply respects_resolveAllAux rest _ _ (fun y ry hy => htail y ry (List.mem_cons_of_mem _ hy))
    intro z rz hz
    rw [Std.HashMap.getElem?_insert] at hz
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      rw [evalAff_substAff1 hacc]
      exact htail x r (List.mem_cons_self ..)
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
      exact hacc z rz hz

theorem respects_resolveAll {w : ℕ → F} {steps : List (ℕ × Aff F)}
    (h : ∀ x r, (x, r) ∈ steps → w x = evalAff w r) :
    RespectsMap w (resolveAll steps) :=
  respects_resolveAllAux steps ∅ (fun _ _ hx => by simp at hx) h

private theorem zeroConst_resolveAllAux :
    ∀ (tail : List (ℕ × Aff F)) (acc : Std.HashMap ℕ (Aff F)),
      ZeroConstMap acc →
      (∀ x r, (x, r) ∈ tail → r.1 = 0) →
      ZeroConstMap (resolveAllAux acc tail)
  | [], acc, hacc, _ => hacc
  | (x, r) :: rest, acc, hacc, htail => by
    apply zeroConst_resolveAllAux rest _ _ (fun y ry hy => htail y ry (List.mem_cons_of_mem _ hy))
    intro z rz hz
    rw [Std.HashMap.getElem?_insert] at hz
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      exact substAff1_fst_eq_zero hacc (htail x r (List.mem_cons_self ..))
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
      exact hacc z rz hz

theorem zeroConst_resolveAll {steps : List (ℕ × Aff F)}
    (h : ∀ x r, (x, r) ∈ steps → r.1 = 0) :
    ZeroConstMap (resolveAll steps) :=
  zeroConst_resolveAllAux steps ∅ (fun _ _ hx => by simp at hx) h

theorem resolveAll_mem_isSome {steps : List (ℕ × Aff F)} (hacyc : Acyclic steps)
    {x : ℕ} {r : Aff F} (hx : (x, r) ∈ steps) : (resolveAll steps)[x]?.isSome :=
  (resolveAllAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).1 x r hx

theorem resolveAll_not_mem {steps : List (ℕ × Aff F)} (hacyc : Acyclic steps)
    {u : ℕ} (hu : ∀ y ry, (y, ry) ∈ steps → y ≠ u) : (resolveAll steps)[u]? = none :=
  (resolveAllAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).2.2.1 u (by simp) hu

theorem resolveAll_keys_not_mem {steps : List (ℕ × Aff F)} (hacyc : Acyclic steps)
    {z : ℕ} {rz : Aff F} (hz : (resolveAll steps)[z]? = some rz)
    {v : ℕ} (hv : v ∈ keys rz.2) : ∀ y ry, (y, ry) ∈ steps → y ≠ v := by
  have hnone := (resolveAllAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).2.2.2 z rz hz v hv
  intro y ry hy heq
  subst heq
  have his := resolveAll_mem_isSome hacyc hy
  rw [resolveAll, hnone] at his
  exact Bool.noConfusion his

theorem keys_lookupMap_resolveAll_not_mem {steps : List (ℕ × Aff F)} (hacyc : Acyclic steps)
    (v : ℕ) {u : ℕ} (hu : u ∈ keys (lookupMap (resolveAll steps) v).2) :
    ∀ y ry, (y, ry) ∈ steps → y ≠ u := by
  unfold lookupMap at hu
  cases hv : (resolveAll steps)[v]? with
  | none =>
    rw [hv] at hu
    simp only [keys, List.map_cons, List.map_nil, List.mem_singleton] at hu
    subst hu
    intro y ry hy heq
    subst heq
    have his := resolveAll_mem_isSome hacyc hy
    simp [hv] at his
  | some r =>
    rw [hv] at hu
    exact resolveAll_keys_not_mem hacyc hv hu

theorem substLC1_resolveAll_not_mem {steps : List (ℕ × Aff F)} (hacyc : Acyclic steps)
    (lc : List (ℕ × F)) {u : ℕ} (hu : u ∈ keys (substLC1 (resolveAll steps) lc)) :
    ∀ y ry, (y, ry) ∈ steps → y ≠ u := by
  refine mem_keys_substAff1 (m := resolveAll steps) (l := (0, lc))
    (P := fun s => ∀ y ry, (y, ry) ∈ steps → y ≠ s) ?_ ?_ u hu
  · intro i _ hnone y ry hy heq
    subst heq
    have his := resolveAll_mem_isSome hacyc hy
    rw [hnone] at his
    exact Bool.noConfusion his
  · intro z rz hz s hs
    exact resolveAll_keys_not_mem hacyc hz hs

/-! ## Shared round-state invariant for the substitution map and step list -/

/-- Invariant tying a forward-pass substitution map `map` to its newest-first step list `steps`. -/
structure ElimInv (fb : ℕ → Bool) (map : Std.HashMap ℕ (Aff F))
    (steps : List (ℕ × Aff F)) : Prop where
  acyclic : Acyclic steps
  mapWF : ∀ (x : ℕ) (r : Aff F), map[x]? = some r → AffWF r
  mapSync : ∀ (x : ℕ) (r : Aff F), map[x]? = some r → (x, r) ∈ steps
  mapDom : ∀ x, map.contains x = true ↔ ∃ r, (x, r) ∈ steps
  forbidden : ∀ x r, (x, r) ∈ steps → fb x = false

theorem elimInv_empty (fb : ℕ → Bool) : ElimInv fb (∅ : Std.HashMap ℕ (Aff F)) [] where
  acyclic := trivial
  mapWF := fun _ _ h => by simp at h
  mapSync := fun _ _ h => by simp at h
  mapDom := fun _ => by simp
  forbidden := fun _ _ h => by simp at h

theorem ElimInv.respectsMap {fb : ℕ → Bool} {map : Std.HashMap ℕ (Aff F)}
    {steps : List (ℕ × Aff F)} (hinv : ElimInv fb map steps) {w : ℕ → F}
    (hsteps : ∀ x r, (x, r) ∈ steps → w x = evalAff w r) :
    RespectsMap w map :=
  fun x r hx => hsteps x r (hinv.mapSync x r hx)

theorem ElimInv.insert {fb : ℕ → Bool} {map : Std.HashMap ℕ (Aff F)}
    {steps : List (ℕ × Aff F)} (hinv : ElimInv fb map steps)
    {x : ℕ} {r : Aff F}
    (hfx : fb x = false)
    (hinx : map.contains x = false)
    (hxr : x ∉ keys r.2)
    (hr_not_in : ∀ v ∈ keys r.2, map.contains v = false)
    (hrWF : AffWF r) :
    ElimInv fb (map.insert x r) ((x, r) :: steps) := by
  have hx_not_steps : ∀ y ry, (y, ry) ∈ steps → y ≠ x := by
    intro y ry hy heq
    subst heq
    have hc := (hinv.mapDom y).mpr ⟨ry, hy⟩
    rw [hc] at hinx
    exact Bool.noConfusion hinx
  have hr_not_steps : ∀ v ∈ keys r.2, v ≠ x ∧ ∀ y ry, (y, ry) ∈ steps → y ≠ v := by
    intro v hv
    refine ⟨fun heq => hxr (heq ▸ hv), fun y ry hy heq => ?_⟩
    subst heq
    have hc := (hinv.mapDom y).mpr ⟨ry, hy⟩
    rw [hr_not_in y hv] at hc
    exact Bool.noConfusion hc
  refine ⟨⟨hinv.acyclic, hx_not_steps, hr_not_steps⟩, ?_, ?_, ?_, ?_⟩
  · intro z rz hz
    rw [Std.HashMap.getElem?_insert] at hz
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      exact hrWF
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
      exact hinv.mapWF z rz hz
  · intro z rz hz
    rw [Std.HashMap.getElem?_insert] at hz
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      exact List.mem_cons_self ..
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
      exact List.mem_cons_of_mem _ (hinv.mapSync z rz hz)
  · intro z
    rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.getElem?_insert]
    by_cases hxz : x = z
    · subst hxz; simp
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte,
        ← Std.HashMap.contains_eq_isSome_getElem?, hinv.mapDom]
      constructor
      · rintro ⟨rz, hrz⟩; exact ⟨rz, List.mem_cons_of_mem _ hrz⟩
      · rintro ⟨rz, hrz⟩
        rcases List.mem_cons.mp hrz with heq | hmem
        · injection heq with hzx _; exact absurd hzx.symm hxz
        · exact ⟨rz, hmem⟩
  · intro z rz hz
    rcases List.mem_cons.mp hz with heq | hmem
    · injection heq with hzx _; subst hzx; exact hfx
    · exact hinv.forbidden z rz hmem

theorem ElimInv.extend_agree {fb : ℕ → Bool} {map : Std.HashMap ℕ (Aff F)}
    {steps : List (ℕ × Aff F)} (hinv : ElimInv fb map steps) (w : ℕ → F)
    {p : ℕ} (hp : fb p = true) :
    extendAcyclic w steps p = w p := by
  apply extendAcyclic_of_not_mem
  intro y ry hy heq
  subst heq
  have hf := hinv.forbidden y ry hy
  rw [hp] at hf
  exact Bool.noConfusion hf

end Clean.LinearElim
