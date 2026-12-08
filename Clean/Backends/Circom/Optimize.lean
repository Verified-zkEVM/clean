/-
Certified R1CS Constraint Optimization (`--O0` / `--O1` / `--O2`)

Implements Circom `--O2`-level sparse linear elimination over Clean's exported R1CS
constraints and certifies every pass against `Equisat (fun s => s ≤ nPub)`:

* `.O0`: identity (keeps the symbolically absorbed, deduplicated constraints from lowering).
* `.O1`: multi-round constant folding and 1- and 2-variable affine linear substitution (`x = 0`,
  `x = k`, `cx·x + cy·y + c = 0`) over non-public signals (`s > nOutputs + nPubInputs`),
  tautology dropping, contradiction preservation (`iden3/circom#425`), and O(M) dedup.
* `.O2`: multi-round Markowitz-guided sparse linear Gaussian elimination over non-public
  signals (`s > nOutputs + nPubInputs`) with O(M) length-bucketed scheduling, fill-in
  control, quadratic→linear cascading, contradiction preservation, and O(M) dedup.

Every optimization level is proved to preserve `Equisat (fun s => s ≤ nPub) cs cs'`:
honest witnesses of the original constraints satisfy the optimized constraints verbatim,
and any witness of the optimized constraints extends (agreeing on all public signals
`0 .. nPub`) to a witness of the original constraints.
-/
module

public import Clean.Backends.Circom.R1CSSemantics
public import Std.Data.HashMap
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Backends.Circom

variable {F : Type} [FiniteField F]

/-! ## Optimization levels -/

/-- R1CS constraint optimization level, mirroring Circom's `--O0` / `--O1` / `--O2`. -/
inductive OptLevel where
  | O0
  | O1
  | O2
  deriving Repr, DecidableEq, Inhabited

/-! ## Well-formed sorted linear combinations -/

/-- Strictly ascending signal indices (which implies `Nodup`). -/
def SortedLC (lc : LinComb F) : Prop := (lc.map (·.1)).Pairwise (· < ·)

/-- Every coefficient in `lc` is nonzero. -/
def NonzeroLC (lc : LinComb F) : Prop := ∀ i c, (i, c) ∈ lc → c ≠ 0

/-- Canonical linear combination: strictly ascending signals and nonzero coefficients. -/
def LCWF (lc : LinComb F) : Prop := SortedLC lc ∧ NonzeroLC lc

omit [FiniteField F] in
theorem SortedLC.nodup {lc : LinComb F} (h : SortedLC lc) : (lc.map (·.1)).Nodup :=
  h.imp fun hlt => Nat.ne_of_lt hlt

omit [FiniteField F] in
theorem sortedLC_nil : SortedLC ([] : LinComb F) := List.Pairwise.nil

omit [FiniteField F] in
theorem sortedLC_singleton (i : ℕ) (c : F) : SortedLC [(i, c)] := List.pairwise_singleton _ _

theorem nonzeroLC_nil : NonzeroLC ([] : LinComb F) := fun _ _ h => by simp at h

theorem nonzeroLC_singleton {i : ℕ} {c : F} (hc : c ≠ 0) : NonzeroLC [(i, c)] := by
  intro j d h
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  rw [h.2]
  exact hc

/-- Sorted merge of two linear combinations in O(|a| + |b|), combining like signals and
dropping zero sums. -/
def mergeLC : LinComb F → LinComb F → LinComb F
  | [], bs => bs
  | as, [] => as
  | (ia, ca) :: as, (ib, cb) :: bs =>
    if ia < ib then (ia, ca) :: mergeLC as ((ib, cb) :: bs)
    else if ib < ia then (ib, cb) :: mergeLC ((ia, ca) :: as) bs
    else if ca + cb = 0 then mergeLC as bs
    else (ia, ca + cb) :: mergeLC as bs

theorem evalLC_mergeLC (w : ℕ → F) :
    ∀ (a b : LinComb F), evalLC w (mergeLC a b) = evalLC w a + evalLC w b
  | [], bs => by simp [mergeLC]
  | a :: as, [] => by simp [mergeLC]
  | (ia, ca) :: as, (ib, cb) :: bs => by
    unfold mergeLC
    split_ifs with h1 h2 h3
    · rw [evalLC_cons, evalLC_mergeLC w as ((ib, cb) :: bs), evalLC_cons, evalLC_cons]
      ring
    · rw [evalLC_cons, evalLC_mergeLC w ((ia, ca) :: as) bs, evalLC_cons, evalLC_cons]
      ring
    · have hi : ia = ib := by omega
      subst hi
      rw [evalLC_mergeLC w as bs, evalLC_cons, evalLC_cons]
      linear_combination -(w ia) * h3
    · have hi : ia = ib := by omega
      subst hi
      rw [evalLC_cons, evalLC_mergeLC w as bs, evalLC_cons, evalLC_cons]
      ring

theorem mem_mergeLC_sig :
    ∀ (a b : LinComb F) {i : ℕ},
      i ∈ (mergeLC a b).map (·.1) → i ∈ a.map (·.1) ∨ i ∈ b.map (·.1)
  | [], bs, _, hi => .inr (by unfold mergeLC at hi; exact hi)
  | a :: as, [], _, hi => .inl (by unfold mergeLC at hi; exact hi)
  | (ia, ca) :: as, (ib, cb) :: bs, i, hi => by
    unfold mergeLC at hi
    split_ifs at hi with h1 h2 h3
    · simp only [List.map_cons, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact .inl (by simp)
      · rcases mem_mergeLC_sig as ((ib, cb) :: bs) hi with h | h
        · exact .inl (by simp [h])
        · exact .inr h
    · simp only [List.map_cons, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact .inr (by simp)
      · rcases mem_mergeLC_sig ((ia, ca) :: as) bs hi with h | h
        · exact .inl h
        · exact .inr (by simp [h])
    · rcases mem_mergeLC_sig as bs hi with h | h
      · exact .inl (by simp [h])
      · exact .inr (by simp [h])
    · simp only [List.map_cons, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact .inl (by simp)
      · rcases mem_mergeLC_sig as bs hi with h | h
        · exact .inl (by simp [h])
        · exact .inr (by simp [h])

theorem sortedLC_mergeLC :
    ∀ {a b : LinComb F}, SortedLC a → SortedLC b → SortedLC (mergeLC a b)
  | [], bs, _, hb => by unfold mergeLC; exact hb
  | a :: as, [], ha, _ => by unfold mergeLC; exact ha
  | (ia, ca) :: as, (ib, cb) :: bs, ha, hb => by
    simp only [SortedLC, List.map_cons, List.pairwise_cons] at ha hb
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    unfold mergeLC
    split_ifs with h1 h2 h3
    · simp only [SortedLC, List.map_cons, List.pairwise_cons]
      refine ⟨fun j hj => ?_, sortedLC_mergeLC ha2 (List.pairwise_cons.mpr ⟨hb1, hb2⟩)⟩
      rcases mem_mergeLC_sig as ((ib, cb) :: bs) hj with h | h
      · exact ha1 j h
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact h1
        · exact Nat.lt_trans h1 (hb1 j h)
    · simp only [SortedLC, List.map_cons, List.pairwise_cons]
      refine ⟨fun j hj => ?_, sortedLC_mergeLC (List.pairwise_cons.mpr ⟨ha1, ha2⟩) hb2⟩
      rcases mem_mergeLC_sig ((ia, ca) :: as) bs hj with h | h
      · simp only [List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · exact h2
        · exact Nat.lt_trans h2 (ha1 j h)
      · exact hb1 j h
    · exact sortedLC_mergeLC ha2 hb2
    · have hi : ia = ib := by omega
      subst hi
      simp only [SortedLC, List.map_cons, List.pairwise_cons]
      refine ⟨fun j hj => ?_, sortedLC_mergeLC ha2 hb2⟩
      rcases mem_mergeLC_sig as bs hj with h | h
      · exact ha1 j h
      · exact hb1 j h

theorem nonzeroLC_mergeLC :
    ∀ {a b : LinComb F}, NonzeroLC a → NonzeroLC b → NonzeroLC (mergeLC a b)
  | [], bs, _, hb => by unfold mergeLC; exact hb
  | a :: as, [], ha, _ => by unfold mergeLC; exact ha
  | (ia, ca) :: as, (ib, cb) :: bs, ha, hb => by
    have ha' : NonzeroLC as := fun j d h => ha j d (List.mem_cons_of_mem _ h)
    have hb' : NonzeroLC bs := fun j d h => hb j d (List.mem_cons_of_mem _ h)
    unfold mergeLC
    split_ifs with h1 h2 h3
    · intro j d h
      rcases List.mem_cons.mp h with h | h
      · injection h with _ hcd; rw [hcd]; exact ha ia ca (List.mem_cons_self ..)
      · exact nonzeroLC_mergeLC ha' hb j d h
    · intro j d h
      rcases List.mem_cons.mp h with h | h
      · injection h with _ hcd; rw [hcd]; exact hb ib cb (List.mem_cons_self ..)
      · exact nonzeroLC_mergeLC ha hb' j d h
    · exact nonzeroLC_mergeLC ha' hb'
    · intro j d h
      rcases List.mem_cons.mp h with h | h
      · injection h with _ hcd; rw [hcd]; exact h3
      · exact nonzeroLC_mergeLC ha' hb' j d h

theorem lcWF_mergeLC {a b : LinComb F} (ha : LCWF a) (hb : LCWF b) : LCWF (mergeLC a b) :=
  ⟨sortedLC_mergeLC ha.1 hb.1, nonzeroLC_mergeLC ha.2 hb.2⟩

/-- Scale a linear combination by `k`, returning `[]` when `k = 0`. -/
def scaleLC (k : F) (lc : LinComb F) : LinComb F :=
  if k = 0 then [] else lc.map fun (i, c) => (i, k * c)

theorem evalLC_scaleLC (w : ℕ → F) (k : F) (lc : LinComb F) :
    evalLC w (scaleLC k lc) = k * evalLC w lc := by
  unfold scaleLC
  split_ifs with hk
  · simp [hk]
  · induction lc with
    | nil => simp
    | cons hd tl ih =>
      obtain ⟨i, c⟩ := hd
      simp only [List.map_cons, evalLC_cons, ih]
      ring

theorem mem_scaleLC_sig (k : F) (lc : LinComb F) {i : ℕ}
    (hi : i ∈ (scaleLC k lc).map (·.1)) : i ∈ lc.map (·.1) := by
  unfold scaleLC at hi
  split_ifs at hi with hk
  · simp at hi
  · simp only [List.map_map] at hi
    exact hi

theorem lcWF_scaleLC (k : F) {lc : LinComb F} (h : LCWF lc) : LCWF (scaleLC k lc) := by
  unfold scaleLC
  split_ifs with hk
  · exact ⟨sortedLC_nil, nonzeroLC_nil⟩
  · refine ⟨?_, ?_⟩
    · simp only [SortedLC, List.map_map]
      exact h.1
    · intro j d hj
      simp only [List.mem_map] at hj
      obtain ⟨⟨i, c⟩, hic, heq⟩ := hj
      injection heq with _ hcd
      rw [← hcd]
      exact mul_ne_zero hk (h.2 i c hic)

/-! ## HashMap-backed linear substitution and row normalization -/

/-- `w` respects a substitution map `m` if `w x = evalLC w r` for every `x ↦ r`. -/
def RespectsMap (w : ℕ → F) (m : Std.HashMap ℕ (LinComb F)) : Prop :=
  ∀ (x : ℕ) (r : LinComb F), m[x]? = some r → w x = evalLC w r

/-- Strictly descending signal indices (used for O(1) reverse accumulation of untouched terms). -/
def RevSortedLC (lc : LinComb F) : Prop := (lc.map (·.1)).Pairwise (· > ·)

omit [FiniteField F] in
theorem sortedLC_reverse_of_revSortedLC {lc : LinComb F} (h : RevSortedLC lc) :
    SortedLC lc.reverse := by
  simp only [SortedLC, List.map_reverse, List.pairwise_reverse]
  exact h

theorem nonzeroLC_reverse {lc : LinComb F} (h : NonzeroLC lc) : NonzeroLC lc.reverse := by
  intro i c hic
  exact h i c (List.mem_reverse.mp hic)

theorem evalLC_reverse (w : ℕ → F) (lc : LinComb F) : evalLC w lc.reverse = evalLC w lc := by
  induction lc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨i, c⟩
    rw [List.reverse_cons, evalLC_append, ih, evalLC_cons, evalLC_cons, evalLC_nil]
    ring

/-- Single step of `substLC1`: collects strictly ascending untouched nonzero terms in reverse
into `keptRev` in O(1) each, and merges substituted RHSs (plus any out-of-order untouched
terms on non-canonical inputs) into `extra`. -/
def substLC1Step (m : Std.HashMap ℕ (LinComb F))
    (acc : LinComb F × LinComb F) (term : ℕ × F) : LinComb F × LinComb F :=
  let (keptRev, extra) := acc
  let (i, c) := term
  match m[i]? with
  | some r => (keptRev, mergeLC extra (scaleLC c r))
  | none =>
    if c = 0 then (keptRev, extra)
    else match keptRev with
      | [] => ([(i, c)], extra)
      | (prev, _) :: _ =>
        if prev < i then ((i, c) :: keptRev, extra)
        else (keptRev, mergeLC extra [(i, c)])

/-- One-hop linear substitution producing a well-formed sorted `LinComb F`.
Collects untouched ascending terms in reverse in O(|lc|) and merges only substituted RHSs
into `extra`, avoiding quadratic prefix merges when `m` is empty or has few hits. -/
def substLC1 (m : Std.HashMap ℕ (LinComb F)) (lc : LinComb F) : LinComb F :=
  let (keptRev, extra) := lc.foldl (substLC1Step m) ([], [])
  mergeLC keptRev.reverse extra

private theorem evalLC_foldl_substLC1 {w : ℕ → F} {m : Std.HashMap ℕ (LinComb F)}
    (hm : RespectsMap w m) :
    ∀ (lc keptRev extra : LinComb F),
      let res := lc.foldl (substLC1Step m) (keptRev, extra)
      evalLC w res.1 + evalLC w res.2 = evalLC w keptRev + evalLC w extra + evalLC w lc
  | [], _, _ => by simp
  | (i, c) :: tl, keptRev, extra => by
    simp only [List.foldl_cons, substLC1Step]
    cases hi : m[i]? with
    | none =>
      dsimp only
      split_ifs with hc
      · rw [evalLC_foldl_substLC1 hm tl keptRev extra, evalLC_cons, hc]
        ring
      · cases keptRev with
        | nil =>
          rw [evalLC_foldl_substLC1 hm tl [(i, c)] extra, evalLC_cons, evalLC_nil, evalLC_cons]
          ring
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · rw [evalLC_foldl_substLC1 hm tl ((i, c) :: (prev, cp) :: rest) extra]
            simp only [evalLC_cons]
            ring
          · rw [evalLC_foldl_substLC1 hm tl ((prev, cp) :: rest) (mergeLC extra [(i, c)]),
              evalLC_mergeLC]
            simp only [evalLC_cons, evalLC_nil]
            ring
    | some r =>
      dsimp only
      rw [evalLC_foldl_substLC1 hm tl keptRev (mergeLC extra (scaleLC c r)),
        evalLC_mergeLC, evalLC_scaleLC, evalLC_cons, hm i r hi]
      ring

theorem evalLC_substLC1 {w : ℕ → F} {m : Std.HashMap ℕ (LinComb F)}
    (hm : RespectsMap w m) (lc : LinComb F) :
    evalLC w (substLC1 m lc) = evalLC w lc := by
  unfold substLC1
  rw [evalLC_mergeLC, evalLC_reverse]
  have h := evalLC_foldl_substLC1 hm lc [] []
  dsimp only at h
  rw [h, evalLC_nil, zero_add, zero_add]

omit [FiniteField F] in
private theorem revSortedLC_cons {i prev : ℕ} {c cp : F} {rest : LinComb F}
    (hlt : prev < i) (h : RevSortedLC ((prev, cp) :: rest)) :
    RevSortedLC ((i, c) :: (prev, cp) :: rest) := by
  simp only [RevSortedLC, List.map_cons, List.pairwise_cons] at h ⊢
  refine ⟨fun j hj => ?_, h⟩
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hlt
  · exact Nat.lt_trans (h.1 j hj) hlt

private theorem lcWF_foldl_substLC1 {m : Std.HashMap ℕ (LinComb F)}
    (hwf : ∀ (x : ℕ) (r : LinComb F), m[x]? = some r → LCWF r) :
    ∀ (lc keptRev extra : LinComb F),
      RevSortedLC keptRev → NonzeroLC keptRev → LCWF extra →
      let res := lc.foldl (substLC1Step m) (keptRev, extra)
      RevSortedLC res.1 ∧ NonzeroLC res.1 ∧ LCWF res.2
  | [], _, _, hs, hnz, hex => ⟨hs, hnz, hex⟩
  | (i, c) :: tl, keptRev, extra, hs, hnz, hex => by
    simp only [List.foldl_cons, substLC1Step]
    cases hi : m[i]? with
    | none =>
      dsimp only
      split_ifs with hc
      · exact lcWF_foldl_substLC1 hwf tl keptRev extra hs hnz hex
      · cases keptRev with
        | nil =>
          exact lcWF_foldl_substLC1 hwf tl [(i, c)] extra
            (List.pairwise_singleton _ _) (nonzeroLC_singleton hc) hex
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · refine lcWF_foldl_substLC1 hwf tl ((i, c) :: (prev, cp) :: rest) extra
              (revSortedLC_cons hlt hs) ?_ hex
            intro j d hjd
            rcases List.mem_cons.mp hjd with heq | hmem
            · injection heq with _ hcd; rw [hcd]; exact hc
            · exact hnz j d hmem
          · exact lcWF_foldl_substLC1 hwf tl ((prev, cp) :: rest) (mergeLC extra [(i, c)])
              hs hnz (lcWF_mergeLC hex ⟨sortedLC_singleton i c, nonzeroLC_singleton hc⟩)
    | some r =>
      dsimp only
      exact lcWF_foldl_substLC1 hwf tl keptRev (mergeLC extra (scaleLC c r))
        hs hnz (lcWF_mergeLC hex (lcWF_scaleLC c (hwf i r hi)))

theorem lcWF_substLC1 {m : Std.HashMap ℕ (LinComb F)}
    (hwf : ∀ (x : ℕ) (r : LinComb F), m[x]? = some r → LCWF r) (lc : LinComb F) :
    LCWF (substLC1 m lc) := by
  unfold substLC1
  have ⟨hs, hnz, hex⟩ := lcWF_foldl_substLC1 hwf lc [] []
    List.Pairwise.nil nonzeroLC_nil ⟨sortedLC_nil, nonzeroLC_nil⟩
  exact lcWF_mergeLC ⟨sortedLC_reverse_of_revSortedLC hs, nonzeroLC_reverse hnz⟩ hex

private theorem mem_sig_foldl_substLC1 {m : Std.HashMap ℕ (LinComb F)} {P : ℕ → Prop} :
    ∀ (lc keptRev extra : LinComb F),
      (∀ u ∈ keptRev.map (·.1), P u) →
      (∀ u ∈ extra.map (·.1), P u) →
      (∀ i ∈ lc.map (·.1), m[i]? = none → P i) →
      (∀ (i : ℕ) (r : LinComb F), m[i]? = some r → ∀ u ∈ r.map (·.1), P u) →
      let res := lc.foldl (substLC1Step m) (keptRev, extra)
      (∀ u ∈ res.1.map (·.1), P u) ∧ (∀ u ∈ res.2.map (·.1), P u)
  | [], _, _, hk, he, _, _ => ⟨hk, he⟩
  | (i, c) :: tl, keptRev, extra, hk, he, hlc, hm => by
    have htl : ∀ j ∈ tl.map (·.1), m[j]? = none → P j :=
      fun j hj hjn => hlc j (by simp [hj]) hjn
    simp only [List.foldl_cons, substLC1Step]
    cases hi : m[i]? with
    | none =>
      dsimp only
      have hPi : P i := hlc i (by simp) hi
      split_ifs with hc
      · exact mem_sig_foldl_substLC1 tl keptRev extra hk he htl hm
      · cases keptRev with
        | nil =>
          refine mem_sig_foldl_substLC1 tl [(i, c)] extra ?_ he htl hm
          intro u hu
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hu
          subst hu
          exact hPi
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · refine mem_sig_foldl_substLC1 tl ((i, c) :: (prev, cp) :: rest) extra ?_ he htl hm
            intro u hu
            rw [List.map_cons] at hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hPi
            · exact hk u hu
          · refine mem_sig_foldl_substLC1 tl ((prev, cp) :: rest) (mergeLC extra [(i, c)]) hk ?_ htl hm
            intro u hu
            rcases mem_mergeLC_sig extra [(i, c)] hu with h | h
            · exact he u h
            · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h
              subst h
              exact hPi
    | some r =>
      dsimp only
      refine mem_sig_foldl_substLC1 tl keptRev (mergeLC extra (scaleLC c r)) hk ?_ htl hm
      intro u hu
      rcases mem_mergeLC_sig extra (scaleLC c r) hu with h | h
      · exact he u h
      · exact hm i r hi u (mem_scaleLC_sig c r h)

theorem mem_sig_substLC1 {m : Std.HashMap ℕ (LinComb F)} {P : ℕ → Prop} {lc : LinComb F}
    (hlc : ∀ i ∈ lc.map (·.1), m[i]? = none → P i)
    (hm : ∀ (i : ℕ) (r : LinComb F), m[i]? = some r → ∀ u ∈ r.map (·.1), P u) :
    ∀ u ∈ (substLC1 m lc).map (·.1), P u := by
  unfold substLC1
  have ⟨hk, he⟩ := mem_sig_foldl_substLC1 lc [] []
    (fun _ h => by simp at h) (fun _ h => by simp at h) hlc hm
  intro u hu
  rcases mem_mergeLC_sig _ _ hu with h | h
  · rw [List.map_reverse, List.mem_reverse] at h
    exact hk u h
  · exact he u h

/-- Bounded-depth resolution of a linear combination through an acyclic map. -/
def resolveLC (m : Std.HashMap ℕ (LinComb F)) : ℕ → LinComb F → LinComb F
  | 0, lc => lc
  | fuel + 1, lc =>
    if lc.any (fun (i, _) => m.contains i) then
      resolveLC m fuel (substLC1 m lc)
    else lc

theorem evalLC_resolveLC {w : ℕ → F} {m : Std.HashMap ℕ (LinComb F)}
    (hm : RespectsMap w m) :
    ∀ (fuel : ℕ) (lc : LinComb F), evalLC w (resolveLC m fuel lc) = evalLC w lc
  | 0, _ => rfl
  | fuel + 1, lc => by
    unfold resolveLC
    split_ifs
    · rw [evalLC_resolveLC hm fuel, evalLC_substLC1 hm]
    · rfl

theorem lcWF_resolveLC {m : Std.HashMap ℕ (LinComb F)}
    (hwf : ∀ (x : ℕ) (r : LinComb F), m[x]? = some r → LCWF r) :
    ∀ (fuel : ℕ) {lc : LinComb F}, LCWF lc → LCWF (resolveLC m fuel lc)
  | 0, _, h => h
  | fuel + 1, lc, h => by
    unfold resolveLC
    split_ifs
    · exact lcWF_resolveLC hwf fuel (lcWF_substLC1 hwf lc)
    · exact h

/-- Canonical form of `(a, b, c)` where `a, b, c` are `LCWF`: folds zero or constant
factors (`[(0, k)]`) into `([], [], lc)` while preserving `LCWF`. -/
def normRow (a b c : LinComb F) : Constraint F :=
  if a.isEmpty || b.isEmpty then ([], [], c)
  else match isConstLC a with
    | some k => ([], [], mergeLC c (scaleLC (-k) b))
    | none => match isConstLC b with
      | some k => ([], [], mergeLC c (scaleLC (-k) a))
      | none => (a, b, c)

theorem holds_normRow {w : ℕ → F} (h0 : w 0 = 1) (a b c : LinComb F) :
    Constraint.Holds w (normRow a b c) ↔ evalLC w a * evalLC w b = evalLC w c := by
  unfold normRow
  split_ifs with hab
  · simp only [Constraint.Holds]
    rcases Bool.or_eq_true_iff.mp hab with ha | hb
    · rw [List.isEmpty_iff.mp ha]; simp
    · rw [List.isEmpty_iff.mp hb]; simp
  · cases hka : isConstLC a with
    | some k =>
      obtain rfl := isConstLC_eq_some hka
      simp only [Constraint.Holds, evalLC_mergeLC, evalLC_scaleLC, evalLC_cons, evalLC_nil,
        h0, mul_one, add_zero, zero_mul]
      constructor <;> intro h <;> linear_combination h
    | none =>
      cases hkb : isConstLC b with
      | some k =>
        obtain rfl := isConstLC_eq_some hkb
        simp only [Constraint.Holds, evalLC_mergeLC, evalLC_scaleLC, evalLC_cons, evalLC_nil,
          h0, mul_one, add_zero, zero_mul]
        constructor <;> intro h <;> linear_combination h
      | none => exact Iff.rfl

theorem normRow_wf {a b c : LinComb F} (ha : LCWF a) (hb : LCWF b) (hc : LCWF c) :
    LCWF (normRow a b c).1 ∧ LCWF (normRow a b c).2.1 ∧ LCWF (normRow a b c).2.2 := by
  have hnil : LCWF ([] : LinComb F) := ⟨sortedLC_nil, nonzeroLC_nil⟩
  unfold normRow
  split_ifs
  · exact ⟨hnil, hnil, hc⟩
  · cases hka : isConstLC a with
    | some k => exact ⟨hnil, hnil, lcWF_mergeLC hc (lcWF_scaleLC (-k) hb)⟩
    | none =>
      cases hkb : isConstLC b with
      | some k => exact ⟨hnil, hnil, lcWF_mergeLC hc (lcWF_scaleLC (-k) ha)⟩
      | none => exact ⟨ha, hb, hc⟩

theorem occursIn_normRow {a b c : LinComb F} {P : ℕ → Prop}
    (ha : ∀ u ∈ a.map (·.1), P u) (hb : ∀ u ∈ b.map (·.1), P u)
    (hc : ∀ u ∈ c.map (·.1), P u) {s : ℕ} (hs : Constraint.OccursIn s (normRow a b c)) : P s := by
  have mem_of_occ : ∀ {lc : LinComb F}, LinComb.OccursIn s lc → s ∈ lc.map (·.1) := by
    intro lc ⟨k, hk⟩
    exact List.mem_map.mpr ⟨(s, k), hk, rfl⟩
  unfold normRow at hs
  split_ifs at hs
  · rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | h
    · simp at h
    · simp at h
    · exact hc s (mem_of_occ h)
  · cases hka : isConstLC a with
    | some k =>
      rw [hka] at hs
      rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | h
      · simp at h
      · simp at h
      · rcases mem_mergeLC_sig c (scaleLC (-k) b) (mem_of_occ h) with h1 | h2
        · exact hc s h1
        · exact hb s (mem_scaleLC_sig (-k) b h2)
    | none =>
      rw [hka] at hs
      cases hkb : isConstLC b with
      | some k =>
        rw [hkb] at hs
        rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | h
        · simp at h
        · simp at h
        · rcases mem_mergeLC_sig c (scaleLC (-k) a) (mem_of_occ h) with h1 | h2
          · exact hc s h1
          · exact ha s (mem_scaleLC_sig (-k) a h2)
      | none =>
        rw [hkb] at hs
        rcases hs with h | h | h
        · exact ha s (mem_of_occ h)
        · exact hb s (mem_of_occ h)
        · exact hc s (mem_of_occ h)

/-- Pre-normalize all rows into canonical linear/quadratic form (`normRow`), folding linear
constraints emitted as `(a, [(0, 1)], [])` into `([], [], lc)` before Round-1 bucketing and
occurrence counting. -/
def normRows (cs : List (Constraint F)) : List (Constraint F) :=
  cs.map fun (a, b, c) => normRow a b c

theorem normRows_equisat (P : ℕ → Prop) (cs : List (Constraint F)) :
    Equisat P cs (normRows cs) where
  forward w hw := by
    refine ⟨hw.1, fun c hc => ?_⟩
    obtain ⟨⟨a, b, d⟩, hmem, rfl⟩ := List.mem_map.mp hc
    exact (holds_normRow hw.1 a b d).mpr (hw.2 (a, b, d) hmem)
  backward w' hw' := by
    refine ⟨w', fun _ _ => rfl, hw'.1, fun c hc => ?_⟩
    rcases c with ⟨a, b, d⟩
    exact (holds_normRow hw'.1 a b d).mp
      (hw'.2 (normRow a b d) (List.mem_map.mpr ⟨(a, b, d), hc, rfl⟩))

/-- Substitute a constraint through `m` (with bounded chase `fuel`) and normalize it. -/
def substRow (m : Std.HashMap ℕ (LinComb F)) (fuel : ℕ) : Constraint F → Constraint F
  | (a, b, c) =>
    normRow
      (resolveLC m fuel (substLC1 m a))
      (resolveLC m fuel (substLC1 m b))
      (resolveLC m fuel (substLC1 m c))

theorem holds_substRow {w : ℕ → F} {m : Std.HashMap ℕ (LinComb F)}
    (h0 : w 0 = 1) (hm : RespectsMap w m) (fuel : ℕ) (con : Constraint F) :
    Constraint.Holds w (substRow m fuel con) ↔ Constraint.Holds w con := by
  rcases con with ⟨a, b, c⟩
  unfold substRow
  rw [holds_normRow h0, evalLC_resolveLC hm, evalLC_substLC1 hm,
    evalLC_resolveLC hm, evalLC_substLC1 hm, evalLC_resolveLC hm, evalLC_substLC1 hm]
  rfl

theorem substRow_wf {m : Std.HashMap ℕ (LinComb F)}
    (hwf : ∀ (x : ℕ) (r : LinComb F), m[x]? = some r → LCWF r) (fuel : ℕ) (con : Constraint F) :
    LCWF (substRow m fuel con).1 ∧ LCWF (substRow m fuel con).2.1 ∧ LCWF (substRow m fuel con).2.2 := by
  rcases con with ⟨a, b, c⟩
  exact normRow_wf
    (lcWF_resolveLC hwf fuel (lcWF_substLC1 hwf a))
    (lcWF_resolveLC hwf fuel (lcWF_substLC1 hwf b))
    (lcWF_resolveLC hwf fuel (lcWF_substLC1 hwf c))

/-! ## Markowitz pivot selection and row classification -/

/-- Single O(nnz) scan counting quadratic and total constraint occurrences per signal. -/
def countOccs (cs : List (Constraint F)) : Std.HashMap ℕ ℕ × Std.HashMap ℕ ℕ :=
  let bump (m : Std.HashMap ℕ ℕ) (lc : LinComb F) : Std.HashMap ℕ ℕ :=
    lc.foldl (fun acc (i, _) => acc.insert i (acc.getD i 0 + 1)) m
  cs.foldl (fun (qOcc, tOcc) (a, b, c) =>
    let tOcc := bump (bump (bump tOcc a) b) c
    if a.isEmpty || b.isEmpty || (isConstLC a).isSome || (isConstLC b).isSome then (qOcc, tOcc)
    else (bump (bump (bump qOcc a) b) c, tOcc)) (∅, ∅)

/-- Compare two candidate pivot signals by `(quadOcc, totOcc)` (minimized), tie-breaking
by larger signal index. -/
def betterPivot (score : ℕ → ℕ × ℕ) (x y : ℕ) : Bool :=
  let (qx, tx) := score x
  let (qy, ty) := score y
  qx < qy || (qx == qy && (tx < ty || (tx == ty && y < x)))

/-- Pick the best non-forbidden pivot signal in `lc` according to `score`, preserving
order of the remaining terms (`others.Sublist lc`). -/
def pickPivot (fb : ℕ → Bool) (score : ℕ → ℕ × ℕ) :
    LinComb F → Option (ℕ × F × LinComb F)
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
    ∀ {lc : LinComb F} {x : ℕ} {cx : F} {others : LinComb F},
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

inductive OptAction (F : Type) where
  | drop
  | subst (x : ℕ) (r : LinComb F)
  | keep

/-- Non-constant signal count of a sorted `LinComb` (excludes signal `0`). -/
def nonConstLen (lc : LinComb F) : ℕ :=
  match lc with
  | (0, _) :: rest => rest.length
  | _ => lc.length

/-- Classify a normalized (`LCWF`) constraint:
- drop `([], [], [])`;
- keep constant contradictions `([], [], [(0, k)])` (`k ≠ 0`);
- turn a linear constraint `([], [], lc)` into `x ↦ r` when none of its signals are already
  eliminated (`inMap`), it contains a non-forbidden pivot `x`, and `allowElim (nonConstLen lc) x` holds;
- keep everything else. -/
def classifyRow (fb : ℕ → Bool) (inMap : ℕ → Bool) (score : ℕ → ℕ × ℕ)
    (allowElim : ℕ → ℕ → Bool) : Constraint F → OptAction F
  | ([], [], []) => .drop
  | ([], [], [(0, _)]) => .keep
  | ([], [], lc) =>
    if lc.all (fun (i, _) => !inMap i) then
      match pickPivot fb score lc with
      | some (x, cx, others) =>
        if allowElim (nonConstLen lc) x then
          .subst x (scaleLC (-(1 / cx)) others)
        else .keep
      | none => .keep
    else .keep
  | _ => .keep

theorem classifyRow_drop {fb inMap : ℕ → Bool} {score : ℕ → ℕ × ℕ} {allowElim : ℕ → ℕ → Bool}
    {con : Constraint F} (h : classifyRow fb inMap score allowElim con = .drop) (w : ℕ → F) :
    Constraint.Holds w con := by
  rcases con with ⟨a, b, c⟩
  match a, b, c with
  | [], [], [] => simp [Constraint.Holds]
  | [], [], [(0, _)] => cases h
  | [], [], [(i + 1, ci)] =>
    simp only [classifyRow] at h
    split_ifs at h
    cases hp : pickPivot fb score [(i + 1, ci)] with
    | none => rw [hp] at h; cases h
    | some p => rw [hp] at h; dsimp only at h; split_ifs at h
  | [], [], p1 :: p2 :: rest =>
    simp only [classifyRow] at h
    split_ifs at h
    cases hp : pickPivot fb score (p1 :: p2 :: rest) with
    | none => rw [hp] at h; cases h
    | some p => rw [hp] at h; dsimp only at h; split_ifs at h
  | _ :: _, _, _ => cases h
  | [], _ :: _, _ => cases h

private theorem evalLC_perm (w : ℕ → F) {a b : LinComb F} (h : a.Perm b) :
    evalLC w a = evalLC w b := by
  induction h with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨i, c⟩; simp only [evalLC_cons, ih]
  | swap p q _ => rcases p with ⟨i, c⟩; rcases q with ⟨j, d⟩; simp only [evalLC_cons]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem classifyRow_subst_lc {fb inMap : ℕ → Bool} {score : ℕ → ℕ × ℕ}
    {allowElim : ℕ → ℕ → Bool} {lc : LinComb F} {x : ℕ} {r : LinComb F}
    (hlc : LCWF lc)
    (h : (if lc.all (fun (i, _) => !inMap i) then
        match pickPivot fb score lc with
        | some (x, cx, others) =>
          if allowElim (nonConstLen lc) x then OptAction.subst x (scaleLC (-(1 / cx)) others) else .keep
        | none => .keep
      else .keep) = .subst x r) :
    fb x = false ∧ inMap x = false ∧ x ∉ r.map (·.1) ∧
    (∀ i ∈ r.map (·.1), inMap i = false) ∧ LCWF r ∧
    (∀ w : ℕ → F, Constraint.Holds w ([], [], lc) ↔ w x = evalLC w r) := by
  split_ifs at h with hall
  cases hp : pickPivot fb score lc with
  | none => rw [hp] at h; cases h
  | some p =>
    obtain ⟨y, cy, others⟩ := p
    rw [hp] at h
    dsimp only at h
    split_ifs at h with hallow
    injection h with hx hr
    subst hx; subst hr
    obtain ⟨hfb, hsub, hperm⟩ := pickPivot_spec fb score hp
    simp only [List.all_eq_true, Bool.not_eq_true'] at hall
    have hnodup : (((y, cy) :: others).map (·.1)).Nodup :=
      (hperm.map _).nodup_iff.mp hlc.1.nodup
    have hy_others : y ∉ others.map (·.1) := by
      simp only [List.map_cons, List.nodup_cons] at hnodup
      exact hnodup.1
    have hmem_y : (y, cy) ∈ lc := hperm.mem_iff.mpr (List.mem_cons_self ..)
    have hcy : cy ≠ 0 := hlc.2 y cy hmem_y
    have hin_y : inMap y = false := hall (y, cy) hmem_y
    have hwf_others : LCWF others :=
      ⟨hlc.1.sublist (hsub.map _), fun i c hi => hlc.2 i c (hsub.subset hi)⟩
    refine ⟨hfb, hin_y, ?_, ?_, lcWF_scaleLC _ hwf_others, ?_⟩
    · intro hy
      exact hy_others (mem_scaleLC_sig _ others hy)
    · intro i hi
      have hi' := mem_scaleLC_sig _ others hi
      obtain ⟨⟨j, d⟩, hjd, rfl⟩ := List.mem_map.mp hi'
      exact hall (j, d) (hsub.subset hjd)
    · intro w
      simp only [Constraint.Holds, evalLC_nil, zero_mul, evalLC_scaleLC]
      have hsum : evalLC w lc = cy * w y + evalLC w others := by
        rw [evalLC_perm w hperm, evalLC_cons]
      rw [hsum]
      constructor
      · intro heq
        linear_combination (-cy⁻¹) * heq - (w y) * (mul_inv_cancel₀ hcy)
      · intro heq
        rw [heq]
        linear_combination (evalLC w others) * (mul_inv_cancel₀ hcy)

theorem classifyRow_subst {fb inMap : ℕ → Bool} {score : ℕ → ℕ × ℕ} {allowElim : ℕ → ℕ → Bool}
    {con : Constraint F} {x : ℕ} {r : LinComb F}
    (hwf : LCWF con.2.2) (h : classifyRow fb inMap score allowElim con = .subst x r) :
    fb x = false ∧ inMap x = false ∧ x ∉ r.map (·.1) ∧
    (∀ i ∈ r.map (·.1), inMap i = false) ∧ LCWF r ∧
    (∀ w : ℕ → F, Constraint.Holds w con ↔ w x = evalLC w r) := by
  rcases con with ⟨a, b, c⟩
  match a, b, c with
  | [], [], [] => cases h
  | [], [], [(0, _)] => cases h
  | [], [], [(i + 1, ci)] =>
    simp only [classifyRow] at h
    exact classifyRow_subst_lc hwf h
  | [], [], p1 :: p2 :: rest =>
    simp only [classifyRow] at h
    exact classifyRow_subst_lc (lc := p1 :: p2 :: rest) hwf h
  | _ :: _, _, _ => cases h
  | [], _ :: _, _ => cases h

/-! ## Acyclic elimination steps, witness extension, and linear reverse resolution -/

/-- Acyclic elimination list (newest-first): `x` was not eliminated earlier, and `r` mentions
neither `x` nor any variable eliminated earlier. -/
def AcyclicRev : List (ℕ × LinComb F) → Prop
  | [] => True
  | (x, r) :: rest =>
    AcyclicRev rest ∧
    (∀ y ry, (y, ry) ∈ rest → y ≠ x) ∧
    (∀ i ∈ r.map (·.1), i ≠ x ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ i)

/-- Reconstruct eliminated signals by unwinding `steps` (newest-first). -/
def extendRev (w : ℕ → F) : List (ℕ × LinComb F) → (ℕ → F)
  | [] => w
  | (x, r) :: rest => extendRev (fun i => if i = x then evalLC w r else w i) rest

theorem extendRev_of_not_mem (w : ℕ → F) :
    ∀ (steps : List (ℕ × LinComb F)) {i : ℕ},
      (∀ y ry, (y, ry) ∈ steps → y ≠ i) → extendRev w steps i = w i
  | [], _, _ => rfl
  | (x, r) :: rest, i, hi => by
    have hxi : x ≠ i := hi x r (List.mem_cons_self ..)
    have hrest : ∀ y ry, (y, ry) ∈ rest → y ≠ i := fun y ry hy => hi y ry (List.mem_cons_of_mem _ hy)
    rw [extendRev, extendRev_of_not_mem _ rest hrest]
    simp [hxi.symm]

theorem respects_extendRev :
    ∀ {steps : List (ℕ × LinComb F)}, AcyclicRev steps → ∀ (w : ℕ → F) x r,
      (x, r) ∈ steps → extendRev w steps x = evalLC (extendRev w steps) r
  | [], _, _, _, _, h => by simp at h
  | (x, r) :: rest, ⟨hacyc, hx_rest, hr_free⟩, w, y, ry, hy => by
    rcases List.mem_cons.mp hy with heq | hmem
    · injection heq with hxy hry
      subst y; subst ry
      rw [extendRev]
      have hget : extendRev (fun i => if i = x then evalLC w r else w i) rest x = evalLC w r := by
        rw [extendRev_of_not_mem _ rest hx_rest]
        simp
      have heval : evalLC (extendRev (fun i => if i = x then evalLC w r else w i) rest) r = evalLC w r := by
        apply evalLC_congr
        intro i c hic
        have himem : i ∈ r.map (·.1) := List.mem_map.mpr ⟨(i, c), hic, rfl⟩
        obtain ⟨hix, hirest⟩ := hr_free i himem
        rw [extendRev_of_not_mem _ rest hirest]
        simp [hix]
      rw [hget, heval]
    · rw [extendRev]
      exact respects_extendRev hacyc _ y ry hmem

/-- Single linear reverse sweep resolving all substitution chains into a non-overlapping map. -/
def resolveAllLCAux (acc : Std.HashMap ℕ (LinComb F)) :
    List (ℕ × LinComb F) → Std.HashMap ℕ (LinComb F)
  | [] => acc
  | (x, r) :: rest => resolveAllLCAux (acc.insert x (substLC1 acc r)) rest

/-- Resolve all acyclic substitutions into a non-overlapping `Std.HashMap`. -/
def resolveAllLC (steps : List (ℕ × LinComb F)) : Std.HashMap ℕ (LinComb F) :=
  resolveAllLCAux ∅ steps

private theorem resolveAllLCAux_spec :
    ∀ (tail : List (ℕ × LinComb F)) (acc : Std.HashMap ℕ (LinComb F)),
      AcyclicRev tail →
      (∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ tail → acc[y]? = none) →
      (∀ (z : ℕ) (rz : LinComb F), acc[z]? = some rz →
        ∀ i ∈ rz.map (·.1), acc[i]? = none ∧ ∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ tail → y ≠ i) →
      let res := resolveAllLCAux acc tail
      (∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ tail → res[y]?.isSome) ∧
      (∀ (z : ℕ), acc[z]?.isSome → res[z]?.isSome) ∧
      (∀ (u : ℕ), acc[u]? = none → (∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ tail → y ≠ u) → res[u]? = none) ∧
      (∀ (z : ℕ) (rz : LinComb F), res[z]? = some rz → ∀ i ∈ rz.map (·.1), res[i]? = none)
  | [], acc, _, _, hfree => by
    refine ⟨fun _ _ h => by simp at h, fun _ h => h, fun _ h _ => h,
      fun z rz hz i hi => (hfree z rz hz i hi).1⟩
  | (x, r) :: rest, acc, ⟨hacyc, hx_rest, hr_free⟩, hdisj, hfree => by
    set r' := substLC1 acc r
    set acc' := acc.insert x r'
    have hdisj' : ∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ rest → acc'[y]? = none := by
      intro y ry hy
      have hyx : (x == y) = false := beq_false_of_ne (hx_rest y ry hy).symm
      rw [Std.HashMap.getElem?_insert, hyx]
      exact hdisj y ry (List.mem_cons_of_mem _ hy)
    have hr'_free : ∀ i ∈ r'.map (·.1), acc'[i]? = none ∧ ∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ rest → y ≠ i := by
      intro i hi
      have hprop : acc[i]? = none ∧ i ≠ x ∧ ∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ rest → y ≠ i := by
        refine mem_sig_substLC1 (m := acc) (lc := r)
          (P := fun u => acc[u]? = none ∧ u ≠ x ∧ ∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ rest → y ≠ u) ?_ ?_ i hi
        · intro j hj hjn
          obtain ⟨hjx, hjrest⟩ := hr_free j hj
          exact ⟨hjn, hjx, hjrest⟩
        · intro z rz hz j hj
          obtain ⟨hjn, hjtail⟩ := hfree z rz hz j hj
          exact ⟨hjn, (hjtail x r (List.mem_cons_self ..)).symm,
            fun y ry hy => hjtail y ry (List.mem_cons_of_mem _ hy)⟩
      have hix : (x == i) = false := beq_false_of_ne hprop.2.1.symm
      refine ⟨?_, hprop.2.2⟩
      rw [Std.HashMap.getElem?_insert, hix]
      exact hprop.1
    have hfree' : ∀ (z : ℕ) (rz : LinComb F), acc'[z]? = some rz →
        ∀ i ∈ rz.map (·.1), acc'[i]? = none ∧ ∀ (y : ℕ) (ry : LinComb F), (y, ry) ∈ rest → y ≠ i := by
      intro z rz hz i hi
      rw [Std.HashMap.getElem?_insert] at hz
      by_cases hxz : x = z
      · subst hxz
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        exact hr'_free i hi
      · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
        obtain ⟨hin, hitail⟩ := hfree z rz hz i hi
        have hxi : (x == i) = false := beq_false_of_ne (hitail x r (List.mem_cons_self ..))
        refine ⟨?_, fun y ry hy => hitail y ry (List.mem_cons_of_mem _ hy)⟩
        rw [Std.HashMap.getElem?_insert, hxi]
        exact hin
    obtain ⟨hmem_rest, hdom_acc', hnone_res, hres_free⟩ := resolveAllLCAux_spec rest acc' hacyc hdisj' hfree'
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

private theorem respects_resolveAllLCAux {w : ℕ → F} :
    ∀ (tail : List (ℕ × LinComb F)) (acc : Std.HashMap ℕ (LinComb F)),
      RespectsMap w acc →
      (∀ x r, (x, r) ∈ tail → w x = evalLC w r) →
      RespectsMap w (resolveAllLCAux acc tail)
  | [], acc, hacc, _ => hacc
  | (x, r) :: rest, acc, hacc, htail => by
    apply respects_resolveAllLCAux rest _ _ (fun y ry hy => htail y ry (List.mem_cons_of_mem _ hy))
    intro z rz hz
    rw [Std.HashMap.getElem?_insert] at hz
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      rw [evalLC_substLC1 hacc]
      exact htail x r (List.mem_cons_self ..)
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
      exact hacc z rz hz

theorem respects_resolveAllLC {w : ℕ → F} {steps : List (ℕ × LinComb F)}
    (h : ∀ x r, (x, r) ∈ steps → w x = evalLC w r) :
    RespectsMap w (resolveAllLC steps) :=
  respects_resolveAllLCAux steps ∅ (fun _ _ hx => by simp at hx) h

theorem resolveAllLC_mem_isSome {steps : List (ℕ × LinComb F)} (hacyc : AcyclicRev steps)
    {x : ℕ} {r : LinComb F} (hx : (x, r) ∈ steps) : (resolveAllLC steps)[x]?.isSome :=
  (resolveAllLCAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).1 x r hx

theorem resolveAllLC_keys_not_mem {steps : List (ℕ × LinComb F)} (hacyc : AcyclicRev steps)
    {z : ℕ} {rz : LinComb F} (hz : (resolveAllLC steps)[z]? = some rz)
    {i : ℕ} (hi : i ∈ rz.map (·.1)) : ∀ y ry, (y, ry) ∈ steps → y ≠ i := by
  have hnone := (resolveAllLCAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).2.2.2 z rz hz i hi
  intro y ry hy heq
  subst heq
  have his := resolveAllLC_mem_isSome hacyc hy
  rw [resolveAllLC, hnone] at his
  exact Bool.noConfusion his

theorem substLC1_resolveAllLC_not_mem {steps : List (ℕ × LinComb F)} (hacyc : AcyclicRev steps)
    (lc : LinComb F) {u : ℕ} (hu : u ∈ (substLC1 (resolveAllLC steps) lc).map (·.1)) :
    ∀ y ry, (y, ry) ∈ steps → y ≠ u := by
  refine mem_sig_substLC1 (m := resolveAllLC steps) (lc := lc)
    (P := fun s => ∀ y ry, (y, ry) ∈ steps → y ≠ s) ?_ ?_ u hu
  · intro i _ hnone y ry hy heq
    subst heq
    have his := resolveAllLC_mem_isSome hacyc hy
    rw [hnone] at his
    exact Bool.noConfusion his
  · intro z rz hz s hs
    exact resolveAllLC_keys_not_mem hacyc hz hs

theorem substRow_resolveAllLC_not_occurs {steps : List (ℕ × LinComb F)} (hacyc : AcyclicRev steps)
    (con : Constraint F) {s : ℕ} (hs : Constraint.OccursIn s (substRow (resolveAllLC steps) 0 con)) :
    ∀ y ry, (y, ry) ∈ steps → y ≠ s := by
  rcases con with ⟨a, b, c⟩
  exact occursIn_normRow
    (fun u hu => substLC1_resolveAllLC_not_mem hacyc a hu)
    (fun u hu => substLC1_resolveAllLC_not_mem hacyc b hu)
    (fun u hu => substLC1_resolveAllLC_not_mem hacyc c hu) hs

/-! ## Single optimization round -/

/-- State of one R1CS optimization round. -/
structure OptState (F : Type) where
  map : Std.HashMap ℕ (LinComb F) := ∅
  /-- Eliminated signals in newest-first order. -/
  steps : List (ℕ × LinComb F) := []
  /-- Kept constraints in reverse order. -/
  kept : List (Constraint F) := []
  /-- Whether any constraint was dropped or turned into a substitution. -/
  changed : Bool := false

/-- Default hop bound for chasing substitution chains during the forward scan. -/
def optResolveFuel : ℕ := 8

/-- Process one constraint during a round. -/
def optStep (fb : ℕ → Bool) (score : ℕ → ℕ × ℕ) (allowElim : ℕ → ℕ → Bool)
    (st : OptState F) (con : Constraint F) : OptState F :=
  let con' := substRow st.map optResolveFuel con
  match classifyRow fb st.map.contains score allowElim con' with
  | .drop => { st with changed := true }
  | .subst x r =>
    { st with
      map := st.map.insert x r
      steps := (x, r) :: st.steps
      changed := true }
  | .keep => { st with kept := con' :: st.kept }

/-- Run one optimization round over `cs`. Returns `(optimizedConstraints, changed)`. -/
def optRound (fb : ℕ → Bool) (score : ℕ → ℕ × ℕ) (allowElim : ℕ → ℕ → Bool)
    (cs : List (Constraint F)) : List (Constraint F) × Bool :=
  let st := cs.foldl (optStep fb score allowElim) {}
  if st.steps.isEmpty then
    (st.kept.reverse, st.changed)
  else
    let resolved := resolveAllLC st.steps
    (st.kept.reverse.map (substRow resolved 0), true)

/-- Fold invariant for one R1CS optimization round. -/
structure OptInv (fb : ℕ → Bool) (pre : List (Constraint F)) (st : OptState F) : Prop where
  acyclic : AcyclicRev st.steps
  mapWF : ∀ (x : ℕ) (r : LinComb F), st.map[x]? = some r → LCWF r
  mapSync : ∀ (x : ℕ) (r : LinComb F), st.map[x]? = some r → (x, r) ∈ st.steps
  mapDom : ∀ x, st.map.contains x = true ↔ ∃ r, (x, r) ∈ st.steps
  forbidden : ∀ x r, (x, r) ∈ st.steps → fb x = false
  fwd : ∀ w : ℕ → F, Sat w pre →
    (∀ x r, (x, r) ∈ st.steps → w x = evalLC w r) ∧
    ∀ c ∈ st.kept, Constraint.Holds w c
  bwd : ∀ w : ℕ → F, w 0 = 1 →
    (∀ x r, (x, r) ∈ st.steps → w x = evalLC w r) →
    (∀ c ∈ st.kept, Constraint.Holds w c) →
    ∀ c ∈ pre, Constraint.Holds w c

theorem OptInv.respectsMap {fb : ℕ → Bool} {pre : List (Constraint F)} {st : OptState F}
    (hinv : OptInv fb pre st) {w : ℕ → F}
    (hsteps : ∀ x r, (x, r) ∈ st.steps → w x = evalLC w r) :
    RespectsMap w st.map :=
  fun x r hx => hsteps x r (hinv.mapSync x r hx)

theorem optInv_init (fb : ℕ → Bool) : OptInv fb [] ({} : OptState F) where
  acyclic := trivial
  mapWF := fun _ _ h => by simp at h
  mapSync := fun _ _ h => by simp at h
  mapDom := fun _ => by simp
  forbidden := fun _ _ h => by simp at h
  fwd := fun _ _ => ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩
  bwd := fun _ _ _ _ _ h => by simp at h

theorem optStep_inv {fb : ℕ → Bool} {score : ℕ → ℕ × ℕ} {allowElim : ℕ → ℕ → Bool}
    {pre : List (Constraint F)} {st : OptState F} (hinv : OptInv fb pre st) (con : Constraint F) :
    OptInv fb (pre ++ [con]) (optStep fb score allowElim st con) := by
  have hwf := hinv.mapWF
  have hdom := hinv.mapDom
  set con' := substRow st.map optResolveFuel con
  have hcon'_wf : LCWF con'.2.2 := (substRow_wf hwf optResolveFuel con).2.2
  have hiff : ∀ w : ℕ → F, w 0 = 1 →
      (∀ x r, (x, r) ∈ st.steps → w x = evalLC w r) →
      (Constraint.Holds w con' ↔ Constraint.Holds w con) :=
    fun w h0 hsteps => holds_substRow h0 (hinv.respectsMap hsteps) optResolveFuel con
  unfold optStep
  dsimp only
  cases hcl : classifyRow fb st.map.contains score allowElim con' with
  | drop =>
    dsimp only
    refine ⟨hinv.acyclic, hinv.mapWF, hinv.mapSync, hinv.mapDom, hinv.forbidden, ?_, ?_⟩
    · intro w hw
      exact hinv.fwd w (sat_append_singleton.mp hw).1
    · intro w h0 hsteps hk d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hinv.bwd w h0 hsteps hk d hd
      · rw [List.mem_singleton.mp hd]
        exact (hiff w h0 hsteps).mp (classifyRow_drop hcl w)
  | subst x r =>
    dsimp only
    obtain ⟨hfx, hinx, hxr, hr_not_in, hrWF, hcx⟩ := classifyRow_subst hcon'_wf hcl
    have hx_not_steps : ∀ y ry, (y, ry) ∈ st.steps → y ≠ x := by
      intro y ry hy heq
      subst heq
      have hc := (hdom y).mpr ⟨ry, hy⟩
      rw [hc] at hinx
      exact Bool.noConfusion hinx
    have hr_not_steps : ∀ i ∈ r.map (·.1), i ≠ x ∧ ∀ y ry, (y, ry) ∈ st.steps → y ≠ i := by
      intro i hi
      refine ⟨fun heq => hxr (heq ▸ hi), fun y ry hy heq => ?_⟩
      subst heq
      have hc := (hdom y).mpr ⟨ry, hy⟩
      rw [hr_not_in y hi] at hc
      exact Bool.noConfusion hc
    refine ⟨⟨hinv.acyclic, hx_not_steps, hr_not_steps⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
          ← Std.HashMap.contains_eq_isSome_getElem?, hdom]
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
    · intro w hw
      obtain ⟨hw1, hwc⟩ := sat_append_singleton.mp hw
      obtain ⟨hsteps, hk⟩ := hinv.fwd w hw1
      have hxeq : w x = evalLC w r := (hcx w).mp ((hiff w hw1.1 hsteps).mpr hwc)
      refine ⟨fun z rz hz => ?_, hk⟩
      rcases List.mem_cons.mp hz with heq | hmem
      · injection heq with hzx hrz; subst hzx; subst hrz; exact hxeq
      · exact hsteps z rz hmem
    · intro w h0 hsteps hk d hd
      have hsteps' : ∀ z rz, (z, rz) ∈ st.steps → w z = evalLC w rz :=
        fun z rz hz => hsteps z rz (List.mem_cons_of_mem _ hz)
      have hxeq : w x = evalLC w r := hsteps x r (List.mem_cons_self ..)
      rcases List.mem_append.mp hd with hd | hd
      · exact hinv.bwd w h0 hsteps' hk d hd
      · rw [List.mem_singleton.mp hd]
        exact (hiff w h0 hsteps').mp ((hcx w).mpr hxeq)
  | keep =>
    dsimp only
    refine ⟨hinv.acyclic, hinv.mapWF, hinv.mapSync, hinv.mapDom, hinv.forbidden, ?_, ?_⟩
    · intro w hw
      obtain ⟨hw1, hwc⟩ := sat_append_singleton.mp hw
      obtain ⟨hsteps, hk⟩ := hinv.fwd w hw1
      refine ⟨hsteps, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact (hiff w hw1.1 hsteps).mpr hwc
      · exact hk d hd
    · intro w h0 hsteps hk d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hinv.bwd w h0 hsteps (fun e he => hk e (List.mem_cons_of_mem _ he)) d hd
      · rw [List.mem_singleton.mp hd]
        exact (hiff w h0 hsteps).mp (hk con' (List.mem_cons_self ..))

theorem foldl_optInv {fb : ℕ → Bool} {score : ℕ → ℕ × ℕ} {allowElim : ℕ → ℕ → Bool} :
    ∀ (cs pre : List (Constraint F)) (st : OptState F),
      OptInv fb pre st → OptInv fb (pre ++ cs) (cs.foldl (optStep fb score allowElim) st)
  | [], pre, st, h => by rw [List.append_nil]; exact h
  | c :: cs, pre, st, h => by
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    exact foldl_optInv cs (pre ++ [c]) (optStep fb score allowElim st c) (optStep_inv h c)

/-- One round of optimization preserves `Equisat` on all forbidden signals. -/
theorem optRound_equisat (fb : ℕ → Bool) (h0 : fb 0 = true)
    (score : ℕ → ℕ × ℕ) (allowElim : ℕ → ℕ → Bool) (cs : List (Constraint F)) :
    Equisat (fun p => fb p = true) cs (optRound fb score allowElim cs).1 := by
  have hinv := foldl_optInv (fb := fb) (score := score) (allowElim := allowElim) cs [] {} (optInv_init fb)
  rw [List.nil_append] at hinv
  set st := cs.foldl (optStep fb score allowElim) {}
  unfold optRound
  dsimp only
  split_ifs with hemp
  · have hnil : st.steps = [] := List.isEmpty_iff.mp hemp
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨_, hk⟩ := hinv.fwd w hw
      exact ⟨hw.1, fun c hc => hk c (List.mem_reverse.mp hc)⟩
    · intro w' hw'
      refine ⟨w', fun _ _ => rfl, hw'.1, ?_⟩
      exact hinv.bwd w' hw'.1 (fun _ _ hx => by rw [hnil] at hx; simp at hx)
        (fun c hc => hw'.2 c (List.mem_reverse.mpr hc))
  · refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hsteps, hk⟩ := hinv.fwd w hw
      have hres : RespectsMap w (resolveAllLC st.steps) := respects_resolveAllLC hsteps
      refine ⟨hw.1, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (holds_substRow hw.1 hres 0 c).mpr (hk c (List.mem_reverse.mp hc))
    · intro w' hw'
      set w := extendRev w' st.steps
      have hagree : ∀ p, fb p = true → w p = w' p := by
        intro p hp
        apply extendRev_of_not_mem
        intro y ry hy heq
        subst heq
        have hf := hinv.forbidden y ry hy
        rw [hp] at hf
        exact Bool.noConfusion hf
      have hw0 : w 0 = 1 := (hagree 0 h0).trans hw'.1
      have hsteps : ∀ x r, (x, r) ∈ st.steps → w x = evalLC w r :=
        respects_extendRev hinv.acyclic w'
      have hres : RespectsMap w (resolveAllLC st.steps) := respects_resolveAllLC hsteps
      refine ⟨w, hagree, hw0, hinv.bwd w hw0 hsteps ?_⟩
      intro c hc
      have h1 : Constraint.Holds w' (substRow (resolveAllLC st.steps) 0 c) :=
        hw'.2 _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)
      have h2 : Constraint.Holds w (substRow (resolveAllLC st.steps) 0 c) := by
        refine (holds_congr fun s hs => ?_).mpr h1
        exact extendRev_of_not_mem w' st.steps
          (substRow_resolveAllLC_not_occurs hinv.acyclic c hs)
      exact (holds_substRow hw0 hres 0 c).mp h2

/-! ## O(M) length-bucketed row reordering for `--O2` -/

/-- Buckets for single-pass O(M) length-ordered partitioning in `--O2`. -/
structure O2Buckets (F : Type) where
  b01 : List (Constraint F) := []
  b2 : List (Constraint F) := []
  b34 : List (Constraint F) := []
  bRest : List (Constraint F) := []
  quads : List (Constraint F) := []

def O2Buckets.mem (con : Constraint F) (b : O2Buckets F) : Prop :=
  con ∈ b.b01 ∨ con ∈ b.b2 ∨ con ∈ b.b34 ∨ con ∈ b.bRest ∨ con ∈ b.quads

/-- Single bucketing step for `reorderForO2`. -/
def reorderStep (b : O2Buckets F) (con : Constraint F) : O2Buckets F :=
  match con with
  | ([], [], lc) =>
    match lc with
    | [] | [_] => { b with b01 := con :: b.b01 }
    | [_, _] => { b with b2 := con :: b.b2 }
    | [_, _, _] | [_, _, _, _] => { b with b34 := con :: b.b34 }
    | _ => { b with bRest := con :: b.bRest }
  | _ => { b with quads := con :: b.quads }

omit [FiniteField F] in
private theorem mem_reorderStep (b : O2Buckets F) (hd con : Constraint F) :
    (reorderStep b hd).mem con ↔ con = hd ∨ b.mem con := by
  rcases hd with ⟨pa, pb, pc⟩
  unfold reorderStep O2Buckets.mem
  cases pa with
  | cons _ _ => simp only [List.mem_cons]; tauto
  | nil =>
    cases pb with
    | cons _ _ => simp only [List.mem_cons]; tauto
    | nil =>
      match pc with
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
        simp only [List.mem_cons]; tauto

/-- Partition constraints by linear length (`0/1`, `2`, `3/4`, `5+`, then quadratic) in one
O(M) pass so short substitutions and constant pins run before longer Gaussian steps. -/
def reorderForO2 (cs : List (Constraint F)) : List (Constraint F) :=
  let r := cs.foldl reorderStep {}
  r.b01.reverse ++ r.b2.reverse ++ r.b34.reverse ++ r.bRest.reverse ++ r.quads.reverse

omit [FiniteField F] in
private theorem mem_reorderForO2_foldl (cs : List (Constraint F))
    (acc : O2Buckets F) (con : Constraint F) :
    (cs.foldl reorderStep acc).mem con ↔ con ∈ cs ∨ acc.mem con := by
  induction cs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, mem_reorderStep]
    tauto

omit [FiniteField F] in
theorem mem_reorderForO2_iff (cs : List (Constraint F)) (con : Constraint F) :
    con ∈ reorderForO2 cs ↔ con ∈ cs := by
  unfold reorderForO2
  simp only [List.mem_append, List.mem_reverse]
  have h := mem_reorderForO2_foldl cs {} con
  unfold O2Buckets.mem at h
  simp only [List.not_mem_nil, or_false] at h
  tauto

theorem reorderForO2_equisat (P : ℕ → Prop) (cs : List (Constraint F)) :
    Equisat P cs (reorderForO2 cs) where
  forward _ hw := ⟨hw.1, fun c hc => hw.2 c ((mem_reorderForO2_iff cs c).mp hc)⟩
  backward w' hw' := ⟨w', fun _ _ => rfl, hw'.1, fun c hc => hw'.2 c ((mem_reorderForO2_iff cs c).mpr hc)⟩

/-! ## Multi-round `--O1` and `--O2` pipelines -/

/-- Score for `--O1`: prefers eliminating internal witnesses (`i > nFixed`) over
private inputs (`nPub < i ≤ nFixed`), which stay fixed in the compacted `.r1cs` prefix. -/
def scoreO1 (nFixed : ℕ) (i : ℕ) : ℕ × ℕ :=
  (if i ≤ nFixed then 1 else 0, 0)

/-- Multi-round `--O1` elimination loop (`len ≤ 2`: `x = 0`, `x = k`, `cx·x + cy·y + c = 0`). -/
def optO1Rounds (fb : ℕ → Bool) (nFixed : ℕ) : ℕ → List (Constraint F) → List (Constraint F)
  | 0, cs => cs
  | rounds + 1, cs =>
    let (cs', changed) := optRound fb (scoreO1 nFixed) (fun len _ => decide (len ≤ 2)) cs
    if changed then optO1Rounds fb nFixed rounds cs' else cs'

theorem optO1Rounds_equisat (fb : ℕ → Bool) (h0 : fb 0 = true) (nFixed : ℕ) :
    ∀ (rounds : ℕ) (cs : List (Constraint F)),
      Equisat (fun p => fb p = true) cs (optO1Rounds fb nFixed rounds cs)
  | 0, cs => Equisat.refl _ cs
  | rounds + 1, cs => by
    unfold optO1Rounds
    dsimp only
    split_ifs
    · exact (optRound_equisat fb h0 _ _ cs).trans (optO1Rounds_equisat fb h0 nFixed rounds _)
    · exact optRound_equisat fb h0 _ _ cs

/-- Fill-in guard for `--O2`: eliminates all linear constraints up to a generous
Markowitz fill-in budget (full linear elimination on Poseidon/CompConstant/etc., while
guarding against extreme quadratic fill-in on giant bit-level circuits). -/
def allowElimO2 (qOcc tOcc : Std.HashMap ℕ ℕ) (len x : ℕ) : Bool :=
  let q := qOcc.getD x 0
  let t := tOcc.getD x 0
  len ≤ 2 || t ≤ 1 || q == 0 || (len - 1) * (t - 1) ≤ 1024

/-- Large score penalty for private inputs (`nPub < i ≤ nFixed`) so `--O2` prefers
eliminating internal witnesses (which wire compaction actually removes) while still
eliminating a private input when it is the only non-public variable in a row (e.g. `#252`). -/
def prvInputScorePenalty : ℕ := 1000000

/-- Inner `--O2` sparse Gaussian elimination loop over pre-normalized rows with
length-bucket reordering and Markowitz pivot scoring. -/
def optO2Loop (fb : ℕ → Bool) (nFixed : ℕ) : ℕ → List (Constraint F) → List (Constraint F)
  | 0, cs => cs
  | rounds + 1, cs =>
    let ordered := reorderForO2 cs
    let (qOcc, tOcc) := countOccs ordered
    let score (i : ℕ) : ℕ × ℕ :=
      (qOcc.getD i 0 + (if i ≤ nFixed then prvInputScorePenalty else 0), tOcc.getD i 0)
    let (cs', changed) := optRound fb score (allowElimO2 qOcc tOcc) ordered
    if changed then optO2Loop fb nFixed rounds cs' else cs'

theorem optO2Loop_equisat (fb : ℕ → Bool) (h0 : fb 0 = true) (nFixed : ℕ) :
    ∀ (rounds : ℕ) (cs : List (Constraint F)),
      Equisat (fun p => fb p = true) cs (optO2Loop fb nFixed rounds cs)
  | 0, cs => Equisat.refl _ cs
  | rounds + 1, cs => by
    unfold optO2Loop
    dsimp only
    set ordered := reorderForO2 cs
    set occs := countOccs ordered
    set score : ℕ → ℕ × ℕ :=
      fun i => (occs.1.getD i 0 + (if i ≤ nFixed then prvInputScorePenalty else 0), occs.2.getD i 0)
    have hstep := (reorderForO2_equisat (fun p => fb p = true) cs).trans
      (optRound_equisat fb h0 score (allowElimO2 occs.1 occs.2) ordered)
    split_ifs
    · exact hstep.trans (optO2Loop_equisat fb h0 nFixed rounds _)
    · exact hstep

/-- Multi-round `--O2` sparse Gaussian elimination loop with upfront row normalization,
length-bucket reordering, and Markowitz pivot scoring. -/
def optO2Rounds (fb : ℕ → Bool) (nFixed : ℕ) (rounds : ℕ) (cs : List (Constraint F)) :
    List (Constraint F) :=
  match rounds with
  | 0 => cs
  | _ => optO2Loop fb nFixed rounds (normRows cs)

theorem optO2Rounds_equisat (fb : ℕ → Bool) (h0 : fb 0 = true) (nFixed : ℕ)
    (rounds : ℕ) (cs : List (Constraint F)) :
    Equisat (fun p => fb p = true) cs (optO2Rounds fb nFixed rounds cs) := by
  cases rounds with
  | zero => exact Equisat.refl _ cs
  | succ r =>
    exact (normRows_equisat _ cs).trans (optO2Loop_equisat fb h0 nFixed (r + 1) (normRows cs))

/-- Default maximum fixpoint rounds for R1CS optimization. -/
def defaultOptRounds : ℕ := 20

/-- **Certified R1CS optimizer.** Preserves all public signals `0 .. nPub`
(`nPub = nOutputs + nPubInputs`; private inputs `> nPub` may be eliminated).
`nFixed` (default `nPub`) marks the prefix kept by wire compaction (`nPub + nPrvInputs`)
so pivot selection prefers eliminating internal witnesses over private inputs when both
appear in a linear row. -/
def optimizeConstraints (level : OptLevel) (nPub : ℕ) (cs : List (Constraint F))
    (nFixed : ℕ := nPub) :
    List (Constraint F) :=
  match level with
  | .O0 => cs
  | .O1 => dedupConstraints (optO1Rounds (fun i => decide (i ≤ nPub)) nFixed defaultOptRounds cs)
  | .O2 => dedupConstraints (optO2Rounds (fun i => decide (i ≤ nPub)) nFixed defaultOptRounds cs)

/-- **Master soundness & completeness theorem for `optimizeConstraints`**: for every
`OptLevel` and every fixed-prefix hint `nFixed`, the optimized constraint list is `Equisat`
to the original with respect to all public signals `0 .. nPub`. -/
theorem optimizeConstraints_equisat (level : OptLevel) (nPub : ℕ) (cs : List (Constraint F))
    (nFixed : ℕ := nPub) :
    Equisat (fun s => s ≤ nPub) cs (optimizeConstraints level nPub cs nFixed) := by
  have hpred : (fun s => decide (s ≤ nPub) = true) = (fun s => s ≤ nPub) := by
    funext s; exact decide_eq_true_eq
  have h0 : decide (0 ≤ nPub) = true := decide_eq_true (Nat.zero_le nPub)
  cases level with
  | O0 => exact Equisat.refl _ cs
  | O1 =>
    have h1 := optO1Rounds_equisat (fun i => decide (i ≤ nPub)) h0 nFixed defaultOptRounds cs
    rw [hpred] at h1
    exact h1.trans (dedupConstraints_equisat _ _)
  | O2 =>
    have h1 := optO2Rounds_equisat (fun i => decide (i ≤ nPub)) h0 nFixed defaultOptRounds cs
    rw [hpred] at h1
    exact h1.trans (dedupConstraints_equisat _ _)

/-! ## Certified wire compaction (`compactWires`) -/

/-- Result of compacting surviving R1CS wire indices into a dense range `0 .. nVars - 1`. -/
structure CompactResult (F : Type) where
  constraints : List (Constraint F)
  nVars : ℕ
  /-- Maps each compacted wire `i < nVars` to its original signal index (`wire2label`). -/
  wireToOrig : Array ℕ

/-- State of the single-pass wire-compaction scan. -/
structure CompactState where
  wireToOrig : Array ℕ
  origToWire : Std.HashMap ℕ ℕ

/-- Record one occurring signal `s` during wire compaction.
Fixed prefix signals `s ≤ nFixed` remain at identity; surviving signals `s > nFixed`
are assigned the next dense wire index in order of first appearance. -/
def compactAddSig (nFixed : ℕ) (st : CompactState) (s : ℕ) : CompactState :=
  if s ≤ nFixed then st
  else if st.origToWire.contains s then st
  else
    let w := st.wireToOrig.size
    { wireToOrig := st.wireToOrig.push s
      origToWire := st.origToWire.insert s w }

def compactAddLC (nFixed : ℕ) (st : CompactState) (lc : LinComb F) : CompactState :=
  lc.foldl (fun acc (s, _) => compactAddSig nFixed acc s) st

def compactAddConstraint (nFixed : ℕ) (st : CompactState) : Constraint F → CompactState
  | (a, b, c) => compactAddLC nFixed (compactAddLC nFixed (compactAddLC nFixed st a) b) c

/-- Initial compaction state keeping `0 .. nFixed` fixed at identity. -/
def compactInit (nFixed : ℕ) : CompactState :=
  { wireToOrig := Array.range (nFixed + 1), origToWire := ∅ }

/-- **Wire compaction**: keeps signals `0 .. nFixed` (`nFixed = nOutputs + nPubInputs + nPrvInputs`)
fixed at identity and packs all surviving constraint wires `s > nFixed` densely into
`nFixed + 1 .. nVars - 1`, returning the renumbered constraints, compacted `nVars`,
and the `wireToOrig` table (for `.r1cs` Section 3 `wire2label` and WASM `getWitness`). -/
def compactWires (nFixed : ℕ) (cs : List (Constraint F)) : CompactResult F :=
  let st := cs.foldl (compactAddConstraint nFixed) (compactInit nFixed)
  let f (s : ℕ) : ℕ := if s ≤ nFixed then s else st.origToWire.getD s s
  { constraints := renumberConstraints f cs
    nVars := st.wireToOrig.size
    wireToOrig := st.wireToOrig }

/-- Invariant of `CompactState` during the single-pass wire-compaction scan. -/
structure CompactInv (nFixed : ℕ) (st : CompactState) : Prop where
  fixedLen : nFixed + 1 ≤ st.wireToOrig.size
  fixedId : ∀ i, i ≤ nFixed → st.wireToOrig[i]? = some i
  inv : ∀ (s w : ℕ), st.origToWire[s]? = some w → w < st.wireToOrig.size ∧ st.wireToOrig[w]? = some s
  gtFixed : ∀ (s w : ℕ), st.origToWire[s]? = some w → nFixed < s

private theorem compactInv_init (nFixed : ℕ) : CompactInv nFixed (compactInit nFixed) where
  fixedLen := by simp [compactInit]
  fixedId i hi := by
    simp only [compactInit, Array.getElem?_eq_getElem (by simp; omega : i < (Array.range (nFixed + 1)).size),
      Array.getElem_range]
  inv _ _ h := by simp [compactInit] at h
  gtFixed _ _ h := by simp [compactInit] at h

private theorem compactAddSig_inv (nFixed : ℕ) {st : CompactState} (hinv : CompactInv nFixed st)
    (s : ℕ) :
    CompactInv nFixed (compactAddSig nFixed st s) ∧
    (∀ (k w : ℕ), st.origToWire[k]? = some w → (compactAddSig nFixed st s).origToWire[k]? = some w) ∧
    (nFixed < s → ∃ w, (compactAddSig nFixed st s).origToWire[s]? = some w) := by
  unfold compactAddSig
  split_ifs with hle hmem
  · refine ⟨hinv, fun _ _ h => h, fun hgt => by omega⟩
  · refine ⟨hinv, fun _ _ h => h, fun _ => ?_⟩
    rw [Std.HashMap.contains_eq_isSome_getElem?] at hmem
    cases hs : st.origToWire[s]? with
    | none => simp [hs] at hmem
    | some w => exact ⟨w, rfl⟩
  · have hnone : st.origToWire[s]? = none := by
      rw [Std.HashMap.contains_eq_isSome_getElem?] at hmem
      cases hs : st.origToWire[s]? with
      | none => rfl
      | some w => simp [hs] at hmem
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨by simp; have := hinv.fixedLen; omega, ?_, ?_, ?_⟩
      · intro i hi
        have hlt : i < st.wireToOrig.size := by have := hinv.fixedLen; omega
        rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
        exact hinv.fixedId i hi
      · intro k w hk
        rw [Std.HashMap.getElem?_insert] at hk
        by_cases hsk : s = k
        · subst hsk
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          refine ⟨by simp, by rw [Array.getElem?_push_size]⟩
        · simp only [beq_false_of_ne hsk, Bool.false_eq_true, ↓reduceIte] at hk
          obtain ⟨hlt, hget⟩ := hinv.inv k w hk
          refine ⟨by simp; omega, by rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt, hget]⟩
      · intro k w hk
        rw [Std.HashMap.getElem?_insert] at hk
        by_cases hsk : s = k
        · subst hsk; omega
        · simp only [beq_false_of_ne hsk, Bool.false_eq_true, ↓reduceIte] at hk
          exact hinv.gtFixed k w hk
    · intro k w hk
      have hsk : s ≠ k := by
        rintro rfl
        rw [hnone] at hk
        cases hk
      rw [Std.HashMap.getElem?_insert, beq_false_of_ne hsk]
      exact hk
    · intro _
      refine ⟨st.wireToOrig.size, ?_⟩
      simp

omit [FiniteField F] in
private theorem compactAddLC_inv (nFixed : ℕ) (lc : LinComb F) {st : CompactState}
    (hinv : CompactInv nFixed st) :
    CompactInv nFixed (compactAddLC nFixed st lc) ∧
    (∀ (k w : ℕ), st.origToWire[k]? = some w → (compactAddLC nFixed st lc).origToWire[k]? = some w) ∧
    (∀ s, LinComb.OccursIn s lc → nFixed < s → ∃ w, (compactAddLC nFixed st lc).origToWire[s]? = some w) := by
  induction lc generalizing st with
  | nil => exact ⟨hinv, fun _ _ h => h, fun _ ⟨_, h⟩ _ => by simp at h⟩
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    obtain ⟨hinv1, hmono1, hmem1⟩ := compactAddSig_inv nFixed hinv i
    obtain ⟨hinv2, hmono2, hmem2⟩ := ih hinv1
    refine ⟨hinv2, fun k w hk => hmono2 k w (hmono1 k w hk), fun s ⟨d, hd⟩ hgt => ?_⟩
    rcases List.mem_cons.mp hd with heq | htl
    · injection heq with hsi _
      subst hsi
      obtain ⟨w, hw⟩ := hmem1 hgt
      exact ⟨w, hmono2 s w hw⟩
    · exact hmem2 s ⟨d, htl⟩ hgt

omit [FiniteField F] in
private theorem compactAddConstraint_inv (nFixed : ℕ) (con : Constraint F) {st : CompactState}
    (hinv : CompactInv nFixed st) :
    CompactInv nFixed (compactAddConstraint nFixed st con) ∧
    (∀ (k w : ℕ), st.origToWire[k]? = some w →
      (compactAddConstraint nFixed st con).origToWire[k]? = some w) ∧
    (∀ s, Constraint.OccursIn s con → nFixed < s →
      ∃ w, (compactAddConstraint nFixed st con).origToWire[s]? = some w) := by
  rcases con with ⟨a, b, c⟩
  obtain ⟨ha1, ha2, ha3⟩ := compactAddLC_inv nFixed a hinv
  obtain ⟨hb1, hb2, hb3⟩ := compactAddLC_inv nFixed b ha1
  obtain ⟨hc1, hc2, hc3⟩ := compactAddLC_inv nFixed c hb1
  refine ⟨hc1, fun k w hk => hc2 k w (hb2 k w (ha2 k w hk)), fun s hs hgt => ?_⟩
  rcases hs with ha | hb | hc
  · obtain ⟨w, hw⟩ := ha3 s ha hgt
    exact ⟨w, hc2 s w (hb2 s w hw)⟩
  · obtain ⟨w, hw⟩ := hb3 s hb hgt
    exact ⟨w, hc2 s w hw⟩
  · exact hc3 s hc hgt

omit [FiniteField F] in
private theorem foldl_compactAddConstraint_inv (nFixed : ℕ) (cs : List (Constraint F))
    {st : CompactState} (hinv : CompactInv nFixed st) :
    CompactInv nFixed (cs.foldl (compactAddConstraint nFixed) st) ∧
    (∀ (k w : ℕ), st.origToWire[k]? = some w →
      (cs.foldl (compactAddConstraint nFixed) st).origToWire[k]? = some w) ∧
    (∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → nFixed < s →
      ∃ w, (cs.foldl (compactAddConstraint nFixed) st).origToWire[s]? = some w) := by
  induction cs generalizing st with
  | nil => exact ⟨hinv, fun _ _ h => h, fun _ h => by simp at h⟩
  | cons hd tl ih =>
    obtain ⟨h1, hmono1, hmem1⟩ := compactAddConstraint_inv nFixed hd hinv
    obtain ⟨h2, hmono2, hmem2⟩ := ih h1
    refine ⟨h2, fun k w hk => hmono2 k w (hmono1 k w hk), fun c hc s hs hgt => ?_⟩
    rcases List.mem_cons.mp hc with rfl | htl
    · obtain ⟨w, hw⟩ := hmem1 s hs hgt
      exact ⟨w, hmono2 s w hw⟩
    · exact hmem2 c htl s hs hgt

omit [FiniteField F] in
theorem compactWires_wireToOrig_size (nFixed : ℕ) (cs : List (Constraint F)) :
    (compactWires nFixed cs).wireToOrig.size = (compactWires nFixed cs).nVars := rfl

omit [FiniteField F] in
theorem compactWires_prefix_id (nFixed : ℕ) (cs : List (Constraint F)) {i : ℕ} (hi : i ≤ nFixed) :
    (compactWires nFixed cs).wireToOrig.getD i i = i := by
  have hinv := (foldl_compactAddConstraint_inv nFixed cs (compactInv_init nFixed)).1
  unfold compactWires
  dsimp only
  rw [Array.getD_eq_getD_getElem?, hinv.fixedId i hi]
  rfl

/-- Forward witness-map soundness: pulling back any satisfying witness `w` through the
`wireToOrig` table (`fun i => w (wireToOrig.getD i i)`, matching WASM `getWitness(i) = signal[wireToOrig[i]]`)
satisfies the compacted R1CS constraints. -/
theorem compactWires_forward_witness (nFixed : ℕ) (cs : List (Constraint F))
    {w : ℕ → F} (hw : Sat w cs) :
    Sat (fun i => w ((compactWires nFixed cs).wireToOrig.getD i i))
      (compactWires nFixed cs).constraints := by
  obtain ⟨hinv, _, hall⟩ := foldl_compactAddConstraint_inv nFixed cs (compactInv_init nFixed)
  set st := cs.foldl (compactAddConstraint nFixed) (compactInit nFixed)
  set f : ℕ → ℕ := fun s => if s ≤ nFixed then s else st.origToWire.getD s s
  set g : ℕ → ℕ := fun i => st.wireToOrig.getD i i
  have hg0 : g 0 = 0 := by
    simp only [g, Array.getD_eq_getD_getElem?, hinv.fixedId 0 (Nat.zero_le _), Option.getD_some]
  have hleft : ∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → g (f s) = s := by
    intro c hc s hs
    by_cases hle : s ≤ nFixed
    · simp only [f, hle, ↓reduceIte, g, Array.getD_eq_getD_getElem?, hinv.fixedId s hle, Option.getD_some]
    · have hgt : nFixed < s := by omega
      obtain ⟨wIdx, hwIdx⟩ := hall c hc s hs hgt
      obtain ⟨_, hget⟩ := hinv.inv s wIdx hwIdx
      have hgetD : st.origToWire.getD s s = wIdx := by
        rw [Std.HashMap.getD_eq_getD_getElem?, hwIdx]; rfl
      simp only [f, hle, ↓reduceIte, hgetD, g, Array.getD_eq_getD_getElem?, hget, Option.getD_some]
  exact sat_renumberConstraints_of_leftInv hg0 hleft hw

/-- **Equisatisfiability of wire compaction**: for any `nPub ≤ nFixed`, `compactWires nFixed cs`
is `RenumberEquisat` to `cs` on all public signals `0 .. nPub`. -/
theorem compactWires_equisat (nPub nFixed : ℕ) (hPub : nPub ≤ nFixed) (cs : List (Constraint F)) :
    RenumberEquisat (fun s => s ≤ nPub) cs (compactWires nFixed cs).constraints := by
  obtain ⟨hinv, _, hall⟩ := foldl_compactAddConstraint_inv nFixed cs (compactInv_init nFixed)
  set st := cs.foldl (compactAddConstraint nFixed) (compactInit nFixed)
  set f : ℕ → ℕ := fun s => if s ≤ nFixed then s else st.origToWire.getD s s
  set g : ℕ → ℕ := fun i => st.wireToOrig.getD i i
  have hfP : ∀ p, p ≤ nPub → f p = p := fun p hp => by
    simp only [f, show p ≤ nFixed by omega, ↓reduceIte]
  have hgP : ∀ p, p ≤ nPub → g p = p := fun p hp => by
    simp only [g, Array.getD_eq_getD_getElem?, hinv.fixedId p (by omega), Option.getD_some]
  have hleft : ∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → g (f s) = s := by
    intro c hc s hs
    by_cases hle : s ≤ nFixed
    · simp only [f, hle, ↓reduceIte, g, Array.getD_eq_getD_getElem?, hinv.fixedId s hle, Option.getD_some]
    · have hgt : nFixed < s := by omega
      obtain ⟨wIdx, hwIdx⟩ := hall c hc s hs hgt
      obtain ⟨_, hget⟩ := hinv.inv s wIdx hwIdx
      have hgetD : st.origToWire.getD s s = wIdx := by
        rw [Std.HashMap.getD_eq_getD_getElem?, hwIdx]; rfl
      simp only [f, hle, ↓reduceIte, hgetD, g, Array.getD_eq_getD_getElem?, hget, Option.getD_some]
  exact renumber_equisat f g cs (hfP 0 (Nat.zero_le _)) (hgP 0 (Nat.zero_le _)) hfP hgP hleft

end Backends.Circom
