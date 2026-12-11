/-
Certified R1CS constraint optimization (`--O0` / `--O1` / `--O2`) and monotone
wire compaction (`compactWires`), proved equisatisfiable on public signals.
-/
module

public import Clean.Backends.Circom.R1CSSemantics
public import Clean.Utils.LinearElim
public import Std.Data.HashMap
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Backends.Circom

open Clean.LinearElim

variable {F : Type} [FiniteField F]

/-! ## Optimization levels -/

/-- R1CS constraint optimization level, mirroring Circom's `--O0` / `--O1` / `--O2`. -/
inductive OptLevel where
  | O0
  | O1
  | O2
  deriving Repr, DecidableEq, Inhabited

/-! ## Row normalization and substitution -/

private theorem evalLC_eq_evalTerms (w : ℕ → F) (lc : LinComb F) :
    evalLC w lc = evalTerms w lc := rfl

/-- Canonical form of `(a, b, c)` where `a, b, c` are `TermsWF`: folds zero or constant
factors (`[(0, k)]`) into `([], [], lc)` while preserving `TermsWF`. -/
def normRow (a b c : LinComb F) : Constraint F :=
  if a.isEmpty || b.isEmpty then ([], [], c)
  else match isConstLC a with
    | some k => ([], [], mergeTerms c (scaleTerms (-k) b))
    | none => match isConstLC b with
      | some k => ([], [], mergeTerms c (scaleTerms (-k) a))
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
      simp only [Constraint.Holds, evalLC_eq_evalTerms, evalTerms_mergeTerms, evalTerms_scaleTerms,
        evalTerms_cons, evalTerms_nil, h0, mul_one, add_zero, zero_mul]
      constructor <;> intro h <;> linear_combination h
    | none =>
      cases hkb : isConstLC b with
      | some k =>
        obtain rfl := isConstLC_eq_some hkb
        simp only [Constraint.Holds, evalLC_eq_evalTerms, evalTerms_mergeTerms, evalTerms_scaleTerms,
          evalTerms_cons, evalTerms_nil, h0, mul_one, add_zero, zero_mul]
        constructor <;> intro h <;> linear_combination h
      | none => exact Iff.rfl

theorem normRow_wf {a b c : LinComb F} (ha : TermsWF a) (hb : TermsWF b) (hc : TermsWF c) :
    TermsWF (normRow a b c).1 ∧ TermsWF (normRow a b c).2.1 ∧ TermsWF (normRow a b c).2.2 := by
  unfold normRow
  split_ifs
  · exact ⟨termsWF_nil, termsWF_nil, hc⟩
  · cases hka : isConstLC a with
    | some k => exact ⟨termsWF_nil, termsWF_nil, termsWF_mergeTerms hc (termsWF_scaleTerms (-k) hb)⟩
    | none =>
      cases hkb : isConstLC b with
      | some k => exact ⟨termsWF_nil, termsWF_nil, termsWF_mergeTerms hc (termsWF_scaleTerms (-k) ha)⟩
      | none => exact ⟨ha, hb, hc⟩

theorem occursIn_normRow {a b c : LinComb F} {P : ℕ → Prop}
    (ha : ∀ u ∈ keys a, P u) (hb : ∀ u ∈ keys b, P u) (hc : ∀ u ∈ keys c, P u)
    {s : ℕ} (hs : Constraint.OccursIn s (normRow a b c)) : P s := by
  have mem_of_occ : ∀ {lc : LinComb F}, LinComb.OccursIn s lc → s ∈ keys lc :=
    fun ⟨k, hk⟩ => mem_keys.mpr ⟨k, hk⟩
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
      · rcases mem_keys_mergeTerms c (scaleTerms (-k) b) (mem_of_occ h) with h1 | h2
        · exact hc s h1
        · exact hb s (keys_scaleTerms_subset (-k) b h2)
    | none =>
      rw [hka] at hs
      cases hkb : isConstLC b with
      | some k =>
        rw [hkb] at hs
        rcases hs with ⟨_, h⟩ | ⟨_, h⟩ | h
        · simp at h
        · simp at h
        · rcases mem_keys_mergeTerms c (scaleTerms (-k) a) (mem_of_occ h) with h1 | h2
          · exact hc s h1
          · exact ha s (keys_scaleTerms_subset (-k) a h2)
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
def substRow (m : Std.HashMap ℕ (Aff F)) (fuel : ℕ) : Constraint F → Constraint F
  | (a, b, c) =>
    normRow
      (resolveLC m fuel (substLC1 m a))
      (resolveLC m fuel (substLC1 m b))
      (resolveLC m fuel (substLC1 m c))

theorem holds_substRow {w : ℕ → F} {m : Std.HashMap ℕ (Aff F)}
    (h0 : w 0 = 1) (hm : RespectsMap w m) (hz : ZeroConstMap m) (fuel : ℕ) (con : Constraint F) :
    Constraint.Holds w (substRow m fuel con) ↔ Constraint.Holds w con := by
  rcases con with ⟨a, b, c⟩
  unfold substRow
  rw [holds_normRow h0]
  simp only [evalLC_eq_evalTerms, evalTerms_resolveLC hm hz, evalTerms_substLC1 hm hz]
  rfl

theorem substRow_wf {m : Std.HashMap ℕ (Aff F)}
    (hwf : ∀ (x : ℕ) (r : Aff F), m[x]? = some r → AffWF r) (fuel : ℕ) (con : Constraint F) :
    TermsWF (substRow m fuel con).1 ∧ TermsWF (substRow m fuel con).2.1 ∧ TermsWF (substRow m fuel con).2.2 := by
  rcases con with ⟨a, b, c⟩
  exact normRow_wf
    (termsWF_resolveLC hwf fuel (termsWF_substLC1 hwf a))
    (termsWF_resolveLC hwf fuel (termsWF_substLC1 hwf b))
    (termsWF_resolveLC hwf fuel (termsWF_substLC1 hwf c))

theorem substRow_resolveAll_not_occurs {steps : List (ℕ × Aff F)} (hacyc : Acyclic steps)
    (con : Constraint F) {s : ℕ} (hs : Constraint.OccursIn s (substRow (resolveAll steps) 0 con)) :
    ∀ y ry, (y, ry) ∈ steps → y ≠ s := by
  rcases con with ⟨a, b, c⟩
  exact occursIn_normRow
    (fun _ hu => substLC1_resolveAll_not_mem hacyc a hu)
    (fun _ hu => substLC1_resolveAll_not_mem hacyc b hu)
    (fun _ hu => substLC1_resolveAll_not_mem hacyc c hu) hs

/-! ## Markowitz occurrence counting and row classification -/

/-- Single O(nnz) scan counting quadratic and total constraint occurrences per signal. -/
def countOccs (cs : List (Constraint F)) : Std.HashMap ℕ ℕ × Std.HashMap ℕ ℕ :=
  let bump (m : Std.HashMap ℕ ℕ) (lc : LinComb F) : Std.HashMap ℕ ℕ :=
    lc.foldl (fun acc (i, _) => acc.insert i (acc.getD i 0 + 1)) m
  cs.foldl (fun (qOcc, tOcc) (a, b, c) =>
    let tOcc := bump (bump (bump tOcc a) b) c
    if a.isEmpty || b.isEmpty || (isConstLC a).isSome || (isConstLC b).isSome then (qOcc, tOcc)
    else (bump (bump (bump qOcc a) b) c, tOcc)) (∅, ∅)

inductive OptAction (F : Type) where
  | drop
  | subst (x : ℕ) (r : Aff F)
  | keep

/-- Non-constant signal count of a sorted `LinComb` (excludes signal `0`). -/
def nonConstLen (lc : LinComb F) : ℕ :=
  match lc with
  | (0, _) :: rest => rest.length
  | _ => lc.length

/-- Classify a normalized (`TermsWF`) constraint:
drop `([], [], [])`, keep constant contradictions `([], [], [(0, k)])`, solve linear rows
`([], [], lc)` for a non-forbidden pivot `x` when `allowElim (nonConstLen lc) x` holds,
or keep otherwise. -/
def classifyRow (fb : ℕ → Bool) (inMap : ℕ → Bool) (score : ℕ → ℕ × ℕ)
    (allowElim : ℕ → ℕ → Bool) : Constraint F → OptAction F
  | ([], [], []) => .drop
  | ([], [], [(0, _)]) => .keep
  | ([], [], lc) =>
    if lc.all (fun (i, _) => !inMap i) then
      match solvePivot fb score 0 lc with
      | some (x, r) => if allowElim (nonConstLen lc) x then .subst x r else .keep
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
    cases hp : solvePivot fb score 0 [(i + 1, ci)] with
    | none => rw [hp] at h; cases h
    | some p => rw [hp] at h; dsimp only at h; split_ifs at h
  | [], [], p1 :: p2 :: rest =>
    simp only [classifyRow] at h
    split_ifs at h
    cases hp : solvePivot fb score 0 (p1 :: p2 :: rest) with
    | none => rw [hp] at h; cases h
    | some p => rw [hp] at h; dsimp only at h; split_ifs at h
  | _ :: _, _, _ => cases h
  | [], _ :: _, _ => cases h

private theorem classifyRow_subst_lc {fb inMap : ℕ → Bool} {score : ℕ → ℕ × ℕ}
    {allowElim : ℕ → ℕ → Bool} {lc : LinComb F} {x : ℕ} {r : Aff F}
    (hlc : TermsWF lc)
    (h : (if lc.all (fun (i, _) => !inMap i) then
        match solvePivot fb score 0 lc with
        | some (x, r) => if allowElim (nonConstLen lc) x then OptAction.subst x r else .keep
        | none => .keep
      else .keep) = .subst x r) :
    fb x = false ∧ inMap x = false ∧ x ∉ keys r.2 ∧
    (∀ i ∈ keys r.2, inMap i = false) ∧ AffWF r ∧ r.1 = 0 ∧
    (∀ w : ℕ → F, Constraint.Holds w ([], [], lc) ↔ w x = evalAff w r) := by
  split_ifs at h with hall
  cases hp : solvePivot fb score 0 lc with
  | none => rw [hp] at h; cases h
  | some p =>
    obtain ⟨y, ry⟩ := p
    rw [hp] at h
    dsimp only at h
    split_ifs at h with hallow
    injection h with hx hr
    subst hx; subst hr
    simp only [List.all_eq_true, Bool.not_eq_true'] at hall
    have hallK : ∀ i ∈ keys lc, inMap i = false := fun i hi => by
      obtain ⟨c, hic⟩ := mem_keys.mp hi
      exact hall (i, c) hic
    obtain ⟨hfb, hinx, hxr, hr_not_in, hrWF, hr0, heq⟩ := solvePivot_spec hlc hallK hp
    refine ⟨hfb, hinx, hxr, hr_not_in, hrWF, hr0 rfl, fun w => ?_⟩
    have hw := heq w
    simp only [zero_add] at hw
    simp only [Constraint.Holds, evalLC_eq_evalTerms, evalTerms_nil, zero_mul]
    exact ⟨fun h0 => hw.mp h0.symm, fun hx => (hw.mpr hx).symm⟩

theorem classifyRow_subst {fb inMap : ℕ → Bool} {score : ℕ → ℕ × ℕ} {allowElim : ℕ → ℕ → Bool}
    {con : Constraint F} {x : ℕ} {r : Aff F}
    (hwf : TermsWF con.2.2) (h : classifyRow fb inMap score allowElim con = .subst x r) :
    fb x = false ∧ inMap x = false ∧ x ∉ keys r.2 ∧
    (∀ i ∈ keys r.2, inMap i = false) ∧ AffWF r ∧ r.1 = 0 ∧
    (∀ w : ℕ → F, Constraint.Holds w con ↔ w x = evalAff w r) := by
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

/-! ## Single optimization round -/

/-- State of one R1CS optimization round. -/
structure OptState (F : Type) where
  map : Std.HashMap ℕ (Aff F) := ∅
  /-- Eliminated signals in newest-first order. -/
  steps : List (ℕ × Aff F) := []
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
    let resolved := resolveAll st.steps
    (st.kept.reverse.map (substRow resolved 0), true)

/-- Fold invariant for one R1CS optimization round. -/
structure OptInv (fb : ℕ → Bool) (pre : List (Constraint F)) (st : OptState F) : Prop where
  elim : ElimInv fb st.map st.steps
  zeroConst : ∀ x r, (x, r) ∈ st.steps → r.1 = 0
  fwd : ∀ w : ℕ → F, Sat w pre →
    (∀ x r, (x, r) ∈ st.steps → w x = evalAff w r) ∧
    ∀ c ∈ st.kept, Constraint.Holds w c
  bwd : ∀ w : ℕ → F, w 0 = 1 →
    (∀ x r, (x, r) ∈ st.steps → w x = evalAff w r) →
    (∀ c ∈ st.kept, Constraint.Holds w c) →
    ∀ c ∈ pre, Constraint.Holds w c

theorem OptInv.zeroConstMap {fb : ℕ → Bool} {pre : List (Constraint F)} {st : OptState F}
    (hinv : OptInv fb pre st) : ZeroConstMap st.map :=
  fun x r hx => hinv.zeroConst x r (hinv.elim.mapSync x r hx)

theorem optInv_init (fb : ℕ → Bool) : OptInv fb [] ({} : OptState F) where
  elim := elimInv_empty fb
  zeroConst := fun _ _ h => by simp at h
  fwd := fun _ _ => ⟨fun _ _ h => by simp at h, fun _ h => by simp at h⟩
  bwd := fun _ _ _ _ _ h => by simp at h

theorem optStep_inv {fb : ℕ → Bool} {score : ℕ → ℕ × ℕ} {allowElim : ℕ → ℕ → Bool}
    {pre : List (Constraint F)} {st : OptState F} (hinv : OptInv fb pre st) (con : Constraint F) :
    OptInv fb (pre ++ [con]) (optStep fb score allowElim st con) := by
  set con' := substRow st.map optResolveFuel con
  have hcon'_wf : TermsWF con'.2.2 := (substRow_wf hinv.elim.mapWF optResolveFuel con).2.2
  have hiff : ∀ w : ℕ → F, w 0 = 1 →
      (∀ x r, (x, r) ∈ st.steps → w x = evalAff w r) →
      (Constraint.Holds w con' ↔ Constraint.Holds w con) :=
    fun w h0 hsteps => holds_substRow h0 (hinv.elim.respectsMap hsteps) hinv.zeroConstMap optResolveFuel con
  unfold optStep
  dsimp only
  cases hcl : classifyRow fb st.map.contains score allowElim con' with
  | drop =>
    dsimp only
    refine ⟨hinv.elim, hinv.zeroConst, ?_, ?_⟩
    · intro w hw
      exact hinv.fwd w (sat_append_singleton.mp hw).1
    · intro w h0 hsteps hk d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hinv.bwd w h0 hsteps hk d hd
      · rw [List.mem_singleton.mp hd]
        exact (hiff w h0 hsteps).mp (classifyRow_drop hcl w)
  | subst x r =>
    dsimp only
    obtain ⟨hfx, hinx, hxr, hr_not_in, hrWF, hr0, hcx⟩ := classifyRow_subst hcon'_wf hcl
    refine ⟨hinv.elim.insert hfx hinx hxr hr_not_in hrWF, ?_, ?_, ?_⟩
    · intro z rz hz
      rcases List.mem_cons.mp hz with heq | hmem
      · injection heq with _ hrz; subst hrz; exact hr0
      · exact hinv.zeroConst z rz hmem
    · intro w hw
      obtain ⟨hw1, hwc⟩ := sat_append_singleton.mp hw
      obtain ⟨hsteps, hk⟩ := hinv.fwd w hw1
      have hxeq : w x = evalAff w r := (hcx w).mp ((hiff w hw1.1 hsteps).mpr hwc)
      refine ⟨fun z rz hz => ?_, hk⟩
      rcases List.mem_cons.mp hz with heq | hmem
      · injection heq with hzx hrz; subst hzx; subst hrz; exact hxeq
      · exact hsteps z rz hmem
    · intro w h0 hsteps hk d hd
      have hsteps' : ∀ z rz, (z, rz) ∈ st.steps → w z = evalAff w rz :=
        fun z rz hz => hsteps z rz (List.mem_cons_of_mem _ hz)
      have hxeq : w x = evalAff w r := hsteps x r (List.mem_cons_self ..)
      rcases List.mem_append.mp hd with hd | hd
      · exact hinv.bwd w h0 hsteps' hk d hd
      · rw [List.mem_singleton.mp hd]
        exact (hiff w h0 hsteps').mp ((hcx w).mpr hxeq)
  | keep =>
    dsimp only
    refine ⟨hinv.elim, hinv.zeroConst, ?_, ?_⟩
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
  · have hzRes : ZeroConstMap (resolveAll st.steps) := zeroConst_resolveAll hinv.zeroConst
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hsteps, hk⟩ := hinv.fwd w hw
      have hres : RespectsMap w (resolveAll st.steps) := respects_resolveAll hsteps
      refine ⟨hw.1, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      exact (holds_substRow hw.1 hres hzRes 0 c).mpr (hk c (List.mem_reverse.mp hc))
    · intro w' hw'
      set w := extendAcyclic w' st.steps
      have hagree : ∀ p, fb p = true → w p = w' p :=
        fun _ hp => hinv.elim.extend_agree w' hp
      have hw0 : w 0 = 1 := (hagree 0 h0).trans hw'.1
      have hsteps : ∀ x r, (x, r) ∈ st.steps → w x = evalAff w r :=
        respects_extendAcyclic hinv.elim.acyclic w'
      have hres : RespectsMap w (resolveAll st.steps) := respects_resolveAll hsteps
      refine ⟨w, hagree, hw0, hinv.bwd w hw0 hsteps ?_⟩
      intro c hc
      have h1 : Constraint.Holds w' (substRow (resolveAll st.steps) 0 c) :=
        hw'.2 _ (List.mem_map.mpr ⟨c, List.mem_reverse.mpr hc, rfl⟩)
      have h2 : Constraint.Holds w (substRow (resolveAll st.steps) 0 c) := by
        refine (holds_congr fun s hs => ?_).mpr h1
        exact extendAcyclic_of_not_mem w' st.steps
          (substRow_resolveAll_not_occurs hinv.elim.acyclic c hs)
      exact (holds_substRow hw0 hres hzRes 0 c).mp h2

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

/-- Collector state for gathering unique surviving signals `s > nFixed` before sorting. -/
structure SigCollectState where
  seen : Std.HashSet ℕ
  sigs : List ℕ

/-- Record one occurring signal `s` if `s > nFixed` and not yet seen. -/
def collectSig (nFixed : ℕ) (st : SigCollectState) (s : ℕ) : SigCollectState :=
  if s ≤ nFixed then st
  else if st.seen.contains s then st
  else { seen := st.seen.insert s, sigs := s :: st.sigs }

def collectLC (nFixed : ℕ) (st : SigCollectState) (lc : LinComb F) : SigCollectState :=
  lc.foldl (fun acc (s, _) => collectSig nFixed acc s) st

def collectConstraint (nFixed : ℕ) (st : SigCollectState) : Constraint F → SigCollectState
  | (a, b, c) => collectLC nFixed (collectLC nFixed (collectLC nFixed st a) b) c

/-- Record one occurring signal `s` during wire compaction.
Fixed prefix signals `s ≤ nFixed` remain at identity; surviving signals `s > nFixed`
are assigned the next dense wire index. -/
def compactAddSig (nFixed : ℕ) (st : CompactState) (s : ℕ) : CompactState :=
  if s ≤ nFixed then st
  else if st.origToWire.contains s then st
  else
    let w := st.wireToOrig.size
    { wireToOrig := st.wireToOrig.push s
      origToWire := st.origToWire.insert s w }

/-- Initial compaction state keeping `0 .. nFixed` fixed at identity. -/
def compactInit (nFixed : ℕ) : CompactState :=
  { wireToOrig := Array.range (nFixed + 1), origToWire := ∅ }

/-- **Monotone wire compaction**: keeps signals `0 .. nFixed`
(`nFixed = nOutputs + nPubInputs + nPrvInputs`) fixed at identity and packs all
surviving constraint wires `s > nFixed` densely into `nFixed + 1 .. nVars - 1`
in **strictly ascending original-signal order**. Because the renumbering `f` is
strictly monotone on occurring signals, sorted R1CS linear combinations remain
sorted in ascending wire order (as required by the `r1csfile` specification) and
`wireToOrig` (`wire2label`) is strictly ascending. -/
def compactWires (nFixed : ℕ) (cs : List (Constraint F)) : CompactResult F :=
  let collected := cs.foldl (collectConstraint nFixed) { seen := ∅, sigs := [] }
  let sorted := collected.sigs.mergeSort (· ≤ ·)
  let st := sorted.foldl (compactAddSig nFixed) (compactInit nFixed)
  let f (s : ℕ) : ℕ := if s ≤ nFixed then s else st.origToWire.getD s s
  { constraints := renumberConstraints f cs
    nVars := st.wireToOrig.size
    wireToOrig := st.wireToOrig }

/-- Invariant of `SigCollectState`: every signal marked `seen` is in `sigs`. -/
private def SigCollectInv (st : SigCollectState) : Prop :=
  ∀ s, st.seen.contains s = true → s ∈ st.sigs

private theorem sigCollectInv_init : SigCollectInv { seen := ∅, sigs := [] } := by
  intro s hs
  simp at hs

private theorem collectSig_inv (nFixed : ℕ) {st : SigCollectState} (hinv : SigCollectInv st)
    (s : ℕ) :
    SigCollectInv (collectSig nFixed st s) ∧
    (∀ k ∈ st.sigs, k ∈ (collectSig nFixed st s).sigs) ∧
    (nFixed < s → s ∈ (collectSig nFixed st s).sigs) := by
  unfold collectSig
  split_ifs with hle hmem
  · exact ⟨hinv, fun _ h => h, fun hgt => by omega⟩
  · exact ⟨hinv, fun _ h => h, fun _ => hinv s hmem⟩
  · refine ⟨?_, fun _ hk => List.mem_cons_of_mem _ hk, fun _ => List.mem_cons_self ..⟩
    intro k hk
    rw [Std.HashSet.contains_insert] at hk
    by_cases hsk : s = k
    · subst hsk; exact List.mem_cons_self ..
    · simp only [beq_false_of_ne hsk, Bool.false_or] at hk
      exact List.mem_cons_of_mem _ (hinv k hk)

omit [FiniteField F] in
private theorem collectLC_inv (nFixed : ℕ) (lc : LinComb F) {st : SigCollectState}
    (hinv : SigCollectInv st) :
    SigCollectInv (collectLC nFixed st lc) ∧
    (∀ k ∈ st.sigs, k ∈ (collectLC nFixed st lc).sigs) ∧
    (∀ s, LinComb.OccursIn s lc → nFixed < s → s ∈ (collectLC nFixed st lc).sigs) := by
  induction lc generalizing st with
  | nil => exact ⟨hinv, fun _ h => h, fun _ ⟨_, h⟩ _ => by simp at h⟩
  | cons hd tl ih =>
    obtain ⟨i, c⟩ := hd
    obtain ⟨h1, hmono1, hmem1⟩ := collectSig_inv nFixed hinv i
    obtain ⟨h2, hmono2, hmem2⟩ := ih h1
    refine ⟨h2, fun k hk => hmono2 k (hmono1 k hk), fun s ⟨d, hd⟩ hgt => ?_⟩
    rcases List.mem_cons.mp hd with heq | htl
    · injection heq with hsi _
      subst hsi
      exact hmono2 s (hmem1 hgt)
    · exact hmem2 s ⟨d, htl⟩ hgt

omit [FiniteField F] in
private theorem collectConstraint_inv (nFixed : ℕ) (con : Constraint F) {st : SigCollectState}
    (hinv : SigCollectInv st) :
    SigCollectInv (collectConstraint nFixed st con) ∧
    (∀ k ∈ st.sigs, k ∈ (collectConstraint nFixed st con).sigs) ∧
    (∀ s, Constraint.OccursIn s con → nFixed < s → s ∈ (collectConstraint nFixed st con).sigs) := by
  rcases con with ⟨a, b, c⟩
  obtain ⟨ha1, ha2, ha3⟩ := collectLC_inv nFixed a hinv
  obtain ⟨hb1, hb2, hb3⟩ := collectLC_inv nFixed b ha1
  obtain ⟨hc1, hc2, hc3⟩ := collectLC_inv nFixed c hb1
  refine ⟨hc1, fun k hk => hc2 k (hb2 k (ha2 k hk)), fun s hs hgt => ?_⟩
  rcases hs with ha | hb | hc
  · exact hc2 s (hb2 s (ha3 s ha hgt))
  · exact hc2 s (hb3 s hb hgt)
  · exact hc3 s hc hgt

omit [FiniteField F] in
private theorem foldl_collectConstraint_inv (nFixed : ℕ) (cs : List (Constraint F))
    {st : SigCollectState} (hinv : SigCollectInv st) :
    SigCollectInv (cs.foldl (collectConstraint nFixed) st) ∧
    (∀ k ∈ st.sigs, k ∈ (cs.foldl (collectConstraint nFixed) st).sigs) ∧
    (∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → nFixed < s →
      s ∈ (cs.foldl (collectConstraint nFixed) st).sigs) := by
  induction cs generalizing st with
  | nil => exact ⟨hinv, fun _ h => h, fun _ h => by simp at h⟩
  | cons hd tl ih =>
    obtain ⟨h1, hmono1, hmem1⟩ := collectConstraint_inv nFixed hd hinv
    obtain ⟨h2, hmono2, hmem2⟩ := ih h1
    refine ⟨h2, fun k hk => hmono2 k (hmono1 k hk), fun c hc s hs hgt => ?_⟩
    rcases List.mem_cons.mp hc with rfl | htl
    · exact hmono2 s (hmem1 s hs hgt)
    · exact hmem2 c htl s hs hgt

/-- Invariant of `CompactState` during wire compaction. -/
structure CompactInv (nFixed : ℕ) (st : CompactState) : Prop where
  fixedLen : nFixed + 1 ≤ st.wireToOrig.size
  fixedId : ∀ i, i ≤ nFixed → st.wireToOrig[i]? = some i
  inv : ∀ (s w : ℕ), st.origToWire[s]? = some w → w < st.wireToOrig.size ∧ st.wireToOrig[w]? = some s
  gtFixed : ∀ (s w : ℕ), st.origToWire[s]? = some w → nFixed < s
  strictMono : ∀ (i j : ℕ) (hij : i < j) (hj : j < st.wireToOrig.size),
    st.wireToOrig[i]'(Nat.lt_trans hij hj) < st.wireToOrig[j]'hj
  seenBack : ∀ (w : ℕ) (hw : w < st.wireToOrig.size), nFixed < w →
    st.origToWire[st.wireToOrig[w]'hw]? = some w

private theorem compactInv_init (nFixed : ℕ) : CompactInv nFixed (compactInit nFixed) where
  fixedLen := by simp [compactInit]
  fixedId i hi := by
    simp only [compactInit, Array.getElem?_eq_getElem (by simp; omega : i < (Array.range (nFixed + 1)).size),
      Array.getElem_range]
  inv _ _ h := by simp [compactInit] at h
  gtFixed _ _ h := by simp [compactInit] at h
  strictMono i j hij hj := by
    simp only [compactInit, Array.getElem_range]
    exact hij
  seenBack w hw hgt := by
    simp only [compactInit, Array.size_range] at hw
    omega

private theorem compactAddSig_inv (nFixed : ℕ) {st : CompactState} (hinv : CompactInv nFixed st)
    (s : ℕ)
    (hge : ∀ (w : ℕ) (hw : w < st.wireToOrig.size), st.wireToOrig[w]'hw ≤ s) :
    CompactInv nFixed (compactAddSig nFixed st s) ∧
    (∀ (k w : ℕ), st.origToWire[k]? = some w → (compactAddSig nFixed st s).origToWire[k]? = some w) ∧
    (nFixed < s → ∃ w, (compactAddSig nFixed st s).origToWire[s]? = some w) ∧
    (∀ (w : ℕ) (hw : w < (compactAddSig nFixed st s).wireToOrig.size),
      (compactAddSig nFixed st s).wireToOrig[w]'hw ≤ s) := by
  unfold compactAddSig
  split_ifs with hle hmem
  · exact ⟨hinv, fun _ _ h => h, fun hgt => by omega, hge⟩
  · refine ⟨hinv, fun _ _ h => h, fun _ => ?_, hge⟩
    rw [Std.HashMap.contains_eq_isSome_getElem?] at hmem
    cases hs : st.origToWire[s]? with
    | none => simp [hs] at hmem
    | some w => exact ⟨w, rfl⟩
  · have hnone : st.origToWire[s]? = none := by
      rw [Std.HashMap.contains_eq_isSome_getElem?] at hmem
      cases hs : st.origToWire[s]? with
      | none => rfl
      | some w => simp [hs] at hmem
    have hltAll : ∀ (w : ℕ) (hw : w < st.wireToOrig.size), st.wireToOrig[w]'hw < s := by
      intro w hw
      have hle_w := hge w hw
      by_cases hwn : w ≤ nFixed
      · have hid := hinv.fixedId w hwn
        rw [Array.getElem?_eq_getElem hw, Option.some.injEq] at hid
        omega
      · have hne : st.wireToOrig[w]'hw ≠ s := by
          intro heq
          have hsb := hinv.seenBack w hw (by omega)
          rw [heq, hnone] at hsb
          cases hsb
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨by simp; have := hinv.fixedLen; omega, ?_, ?_, ?_, ?_, ?_⟩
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
      · intro i j hij hj
        rw [Array.size_push] at hj
        by_cases hjlt : j < st.wireToOrig.size
        · have hilt : i < st.wireToOrig.size := Nat.lt_trans hij hjlt
          rw [Array.getElem_push_lt hilt, Array.getElem_push_lt hjlt]
          exact hinv.strictMono i j hij hjlt
        · have hjeq : j = st.wireToOrig.size := by omega
          have hilt : i < st.wireToOrig.size := by omega
          subst hjeq
          rw [Array.getElem_push_lt hilt, Array.getElem_push_eq]
          exact hltAll i hilt
      · intro w hw hgt
        rw [Array.size_push] at hw
        by_cases hwlt : w < st.wireToOrig.size
        · rw [Array.getElem_push_lt hwlt]
          have hne : s ≠ st.wireToOrig[w]'hwlt := Nat.ne_of_gt (hltAll w hwlt)
          rw [Std.HashMap.getElem?_insert, beq_false_of_ne hne]
          exact hinv.seenBack w hwlt hgt
        · have hweq : w = st.wireToOrig.size := by omega
          subst hweq
          simp [Array.getElem_push_eq]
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
    · intro w hw
      rw [Array.size_push] at hw
      by_cases hwlt : w < st.wireToOrig.size
      · rw [Array.getElem_push_lt hwlt]
        exact hge w hwlt
      · have hweq : w = st.wireToOrig.size := by omega
        subst hweq
        rw [Array.getElem_push_eq]

private theorem foldl_compactAddSig_inv (nFixed : ℕ) (xs : List ℕ)
    {st : CompactState} (hinv : CompactInv nFixed st)
    (hsorted : xs.Pairwise (· ≤ ·))
    (hbound : ∀ x ∈ xs, ∀ (w : ℕ) (hw : w < st.wireToOrig.size), st.wireToOrig[w]'hw ≤ x) :
    CompactInv nFixed (xs.foldl (compactAddSig nFixed) st) ∧
    (∀ (k w : ℕ), st.origToWire[k]? = some w →
      (xs.foldl (compactAddSig nFixed) st).origToWire[k]? = some w) ∧
    (∀ s ∈ xs, nFixed < s →
      ∃ w, (xs.foldl (compactAddSig nFixed) st).origToWire[s]? = some w) := by
  induction xs generalizing st with
  | nil => exact ⟨hinv, fun _ _ h => h, fun _ h => by simp at h⟩
  | cons hd tl ih =>
    have ⟨hhead_le, htl_sorted⟩ := List.pairwise_cons.mp hsorted
    have hge_hd : ∀ (w : ℕ) (hw : w < st.wireToOrig.size), st.wireToOrig[w]'hw ≤ hd :=
      hbound hd (List.mem_cons_self ..)
    obtain ⟨h1, hmono1, hmem1, hle1⟩ := compactAddSig_inv nFixed hinv hd hge_hd
    have hbound1 : ∀ x ∈ tl, ∀ (w : ℕ) (hw : w < (compactAddSig nFixed st hd).wireToOrig.size),
        (compactAddSig nFixed st hd).wireToOrig[w]'hw ≤ x := fun x hx w hw =>
      Nat.le_trans (hle1 w hw) (hhead_le x hx)
    obtain ⟨h2, hmono2, hmem2⟩ := ih h1 htl_sorted hbound1
    refine ⟨h2, fun k w hk => hmono2 k w (hmono1 k w hk), fun s hs hgt => ?_⟩
    rcases List.mem_cons.mp hs with rfl | htl
    · obtain ⟨w, hw⟩ := hmem1 hgt
      exact ⟨w, hmono2 s w hw⟩
    · exact hmem2 s htl hgt

omit [FiniteField F] in
private theorem collectConstraint_all_gt (nFixed : ℕ) (cs : List (Constraint F))
    {st : SigCollectState} (hgt : ∀ s ∈ st.sigs, nFixed < s) :
    ∀ s ∈ (cs.foldl (collectConstraint nFixed) st).sigs, nFixed < s := by
  have hsig : ∀ (st : SigCollectState) (x : ℕ), (∀ s ∈ st.sigs, nFixed < s) →
      ∀ s ∈ (collectSig nFixed st x).sigs, nFixed < s := by
    intro st x h s hs
    unfold collectSig at hs
    split_ifs at hs with hle hmem
    · exact h s hs
    · exact h s hs
    · rcases List.mem_cons.mp hs with rfl | htl
      · omega
      · exact h s htl
  have hlc : ∀ (lc : LinComb F) (st : SigCollectState), (∀ s ∈ st.sigs, nFixed < s) →
      ∀ s ∈ (collectLC nFixed st lc).sigs, nFixed < s := by
    intro lc
    induction lc with
    | nil => intro st h; exact h
    | cons hd tl ih => intro st h; exact ih _ (hsig st hd.1 h)
  have hcon : ∀ (c : Constraint F) (st : SigCollectState), (∀ s ∈ st.sigs, nFixed < s) →
      ∀ s ∈ (collectConstraint nFixed st c).sigs, nFixed < s := by
    rintro ⟨a, b, c⟩ st h
    exact hlc c _ (hlc b _ (hlc a st h))
  induction cs generalizing st with
  | nil => exact hgt
  | cons hd tl ih => exact ih (hcon hd st hgt)

omit [FiniteField F] in
private theorem compactWires_state_inv (nFixed : ℕ) (cs : List (Constraint F)) :
    let collected := cs.foldl (collectConstraint nFixed) { seen := ∅, sigs := [] }
    let sorted := collected.sigs.mergeSort (· ≤ ·)
    let st := sorted.foldl (compactAddSig nFixed) (compactInit nFixed)
    CompactInv nFixed st ∧
    (∀ c ∈ cs, ∀ s, Constraint.OccursIn s c → nFixed < s →
      ∃ w, st.origToWire[s]? = some w) := by
  dsimp only
  set collected := cs.foldl (collectConstraint nFixed) { seen := ∅, sigs := [] }
  set sorted := collected.sigs.mergeSort (· ≤ ·)
  have hcoll := foldl_collectConstraint_inv nFixed cs sigCollectInv_init
  have hgt : ∀ s ∈ collected.sigs, nFixed < s :=
    collectConstraint_all_gt nFixed cs (fun _ h => by simp at h)
  have hsorted : sorted.Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by
        rcases Nat.le_total a b with h | h
        · simp [h]
        · simp [h])
      collected.sigs |>.imp (fun h => of_decide_eq_true h)
  have hbound : ∀ x ∈ sorted, ∀ (w : ℕ) (hw : w < (compactInit nFixed).wireToOrig.size),
      (compactInit nFixed).wireToOrig[w]'hw ≤ x := by
    intro x hx w hw
    have hxMem : x ∈ collected.sigs := (List.mem_mergeSort (l := collected.sigs)).mp hx
    have hxGt : nFixed < x := hgt x hxMem
    simp only [compactInit, Array.size_range] at hw
    simp only [compactInit, Array.getElem_range]
    omega
  obtain ⟨hinv, _, hmem⟩ := foldl_compactAddSig_inv nFixed sorted (compactInv_init nFixed) hsorted hbound
  refine ⟨hinv, fun c hc s hs hsGt => ?_⟩
  have hsColl : s ∈ collected.sigs := hcoll.2.2 c hc s hs hsGt
  have hsSort : s ∈ sorted := (List.mem_mergeSort (l := collected.sigs)).mpr hsColl
  exact hmem s hsSort hsGt

omit [FiniteField F] in
theorem compactWires_wireToOrig_size (nFixed : ℕ) (cs : List (Constraint F)) :
    (compactWires nFixed cs).wireToOrig.size = (compactWires nFixed cs).nVars := rfl

omit [FiniteField F] in
theorem compactWires_wireToOrig_strictMono (nFixed : ℕ) (cs : List (Constraint F))
    {i j : ℕ} (hij : i < j) (hj : j < (compactWires nFixed cs).wireToOrig.size) :
    (compactWires nFixed cs).wireToOrig[i]'(Nat.lt_trans hij hj) <
      (compactWires nFixed cs).wireToOrig[j]'hj :=
  (compactWires_state_inv nFixed cs).1.strictMono i j hij hj

omit [FiniteField F] in
theorem compactWires_prefix_id (nFixed : ℕ) (cs : List (Constraint F)) {i : ℕ} (hi : i ≤ nFixed) :
    (compactWires nFixed cs).wireToOrig.getD i i = i := by
  have hinv := (compactWires_state_inv nFixed cs).1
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
  obtain ⟨hinv, hall⟩ := compactWires_state_inv nFixed cs
  set collected := cs.foldl (collectConstraint nFixed) { seen := ∅, sigs := [] }
  set sorted := collected.sigs.mergeSort (· ≤ ·)
  set st := sorted.foldl (compactAddSig nFixed) (compactInit nFixed)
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
  obtain ⟨hinv, hall⟩ := compactWires_state_inv nFixed cs
  set collected := cs.foldl (collectConstraint nFixed) { seen := ∅, sigs := [] }
  set sorted := collected.sigs.mergeSort (· ≤ ·)
  set st := sorted.foldl (compactAddSig nFixed) (compactInit nFixed)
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
