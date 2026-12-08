/-
Certified multi-round constraint simplification on flat circuit operations.

This is the backend-independent core of a simplifier: it works on `List (FlatOperation F)`
and Clean's own constraint semantics `ConstraintsHoldFlat`, not on any backend's
constraint type. `FormalCircuit.simplify` (`SimplifyFormal.lean`) packages it as a
transformation of formal circuits that preserves their `Spec`.

## What the pass does

Each round processes asserts in order while maintaining an acyclic `Std.HashMap ℕ (Lin F)`
of linear substitutions (`x ↦ k + Σ cᵢ·vᵢ`, stored as strictly sorted, duplicate-free,
nonzero linear forms to avoid AST blowup):

* Each assert is substituted and simplified bottom-up (`substExprAux`), normalizing
  every linear sub-expression on the fly (including canceling `x - x` before testing
  whether a product factor is constant, and folding `0 * nonlinear` to `0`).
* Trivial `0 = 0` asserts are dropped; constant contradictions `k = 0` (`k ≠ 0`) are kept.
* A normalized linear assert with at most `maxVars + 1` variables (none already in the
  substitution map) and a non-forbidden variable `x` solves for `x` and appends `(x, r)`
  to the acyclic elimination list in O(|r|) time (no eager O(N²) back-substitution).
* At the end of each round, a single linear reverse sweep (`resolveAll`) resolves all
  substitution chains into a non-overlapping `Std.HashMap` and rewrites kept asserts.
* Rounds repeat up to `maxRounds` until a fixpoint is reached, cascading substitutions
  that turn quadratic asserts into linear ones.

Witness, lookup, and interaction operations pass through untouched in their original
positions, preserving witness generators, variable numbering, `localLength`, lookups,
and interactions.

## What is proved

With `fb` marking the forbidden variables (never eliminated):

* `simplifyFlat_complete`: an environment satisfying the original constraints satisfies the
  simplified ones (the same environment).
* `simplifyFlat_sound`: an environment satisfying the simplified constraints extends, agreeing
  on all forbidden variables and `data`, to one satisfying the original constraints.
-/
module

public import Clean.Circuit.Operations
public import Std.Data.HashMap
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Clean

variable {F : Type} [FiniteField F]

/-! ## Variables in expressions -/

namespace Expression

/-- Variables occurring in an expression. -/
def vars : Expression F → List ℕ
  | .var v => [v.index]
  | .const _ => []
  | .add a b => vars a ++ vars b
  | .mul a b => vars a ++ vars b

/-- Evaluation only depends on the variables that occur. -/
theorem eval_congr {env env' : Environment F} : ∀ {e : Expression F},
    (∀ v ∈ e.vars, env.get v = env'.get v) → eval env e = eval env' e
  | .var v, h => h v.index (by simp [vars])
  | .const _, _ => rfl
  | .add a b, h => by
    simp only [eval]
    rw [eval_congr (fun v hv => h v (by simp [vars, hv])),
      eval_congr (fun v hv => h v (by simp [vars, hv]))]
  | .mul a b, h => by
    simp only [eval]
    rw [eval_congr (fun v hv => h v (by simp [vars, hv])),
      eval_congr (fun v hv => h v (by simp [vars, hv]))]

end Expression

/-! ## Normalized linear forms -/

namespace Circuit.Simplify

/-- A linear form `k + Σ cᵢ·vᵢ`: constant term plus variable-coefficient list. -/
abbrev Lin (F : Type) := F × List (ℕ × F)

/-- Evaluate a list of variable-coefficient terms in an environment. -/
def evalTerms (env : Environment F) (lc : List (ℕ × F)) : F :=
  (lc.map fun (v, c) => c * env.get v).sum

/-- Evaluate a linear form `k + Σ cᵢ·vᵢ` in an environment. -/
def evalLin (env : Environment F) (l : Lin F) : F := l.1 + evalTerms env l.2

@[simp] theorem evalTerms_nil (env : Environment F) : evalTerms env [] = 0 := rfl

@[simp] theorem evalTerms_cons (env : Environment F) (v : ℕ) (c : F) (lc : List (ℕ × F)) :
    evalTerms env ((v, c) :: lc) = c * env.get v + evalTerms env lc := by
  simp [evalTerms]

theorem evalTerms_append (env : Environment F) (a b : List (ℕ × F)) :
    evalTerms env (a ++ b) = evalTerms env a + evalTerms env b := by
  simp [evalTerms]

theorem evalTerms_perm (env : Environment F) {a b : List (ℕ × F)} (h : a.Perm b) :
    evalTerms env a = evalTerms env b :=
  (h.map _).sum_eq

/-- The keys (variable indices) of a term list. -/
def keys (lc : List (ℕ × F)) : List ℕ := lc.map (·.1)

omit [FiniteField F] in
theorem mem_keys {lc : List (ℕ × F)} {v : ℕ} : v ∈ keys lc ↔ ∃ c, (v, c) ∈ lc := by
  simp [keys]

theorem evalTerms_congr {env env' : Environment F} : ∀ {lc : List (ℕ × F)},
    (∀ v ∈ keys lc, env.get v = env'.get v) → evalTerms env lc = evalTerms env' lc
  | [], _ => rfl
  | (v, c) :: rest, h => by
    simp only [evalTerms_cons]
    rw [h v (by simp [keys]),
      evalTerms_congr (fun w hw => h w (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr hw))]

theorem evalLin_congr {env env' : Environment F} {l : Lin F}
    (h : ∀ v ∈ keys l.2, env.get v = env'.get v) : evalLin env l = evalLin env' l := by
  simp only [evalLin, evalTerms_congr h]

/-- Strictly ascending variable indices (which implies `Nodup`). -/
def Sorted (lc : List (ℕ × F)) : Prop := (keys lc).Pairwise (· < ·)

/-- Every coefficient in a term list is nonzero. -/
def Nonzero (lc : List (ℕ × F)) : Prop := ∀ v c, (v, c) ∈ lc → c ≠ 0

/-- Well-formed normalized linear form: sorted keys and nonzero coefficients. -/
def LinWF (l : Lin F) : Prop := Sorted l.2 ∧ Nonzero l.2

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

/-- Sorted merge of two term lists in O(|a| + |b|), combining like terms and dropping zeros. -/
def mergeTerms : List (ℕ × F) → List (ℕ × F) → List (ℕ × F)
  | [], bs => bs
  | as, [] => as
  | (va, ca) :: as, (vb, cb) :: bs =>
    if va < vb then (va, ca) :: mergeTerms as ((vb, cb) :: bs)
    else if vb < va then (vb, cb) :: mergeTerms ((va, ca) :: as) bs
    else if ca + cb = 0 then mergeTerms as bs
    else (va, ca + cb) :: mergeTerms as bs

theorem evalTerms_mergeTerms (env : Environment F) :
    ∀ (a b : List (ℕ × F)), evalTerms env (mergeTerms a b) = evalTerms env a + evalTerms env b
  | [], bs => by simp [mergeTerms]
  | a :: as, [] => by simp [mergeTerms]
  | (va, ca) :: as, (vb, cb) :: bs => by
    unfold mergeTerms
    split_ifs with h1 h2 h3
    · rw [evalTerms_cons, evalTerms_mergeTerms env as ((vb, cb) :: bs), evalTerms_cons, evalTerms_cons]
      ring
    · rw [evalTerms_cons, evalTerms_mergeTerms env ((va, ca) :: as) bs, evalTerms_cons, evalTerms_cons]
      ring
    · have hv : va = vb := by omega
      subst hv
      rw [evalTerms_mergeTerms env as bs, evalTerms_cons, evalTerms_cons]
      linear_combination -(env.get va) * h3
    · have hv : va = vb := by omega
      subst hv
      rw [evalTerms_cons, evalTerms_mergeTerms env as bs, evalTerms_cons, evalTerms_cons]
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

/-- Scale a term list by `k`, dropping all terms when `k = 0`. -/
def scaleTerms (k : F) (lc : List (ℕ × F)) : List (ℕ × F) :=
  if k = 0 then [] else lc.map fun (v, c) => (v, k * c)

theorem evalTerms_scaleTerms (env : Environment F) (k : F) (lc : List (ℕ × F)) :
    evalTerms env (scaleTerms k lc) = k * evalTerms env lc := by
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

/-- Add two normalized linear forms in O(|a| + |b|). -/
def addLin (a b : Lin F) : Lin F := (a.1 + b.1, mergeTerms a.2 b.2)

/-- Scale a normalized linear form by `k` in O(|l|). -/
def scaleLin (k : F) (l : Lin F) : Lin F := (k * l.1, scaleTerms k l.2)

theorem evalLin_addLin (env : Environment F) (a b : Lin F) :
    evalLin env (addLin a b) = evalLin env a + evalLin env b := by
  simp only [addLin, evalLin, evalTerms_mergeTerms]
  ring

theorem evalLin_scaleLin (env : Environment F) (k : F) (l : Lin F) :
    evalLin env (scaleLin k l) = k * evalLin env l := by
  simp only [scaleLin, evalLin, evalTerms_scaleTerms]
  ring

theorem linWF_addLin {a b : Lin F} (ha : LinWF a) (hb : LinWF b) : LinWF (addLin a b) :=
  ⟨sorted_mergeTerms ha.1 hb.1, nonzero_mergeTerms ha.2 hb.2⟩

theorem linWF_scaleLin (k : F) {l : Lin F} (hl : LinWF l) : LinWF (scaleLin k l) :=
  ⟨sorted_scaleTerms k hl.1, nonzero_scaleTerms k hl.2⟩

theorem mem_keys_addLin {a b : Lin F} {v : ℕ} (hv : v ∈ keys (addLin a b).2) :
    v ∈ keys a.2 ∨ v ∈ keys b.2 :=
  mem_keys_mergeTerms a.2 b.2 hv

theorem mem_keys_scaleLin {k : F} {l : Lin F} {v : ℕ} (hv : v ∈ keys (scaleLin k l).2) :
    v ∈ keys l.2 :=
  keys_scaleTerms_subset k l.2 hv

/-- Render a single term `c * v` as a compact expression. -/
def termToExpr (v : ℕ) (c : F) : Expression F :=
  if c = 1 then .var ⟨v⟩ else .mul (.const c) (.var ⟨v⟩)

theorem eval_termToExpr (env : Environment F) (v : ℕ) (c : F) :
    Expression.eval env (termToExpr v c) = c * env.get v := by
  unfold termToExpr
  split_ifs with h
  · simp [Expression.eval, h]
  · simp [Expression.eval]

theorem vars_termToExpr (v : ℕ) (c : F) {w : ℕ} (hw : w ∈ (termToExpr v c).vars) : w = v := by
  unfold termToExpr at hw
  split_ifs at hw <;> simp [Expression.vars] at hw <;> exact hw

/-- Render a linear form as a compact expression. -/
def linToExpr (l : Lin F) : Expression F :=
  match l.2 with
  | [] => .const l.1
  | (v, c) :: rest =>
    let body := rest.foldl (fun acc (w, d) => .add acc (termToExpr w d)) (termToExpr v c)
    if l.1 = 0 then body else .add (.const l.1) body

private theorem eval_foldl_terms (env : Environment F) (acc : Expression F) :
    ∀ rest : List (ℕ × F),
      Expression.eval env (rest.foldl (fun acc (w, d) => .add acc (termToExpr w d)) acc) =
        Expression.eval env acc + evalTerms env rest
  | [] => by simp
  | (w, d) :: tl => by
    simp only [List.foldl_cons, eval_foldl_terms, Expression.eval, eval_termToExpr, evalTerms_cons]
    ring

theorem eval_linToExpr (env : Environment F) (l : Lin F) :
    Expression.eval env (linToExpr l) = evalLin env l := by
  rcases l with ⟨k, lc⟩
  cases lc with
  | nil => simp [linToExpr, Expression.eval, evalLin]
  | cons hd tl =>
    obtain ⟨v, c⟩ := hd
    simp only [linToExpr]
    split_ifs with hk
    · rw [eval_foldl_terms, eval_termToExpr]
      simp [evalLin, hk]
    · simp only [Expression.eval, eval_foldl_terms, eval_termToExpr, evalLin, evalTerms_cons]

private theorem vars_foldl_terms (acc : Expression F) :
    ∀ (rest : List (ℕ × F)) {u : ℕ},
      u ∈ (rest.foldl (fun acc (w, d) => .add acc (termToExpr w d)) acc).vars →
        u ∈ acc.vars ∨ u ∈ keys rest
  | [], _, hu => .inl hu
  | (w, d) :: tl, u, hu => by
    simp only [List.foldl_cons] at hu
    rcases vars_foldl_terms (.add acc (termToExpr w d)) tl hu with h | h
    · simp only [Expression.vars, List.mem_append] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr (by simp [keys, vars_termToExpr w d h])
    · exact .inr (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr h)

theorem vars_linToExpr (l : Lin F) {u : ℕ} (hu : u ∈ (linToExpr l).vars) : u ∈ keys l.2 := by
  rcases l with ⟨k, lc⟩
  cases lc with
  | nil => simp [linToExpr, Expression.vars] at hu
  | cons hd tl =>
    obtain ⟨v, c⟩ := hd
    simp only [linToExpr] at hu
    split_ifs at hu with hk
    · rcases vars_foldl_terms (termToExpr v c) tl hu with h | h
      · simp [keys, vars_termToExpr v c h]
      · simp only [keys, List.map_cons, List.mem_cons]; exact .inr h
    · simp only [Expression.vars, List.nil_append] at hu
      rcases vars_foldl_terms (termToExpr v c) tl hu with h | h
      · simp [keys, vars_termToExpr v c h]
      · simp only [keys, List.map_cons, List.mem_cons]; exact .inr h

/-! ## Substitution and bottom-up simplification of expressions -/

/-- `env` respects a substitution map `m` if `env.get x = evalLin env r` for every `x ↦ r`. -/
def RespectsMap (env : Environment F) (m : Std.HashMap ℕ (Lin F)) : Prop :=
  ∀ (x : ℕ) (r : Lin F), m[x]? = some r → env.get x = evalLin env r

/-- Strictly descending variable indices (for O(1) reverse accumulation of untouched terms). -/
def RevSorted (lc : List (ℕ × F)) : Prop := (keys lc).Pairwise (· > ·)

omit [FiniteField F] in
theorem sorted_reverse_of_revSorted {lc : List (ℕ × F)} (h : RevSorted lc) :
    Sorted lc.reverse := by
  simp only [Sorted, keys, List.map_reverse, List.pairwise_reverse]
  exact h

theorem nonzero_reverse {lc : List (ℕ × F)} (h : Nonzero lc) : Nonzero lc.reverse := by
  intro v c hvc
  exact h v c (List.mem_reverse.mp hvc)

theorem evalTerms_reverse (env : Environment F) (lc : List (ℕ × F)) :
    evalTerms env lc.reverse = evalTerms env lc :=
  evalTerms_perm env (List.reverse_perm lc)

/-- Single step of `substLin1`: collects strictly ascending untouched nonzero terms in reverse
into `keptRev` in O(1) each, and merges substituted RHSs (plus any out-of-order untouched
terms on non-canonical inputs) into `extra`. -/
def substLin1Step (m : Std.HashMap ℕ (Lin F))
    (acc : List (ℕ × F) × Lin F) (term : ℕ × F) : List (ℕ × F) × Lin F :=
  let (keptRev, extra) := acc
  let (v, c) := term
  match m[v]? with
  | some r => (keptRev, addLin extra (scaleLin c r))
  | none =>
    if c = 0 then (keptRev, extra)
    else match keptRev with
      | [] => ([(v, c)], extra)
      | (prev, _) :: _ =>
        if prev < v then ((v, c) :: keptRev, extra)
        else (keptRev, addLin extra (0, [(v, c)]))

/-- One-hop linear substitution using a `Std.HashMap`.
Collects untouched ascending terms in reverse in O(|l.2|) and merges only substituted RHSs
into `extra`, avoiding quadratic prefix merges when `m` is empty or has few hits. -/
def substLin1 (m : Std.HashMap ℕ (Lin F)) (l : Lin F) : Lin F :=
  let (keptRev, extra) := l.2.foldl (substLin1Step m) ([], (l.1, []))
  (extra.1, mergeTerms keptRev.reverse extra.2)

private theorem evalLin_foldl_substLin1 {env : Environment F} {m : Std.HashMap ℕ (Lin F)}
    (hm : RespectsMap env m) :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Lin F),
      let res := lc.foldl (substLin1Step m) (keptRev, extra)
      evalTerms env res.1 + evalLin env res.2 =
        evalTerms env keptRev + evalLin env extra + evalTerms env lc
  | [], _, _ => by simp
  | (v, c) :: tl, keptRev, extra => by
    simp only [List.foldl_cons, substLin1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      split_ifs with hc
      · rw [evalLin_foldl_substLin1 hm tl keptRev extra, evalTerms_cons, hc]
        ring
      · cases keptRev with
        | nil =>
          rw [evalLin_foldl_substLin1 hm tl [(v, c)] extra, evalTerms_cons, evalTerms_nil,
            evalTerms_cons]
          ring
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · rw [evalLin_foldl_substLin1 hm tl ((v, c) :: (prev, cp) :: rest) extra]
            simp only [evalTerms_cons]
            ring
          · rw [evalLin_foldl_substLin1 hm tl ((prev, cp) :: rest) (addLin extra (0, [(v, c)])),
              evalLin_addLin]
            simp only [evalLin, evalTerms_cons, evalTerms_nil]
            ring
    | some r =>
      dsimp only
      rw [evalLin_foldl_substLin1 hm tl keptRev (addLin extra (scaleLin c r)),
        evalLin_addLin, evalLin_scaleLin, evalTerms_cons, hm v r hv]
      ring

theorem evalLin_substLin1 {env : Environment F} {m : Std.HashMap ℕ (Lin F)}
    (hm : RespectsMap env m) (l : Lin F) :
    evalLin env (substLin1 m l) = evalLin env l := by
  unfold substLin1
  dsimp only [evalLin]
  rw [evalTerms_mergeTerms, evalTerms_reverse]
  have h := evalLin_foldl_substLin1 hm l.2 [] (l.1, [])
  dsimp only [evalLin] at h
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

private theorem linWF_foldl_substLin1 {m : Std.HashMap ℕ (Lin F)}
    (hwf : ∀ (x : ℕ) (r : Lin F), m[x]? = some r → LinWF r) :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Lin F),
      RevSorted keptRev → Nonzero keptRev → LinWF extra →
      let res := lc.foldl (substLin1Step m) (keptRev, extra)
      RevSorted res.1 ∧ Nonzero res.1 ∧ LinWF res.2
  | [], _, _, hs, hnz, hex => ⟨hs, hnz, hex⟩
  | (v, c) :: tl, keptRev, extra, hs, hnz, hex => by
    simp only [List.foldl_cons, substLin1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      split_ifs with hc
      · exact linWF_foldl_substLin1 hwf tl keptRev extra hs hnz hex
      · cases keptRev with
        | nil =>
          exact linWF_foldl_substLin1 hwf tl [(v, c)] extra
            (List.pairwise_singleton _ _) (nonzero_singleton hc) hex
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · refine linWF_foldl_substLin1 hwf tl ((v, c) :: (prev, cp) :: rest) extra
              (revSorted_cons hlt hs) ?_ hex
            intro w d hwd
            rcases List.mem_cons.mp hwd with heq | hmem
            · injection heq with _ hcd; rw [hcd]; exact hc
            · exact hnz w d hmem
          · exact linWF_foldl_substLin1 hwf tl ((prev, cp) :: rest) (addLin extra (0, [(v, c)]))
              hs hnz (linWF_addLin hex ⟨sorted_singleton v c, nonzero_singleton hc⟩)
    | some r =>
      dsimp only
      exact linWF_foldl_substLin1 hwf tl keptRev (addLin extra (scaleLin c r))
        hs hnz (linWF_addLin hex (linWF_scaleLin c (hwf v r hv)))

theorem linWF_substLin1 {m : Std.HashMap ℕ (Lin F)}
    (hwf : ∀ (x : ℕ) (r : Lin F), m[x]? = some r → LinWF r) (l : Lin F) :
    LinWF (substLin1 m l) := by
  unfold substLin1
  have ⟨hs, hnz, hex⟩ := linWF_foldl_substLin1 hwf l.2 [] (l.1, [])
    List.Pairwise.nil nonzero_nil ⟨sorted_nil, nonzero_nil⟩
  exact ⟨sorted_mergeTerms (sorted_reverse_of_revSorted hs) hex.1,
    nonzero_mergeTerms (nonzero_reverse hnz) hex.2⟩

private theorem mem_keys_foldl_substLin1 {m : Std.HashMap ℕ (Lin F)} {P : ℕ → Prop} :
    ∀ (lc keptRev : List (ℕ × F)) (extra : Lin F),
      (∀ u ∈ keys keptRev, P u) →
      (∀ u ∈ keys extra.2, P u) →
      (∀ v ∈ keys lc, m[v]? = none → P v) →
      (∀ (v : ℕ) (r : Lin F), m[v]? = some r → ∀ u ∈ keys r.2, P u) →
      let res := lc.foldl (substLin1Step m) (keptRev, extra)
      (∀ u ∈ keys res.1, P u) ∧ (∀ u ∈ keys res.2.2, P u)
  | [], _, _, hk, he, _, _ => ⟨hk, he⟩
  | (v, c) :: tl, keptRev, extra, hk, he, hlc, hm => by
    have htl : ∀ w ∈ keys tl, m[w]? = none → P w :=
      fun w hw hmn => hlc w (by simp only [keys, List.map_cons, List.mem_cons]; exact .inr hw) hmn
    simp only [List.foldl_cons, substLin1Step]
    cases hv : m[v]? with
    | none =>
      dsimp only
      have hPv : P v := hlc v (by simp [keys]) hv
      split_ifs with hc
      · exact mem_keys_foldl_substLin1 tl keptRev extra hk he htl hm
      · cases keptRev with
        | nil =>
          refine mem_keys_foldl_substLin1 tl [(v, c)] extra ?_ he htl hm
          intro u hu
          simp only [keys, List.map_cons, List.map_nil, List.mem_singleton] at hu
          subst hu
          exact hPv
        | cons hd rest =>
          rcases hd with ⟨prev, cp⟩
          dsimp only
          split_ifs with hlt
          · refine mem_keys_foldl_substLin1 tl ((v, c) :: (prev, cp) :: rest) extra ?_ he htl hm
            intro u hu
            rw [keys, List.map_cons] at hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hPv
            · exact hk u hu
          · refine mem_keys_foldl_substLin1 tl ((prev, cp) :: rest) (addLin extra (0, [(v, c)])) hk ?_ htl hm
            intro u hu
            rcases mem_keys_addLin hu with h | h
            · exact he u h
            · simp only [keys, List.map_cons, List.map_nil, List.mem_singleton] at h
              subst h
              exact hPv
    | some r =>
      dsimp only
      refine mem_keys_foldl_substLin1 tl keptRev (addLin extra (scaleLin c r)) hk ?_ htl hm
      intro u hu
      rcases mem_keys_addLin hu with h | h
      · exact he u h
      · exact hm v r hv u (mem_keys_scaleLin h)

theorem mem_keys_substLin1 {m : Std.HashMap ℕ (Lin F)} {P : ℕ → Prop} {l : Lin F}
    (hl : ∀ v ∈ keys l.2, m[v]? = none → P v)
    (hm : ∀ (v : ℕ) (r : Lin F), m[v]? = some r → ∀ u ∈ keys r.2, P u) :
    ∀ u ∈ keys (substLin1 m l).2, P u := by
  unfold substLin1
  have ⟨hk, he⟩ := mem_keys_foldl_substLin1 l.2 [] (l.1, [])
    (fun _ h => by simp [keys] at h) (fun _ h => by simp [keys] at h) hl hm
  intro u hu
  rcases mem_keys_mergeTerms _ _ hu with h | h
  · rw [keys, List.map_reverse, List.mem_reverse] at h
    exact hk u h
  · exact he u h

/-- Bounded-depth resolution of a linear form through an acyclic map. -/
def resolveLin (m : Std.HashMap ℕ (Lin F)) : ℕ → Lin F → Lin F
  | 0, l => l
  | fuel + 1, l =>
    if l.2.any (fun (v, _) => m.contains v) then
      resolveLin m fuel (substLin1 m l)
    else l

theorem evalLin_resolveLin {env : Environment F} {m : Std.HashMap ℕ (Lin F)}
    (hm : RespectsMap env m) :
    ∀ (fuel : ℕ) (l : Lin F), evalLin env (resolveLin m fuel l) = evalLin env l
  | 0, _ => rfl
  | fuel + 1, l => by
    unfold resolveLin
    split_ifs
    · rw [evalLin_resolveLin hm fuel, evalLin_substLin1 hm]
    · rfl

theorem linWF_resolveLin {m : Std.HashMap ℕ (Lin F)}
    (hwf : ∀ (x : ℕ) (r : Lin F), m[x]? = some r → LinWF r) :
    ∀ (fuel : ℕ) {l : Lin F}, LinWF l → LinWF (resolveLin m fuel l)
  | 0, _, hl => hl
  | fuel + 1, l, hl => by
    unfold resolveLin
    split_ifs
    · exact linWF_resolveLin hwf fuel (linWF_substLin1 hwf l)
    · exact hl

/-- Look up variable `v` in `m`, chasing up to `fuel` hops. -/
def resolveVar (m : Std.HashMap ℕ (Lin F)) (fuel : ℕ) (v : ℕ) : Lin F :=
  match m[v]? with
  | some r => resolveLin m fuel r
  | none => (0, [(v, 1)])

theorem evalLin_resolveVar {env : Environment F} {m : Std.HashMap ℕ (Lin F)}
    (hm : RespectsMap env m) (fuel : ℕ) (v : ℕ) :
    evalLin env (resolveVar m fuel v) = env.get v := by
  unfold resolveVar
  cases hv : m[v]? with
  | none => simp [evalLin]
  | some r => rw [evalLin_resolveLin hm, ← hm v r hv]

theorem linWF_resolveVar {m : Std.HashMap ℕ (Lin F)}
    (hwf : ∀ (x : ℕ) (r : Lin F), m[x]? = some r → LinWF r) (fuel : ℕ) (v : ℕ) :
    LinWF (resolveVar m fuel v) := by
  unfold resolveVar
  cases hv : m[v]? with
  | none => exact ⟨sorted_singleton v 1, nonzero_singleton one_ne_zero⟩
  | some r => exact linWF_resolveLin hwf fuel (hwf v r hv)

/-- Bottom-up substitution and linear normalization of an expression.
Every linear sub-expression stays in canonical `Lin F` form, preventing AST blowup and
automatically detecting constant factors after cancellation (e.g. `(x - x + 3) * y`). -/
def substExprAux (lookup : ℕ → Lin F) : Expression F → Sum (Lin F) (Expression F)
  | .var v => .inl (lookup v.index)
  | .const c => .inl (c, [])
  | .add a b =>
    match substExprAux lookup a, substExprAux lookup b with
    | .inl la, .inl lb => .inl (addLin la lb)
    | .inl la, .inr eb =>
      if la.1 = 0 ∧ la.2.isEmpty then .inr eb else .inr (.add (linToExpr la) eb)
    | .inr ea, .inl lb =>
      if lb.1 = 0 ∧ lb.2.isEmpty then .inr ea else .inr (.add ea (linToExpr lb))
    | .inr ea, .inr eb => .inr (.add ea eb)
  | .mul a b =>
    match substExprAux lookup a, substExprAux lookup b with
    | .inl la, .inl lb =>
      if la.2.isEmpty then .inl (scaleLin la.1 lb)
      else if lb.2.isEmpty then .inl (scaleLin lb.1 la)
      else .inr (.mul (linToExpr la) (linToExpr lb))
    | .inl la, .inr eb =>
      if la.2.isEmpty then
        if la.1 = 0 then .inl (0, [])
        else if la.1 = 1 then .inr eb
        else .inr (.mul (.const la.1) eb)
      else .inr (.mul (linToExpr la) eb)
    | .inr ea, .inl lb =>
      if lb.2.isEmpty then
        if lb.1 = 0 then .inl (0, [])
        else if lb.1 = 1 then .inr ea
        else .inr (.mul ea (.const lb.1))
      else .inr (.mul ea (linToExpr lb))
    | .inr ea, .inr eb => .inr (.mul ea eb)

/-- Substitute and simplify an expression into an `Expression F`. -/
def substExpr (lookup : ℕ → Lin F) (e : Expression F) : Expression F :=
  match substExprAux lookup e with
  | .inl l => linToExpr l
  | .inr e' => e'

/-- Linearize an expression (normalizing before checking whether a product factor is constant). -/
def toLinear? (e : Expression F) : Option (Lin F) :=
  match substExprAux (fun v => (0, [(v, 1)])) e with
  | .inl l => some l
  | .inr _ => none

/-- Semantic value of `Sum (Lin F) (Expression F)` under `env`. -/
def evalSum (env : Environment F) : Sum (Lin F) (Expression F) → F
  | .inl l => evalLin env l
  | .inr e => Expression.eval env e

theorem evalSum_substExprAux {env : Environment F} {lookup : ℕ → Lin F}
    (hlook : ∀ v, evalLin env (lookup v) = env.get v) :
    ∀ e : Expression F, evalSum env (substExprAux lookup e) = Expression.eval env e
  | .var v => hlook v.index
  | .const c => by simp [substExprAux, evalSum, evalLin, Expression.eval]
  | .add a b => by
    have ha := evalSum_substExprAux hlook a
    have hb := evalSum_substExprAux hlook b
    simp only [substExprAux, Expression.eval]
    cases h1 : substExprAux lookup a <;> cases h2 : substExprAux lookup b <;>
      rw [h1] at ha <;> rw [h2] at hb <;> dsimp only
    · simp only [evalSum, evalLin_addLin] at ha hb ⊢
      rw [ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h0
      · have hnil : (↑_ : List (ℕ × F)) = [] := List.isEmpty_iff.mp h0.2
        simp only [evalLin, h0.1, hnil, evalTerms_nil, add_zero] at ha
        simp only [evalSum, ← ha, ← hb, zero_add]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h0
      · have hnil : (↑_ : List (ℕ × F)) = [] := List.isEmpty_iff.mp h0.2
        simp only [evalLin, h0.1, hnil, evalTerms_nil, add_zero] at hb
        simp only [evalSum, ← ha, ← hb, add_zero]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum, Expression.eval] at ha hb ⊢
      rw [ha, hb]
  | .mul a b => by
    have ha := evalSum_substExprAux hlook a
    have hb := evalSum_substExprAux hlook b
    simp only [substExprAux, Expression.eval]
    cases h1 : substExprAux lookup a <;> cases h2 : substExprAux lookup b <;>
      rw [h1] at ha <;> rw [h2] at hb <;> dsimp only
    · simp only [evalSum] at ha hb
      split_ifs with h1e h2e
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalLin, hnil, evalTerms_nil, add_zero] at ha
        simp only [evalSum, evalLin_scaleLin, ha, hb]
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalLin, hnil, evalTerms_nil, add_zero] at hb
        simp only [evalSum, evalLin_scaleLin, ha, hb]
        ring
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h1e h0 h1k
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalLin, hnil, evalTerms_nil, add_zero, h0] at ha
        simp only [evalSum, evalLin, evalTerms_nil, add_zero, ← ha, zero_mul]
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalLin, hnil, evalTerms_nil, add_zero, h1k] at ha
        simp only [evalSum, ← ha, ← hb, one_mul]
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalLin, hnil, evalTerms_nil, add_zero] at ha
        simp only [evalSum, Expression.eval, ha, hb]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h2e h0 h1k
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalLin, hnil, evalTerms_nil, add_zero, h0] at hb
        simp only [evalSum, evalLin, evalTerms_nil, add_zero, ← hb, mul_zero]
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalLin, hnil, evalTerms_nil, add_zero, h1k] at hb
        simp only [evalSum, ← ha, ← hb, mul_one]
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalLin, hnil, evalTerms_nil, add_zero] at hb
        simp only [evalSum, Expression.eval, ha, hb]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum, Expression.eval] at ha hb ⊢
      rw [ha, hb]

theorem eval_substExpr {env : Environment F} {lookup : ℕ → Lin F}
    (hlook : ∀ v, evalLin env (lookup v) = env.get v) (e : Expression F) :
    Expression.eval env (substExpr lookup e) = Expression.eval env e := by
  have h := evalSum_substExprAux hlook e
  unfold substExpr
  cases haux : substExprAux lookup e with
  | inl l => rw [haux] at h; rw [eval_linToExpr]; exact h
  | inr e' => rw [haux] at h; exact h

theorem linWF_substExprAux {lookup : ℕ → Lin F} (hwf : ∀ v, LinWF (lookup v)) :
    ∀ {e : Expression F} {l : Lin F}, substExprAux lookup e = .inl l → LinWF l
  | .var v, l, h => by
    simp only [substExprAux, Sum.inl.injEq] at h
    rw [← h]
    exact hwf v.index
  | .const c, l, h => by
    simp only [substExprAux, Sum.inl.injEq] at h
    rw [← h]
    exact ⟨sorted_nil, nonzero_nil⟩
  | .add a b, l, h => by
    simp only [substExprAux] at h
    cases ha : substExprAux lookup a with
    | inl la =>
      cases hb : substExprAux lookup b with
      | inl lb =>
        simp only [ha, hb, Sum.inl.injEq] at h
        rw [← h]
        exact linWF_addLin (linWF_substExprAux hwf ha) (linWF_substExprAux hwf hb)
      | inr eb =>
        simp only [ha, hb] at h
        split_ifs at h
    | inr ea =>
      cases hb : substExprAux lookup b with
      | inl lb =>
        simp only [ha, hb] at h
        split_ifs at h
      | inr eb => simp only [ha, hb] at h; cases h
  | .mul a b, l, h => by
    simp only [substExprAux] at h
    cases ha : substExprAux lookup a with
    | inl la =>
      cases hb : substExprAux lookup b with
      | inl lb =>
        simp only [ha, hb] at h
        split_ifs at h
        · injection h with h; rw [← h]
          exact linWF_scaleLin la.1 (linWF_substExprAux hwf hb)
        · injection h with h; rw [← h]
          exact linWF_scaleLin lb.1 (linWF_substExprAux hwf ha)
      | inr eb =>
        simp only [ha, hb] at h
        split_ifs at h
        injection h with h; rw [← h]
        exact ⟨sorted_nil, nonzero_nil⟩
    | inr ea =>
      cases hb : substExprAux lookup b with
      | inl lb =>
        simp only [ha, hb] at h
        split_ifs at h
        injection h with h; rw [← h]
        exact ⟨sorted_nil, nonzero_nil⟩
      | inr eb => simp only [ha, hb] at h; cases h

/-- Variables occurring in a `Sum (Lin F) (Expression F)`. -/
def sumVars : Sum (Lin F) (Expression F) → List ℕ
  | .inl l => keys l.2
  | .inr e => e.vars

theorem sumVars_substExprAux {lookup : ℕ → Lin F} {P : ℕ → Prop}
    (hlook : ∀ v, ∀ u ∈ keys (lookup v).2, P u) :
    ∀ (e : Expression F) {u : ℕ}, u ∈ sumVars (substExprAux lookup e) → P u
  | .var v, u, hu => hlook v.index u hu
  | .const _, _, hu => by simp [substExprAux, sumVars, keys] at hu
  | .add a b, u, hu => by
    simp only [substExprAux] at hu
    cases ha : substExprAux lookup a <;> cases hb : substExprAux lookup b <;>
      simp only [ha, hb] at hu
    · rcases mem_keys_addLin hu with h | h
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact h)
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact h)
    · split_ifs at hu
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact hu)
      · simp only [sumVars, Expression.vars, List.mem_append] at hu
        rcases hu with h | h
        · exact sumVars_substExprAux hlook a (by rw [ha]; exact vars_linToExpr _ h)
        · exact sumVars_substExprAux hlook b (by rw [hb]; exact h)
    · split_ifs at hu
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact hu)
      · simp only [sumVars, Expression.vars, List.mem_append] at hu
        rcases hu with h | h
        · exact sumVars_substExprAux hlook a (by rw [ha]; exact h)
        · exact sumVars_substExprAux hlook b (by rw [hb]; exact vars_linToExpr _ h)
    · simp only [sumVars, Expression.vars, List.mem_append] at hu
      rcases hu with h | h
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact h)
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact h)
  | .mul a b, u, hu => by
    simp only [substExprAux] at hu
    cases ha : substExprAux lookup a <;> cases hb : substExprAux lookup b <;>
      simp only [ha, hb] at hu
    · split_ifs at hu
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact mem_keys_scaleLin hu)
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact mem_keys_scaleLin hu)
      · simp only [sumVars, Expression.vars, List.mem_append] at hu
        rcases hu with h | h
        · exact sumVars_substExprAux hlook a (by rw [ha]; exact vars_linToExpr _ h)
        · exact sumVars_substExprAux hlook b (by rw [hb]; exact vars_linToExpr _ h)
    · split_ifs at hu
      · simp [sumVars, keys] at hu
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact hu)
      · simp only [sumVars, Expression.vars, List.nil_append] at hu
        exact sumVars_substExprAux hlook b (by rw [hb]; exact hu)
      · simp only [sumVars, Expression.vars, List.mem_append] at hu
        rcases hu with h | h
        · exact sumVars_substExprAux hlook a (by rw [ha]; exact vars_linToExpr _ h)
        · exact sumVars_substExprAux hlook b (by rw [hb]; exact h)
    · split_ifs at hu
      · simp [sumVars, keys] at hu
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact hu)
      · simp only [sumVars, Expression.vars, List.append_nil] at hu
        exact sumVars_substExprAux hlook a (by rw [ha]; exact hu)
      · simp only [sumVars, Expression.vars, List.mem_append] at hu
        rcases hu with h | h
        · exact sumVars_substExprAux hlook a (by rw [ha]; exact h)
        · exact sumVars_substExprAux hlook b (by rw [hb]; exact vars_linToExpr _ h)
    · simp only [sumVars, Expression.vars, List.mem_append] at hu
      rcases hu with h | h
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact h)
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact h)

theorem vars_substExpr {lookup : ℕ → Lin F} {P : ℕ → Prop}
    (hlook : ∀ v, ∀ u ∈ keys (lookup v).2, P u) (e : Expression F) {u : ℕ}
    (hu : u ∈ (substExpr lookup e).vars) : P u := by
  unfold substExpr at hu
  cases haux : substExprAux lookup e with
  | inl l =>
    rw [haux] at hu
    exact sumVars_substExprAux hlook e (by rw [haux]; exact vars_linToExpr l hu)
  | inr e' =>
    rw [haux] at hu
    exact sumVars_substExprAux hlook e (by rw [haux]; exact hu)

/-! ## Picking a variable to eliminate and classifying linear forms -/

/-- Pick the last (hence largest index, for a sorted term list) non-forbidden variable,
returning its coefficient and the remaining terms in original sorted order. -/
def pickVar (fb : ℕ → Bool) : List (ℕ × F) → Option (ℕ × F × List (ℕ × F))
  | [] => none
  | (v, c) :: rest =>
    match pickVar fb rest with
    | some (x, cx, others) => some (x, cx, (v, c) :: others)
    | none => if fb v = false then some (v, c, rest) else none

omit [FiniteField F] in
theorem pickVar_spec (fb : ℕ → Bool) :
    ∀ {lc : List (ℕ × F)} {x : ℕ} {cx : F} {others : List (ℕ × F)},
      pickVar fb lc = some (x, cx, others) →
        fb x = false ∧ others.Sublist lc ∧ lc.Perm ((x, cx) :: others)
  | [], _, _, _, h => by simp [pickVar] at h
  | (v, c) :: rest, x, cx, others, h => by
    simp only [pickVar] at h
    cases hp : pickVar fb rest with
    | none =>
      rw [hp] at h
      split_ifs at h with hv
      · injection h with h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨hv, List.Sublist.cons _ (List.Sublist.refl _), List.Perm.refl _⟩
    | some p =>
      obtain ⟨y, cy, ys⟩ := p
      obtain ⟨hy, hsub, hperm⟩ := pickVar_spec fb hp
      rw [hp] at h
      injection h with h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hy, hsub.cons_cons _, (hperm.cons _).trans (List.Perm.swap _ _ _)⟩

inductive Action (F : Type) where
  | drop
  | subst (x : ℕ) (r : Lin F)
  | keep

/-- Classify a normalized linear form `k + Σ cᵢ·vᵢ = 0`:
- drop if `0 = 0`;
- turn into `x ↦ r` if it has at most `maxVars + 1` variables, none already eliminated (`inMap`),
  and at least one non-forbidden variable `x`;
- keep otherwise (preserving contradictions `k = 0` with `k ≠ 0`). -/
def classify (fb : ℕ → Bool) (inMap : ℕ → Bool) (maxVars : ℕ) (l : Lin F) : Action F :=
  if l.2.isEmpty then
    if l.1 = 0 then .drop else .keep
  else if l.2.length ≤ maxVars + 1 && l.2.all (fun (v, _) => !inMap v) then
    match pickVar fb l.2 with
    | some (x, cx, others) => .subst x (-(l.1 / cx), scaleTerms (-(1 / cx)) others)
    | none => .keep
  else .keep

theorem classify_drop {fb inMap : ℕ → Bool} {m : ℕ} {l : Lin F}
    (h : classify fb inMap m l = .drop) (env : Environment F) : evalLin env l = 0 := by
  unfold classify at h
  split_ifs at h with h1 h2 h3
  · have hnil := List.isEmpty_iff.mp h1
    simp [evalLin, hnil, h2]
  · cases hp : pickVar fb l.2 <;> rw [hp] at h <;> cases h

theorem classify_subst {fb inMap : ℕ → Bool} {m : ℕ} {l : Lin F} {x : ℕ} {r : Lin F}
    (hl : LinWF l) (h : classify fb inMap m l = .subst x r) :
    fb x = false ∧ inMap x = false ∧ x ∉ keys r.2 ∧
    (∀ v ∈ keys r.2, inMap v = false) ∧ LinWF r ∧
    (∀ env : Environment F, evalLin env l = 0 ↔ env.get x = evalLin env r) := by
  unfold classify at h
  split_ifs at h with h1 h2 h3
  · cases hp : pickVar fb l.2 with
    | none => rw [hp] at h; cases h
    | some p =>
      obtain ⟨y, cy, others⟩ := p
      rw [hp] at h
      injection h with hx hr
      subst hx; subst hr
      obtain ⟨hfb, hsub, hperm⟩ := pickVar_spec fb hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h3
      obtain ⟨_, hall⟩ := h3
      have hnodup : (keys ((y, cy) :: others)).Nodup :=
        (hperm.map _).nodup_iff.mp hl.1.nodup
      have hy_others : y ∉ keys others := by
        simp only [keys, List.map_cons, List.nodup_cons] at hnodup
        exact hnodup.1
      have hmem_y : (y, cy) ∈ l.2 := hperm.mem_iff.mpr (List.mem_cons_self ..)
      have hcy : cy ≠ 0 := hl.2 y cy hmem_y
      have hin_y : inMap y = false := hall (y, cy) hmem_y
      have hsorted_others : Sorted others := hl.1.sublist (hsub.map _)
      have hnz_others : Nonzero others := fun v c hv => hl.2 v c (hsub.subset hv)
      refine ⟨hfb, hin_y, ?_, ?_,
        ⟨sorted_scaleTerms _ hsorted_others, nonzero_scaleTerms _ hnz_others⟩, ?_⟩
      · intro hy
        exact hy_others (keys_scaleTerms_subset _ others hy)
      · intro v hv
        have hv' := keys_scaleTerms_subset _ others hv
        obtain ⟨c, hvc⟩ := mem_keys.mp hv'
        exact hall (v, c) (hsub.subset hvc)
      · intro env
        simp only [evalLin, evalTerms_scaleTerms]
        have hsum : evalTerms env l.2 = cy * env.get y + evalTerms env others := by
          rw [evalTerms_perm env hperm, evalTerms_cons]
        rw [hsum]
        constructor
        · intro heq
          linear_combination cy⁻¹ * heq - (env.get y) * (mul_inv_cancel₀ hcy)
        · intro heq
          rw [heq]
          linear_combination -(l.1 + evalTerms env others) * (mul_inv_cancel₀ hcy)

/-! ## Acyclic elimination steps, witness extension, and single-sweep resolution -/

/-- An acyclic elimination list (newest-first): each eliminated variable `x` was not eliminated
earlier, and its RHS `r` mentions neither `x` nor any variable eliminated earlier. -/
def Acyclic : List (ℕ × Lin F) → Prop
  | [] => True
  | (x, r) :: rest =>
    Acyclic rest ∧
    (∀ y ry, (y, ry) ∈ rest → y ≠ x) ∧
    (∀ v ∈ keys r.2, v ≠ x ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ v)

/-- Update a single variable in an environment. -/
def setEnv (env : Environment F) (x : ℕ) (val : F) : Environment F where
  get v := if v = x then val else env.get v
  data := env.data

/-- Recompute eliminated variables in reverse order of elimination (newest-first). -/
def extendAcyclic (env : Environment F) : List (ℕ × Lin F) → Environment F
  | [] => env
  | (x, r) :: rest => extendAcyclic (setEnv env x (evalLin env r)) rest

theorem extendAcyclic_data (env : Environment F) :
    ∀ steps : List (ℕ × Lin F), (extendAcyclic env steps).data = env.data
  | [] => rfl
  | (_, _) :: rest => extendAcyclic_data _ rest

theorem extendAcyclic_get_of_not_mem (env : Environment F) :
    ∀ (steps : List (ℕ × Lin F)) {v : ℕ},
      (∀ y ry, (y, ry) ∈ steps → y ≠ v) → (extendAcyclic env steps).get v = env.get v
  | [], _, _ => rfl
  | (x, r) :: rest, v, hv => by
    have hxv : x ≠ v := hv x r (List.mem_cons_self ..)
    have hrest : ∀ y ry, (y, ry) ∈ rest → y ≠ v := fun y ry hy => hv y ry (List.mem_cons_of_mem _ hy)
    rw [extendAcyclic, extendAcyclic_get_of_not_mem _ rest hrest]
    simp [setEnv, hxv.symm]

theorem respects_extendAcyclic :
    ∀ {steps : List (ℕ × Lin F)}, Acyclic steps → ∀ (env : Environment F) x r,
      (x, r) ∈ steps → (extendAcyclic env steps).get x = evalLin (extendAcyclic env steps) r
  | [], _, _, _, _, h => by simp at h
  | (x, r) :: rest, ⟨hacyc, hx_rest, hr_free⟩, env, y, ry, hy => by
    rcases List.mem_cons.mp hy with heq | hmem
    · injection heq with hxy hry
      subst y; subst ry
      rw [extendAcyclic]
      have hget : (extendAcyclic (setEnv env x (evalLin env r)) rest).get x = evalLin env r := by
        rw [extendAcyclic_get_of_not_mem _ rest hx_rest]
        simp [setEnv]
      have heval : evalLin (extendAcyclic (setEnv env x (evalLin env r)) rest) r = evalLin env r := by
        apply evalLin_congr
        intro v hv
        obtain ⟨hvx, hvrest⟩ := hr_free v hv
        rw [extendAcyclic_get_of_not_mem _ rest hvrest]
        simp [setEnv, hvx]
      rw [hget, heval]
    · rw [extendAcyclic]
      exact respects_extendAcyclic hacyc _ y ry hmem

/-- Single linear reverse sweep: resolves all substitution chains in `steps` (newest-first)
into a non-overlapping `Std.HashMap`. -/
def resolveAllAux (acc : Std.HashMap ℕ (Lin F)) : List (ℕ × Lin F) → Std.HashMap ℕ (Lin F)
  | [] => acc
  | (x, r) :: rest => resolveAllAux (acc.insert x (substLin1 acc r)) rest

/-- Resolve all substitutions in an acyclic elimination list into a non-overlapping `Std.HashMap`. -/
def resolveAll (steps : List (ℕ × Lin F)) : Std.HashMap ℕ (Lin F) :=
  resolveAllAux ∅ steps

private theorem resolveAllAux_spec :
    ∀ (tail : List (ℕ × Lin F)) (acc : Std.HashMap ℕ (Lin F)),
      Acyclic tail →
      (∀ (y : ℕ) (ry : Lin F), (y, ry) ∈ tail → acc[y]? = none) →
      (∀ (z : ℕ) (rz : Lin F), acc[z]? = some rz →
        ∀ v ∈ keys rz.2, acc[v]? = none ∧ ∀ (y : ℕ) (ry : Lin F), (y, ry) ∈ tail → y ≠ v) →
      let res := resolveAllAux acc tail
      (∀ (y : ℕ) (ry : Lin F), (y, ry) ∈ tail → res[y]?.isSome) ∧
      (∀ (z : ℕ), acc[z]?.isSome → res[z]?.isSome) ∧
      (∀ (u : ℕ), acc[u]? = none → (∀ (y : ℕ) (ry : Lin F), (y, ry) ∈ tail → y ≠ u) → res[u]? = none) ∧
      (∀ (z : ℕ) (rz : Lin F), res[z]? = some rz → ∀ v ∈ keys rz.2, res[v]? = none)
  | [], acc, _, _, hfree => by
    refine ⟨fun _ _ h => by simp at h, fun _ h => h, fun _ h _ => h, fun z rz hz v hv => (hfree z rz hz v hv).1⟩
  | (x, r) :: rest, acc, ⟨hacyc, hx_rest, hr_free⟩, hdisj, hfree => by
    set r' := substLin1 acc r
    set acc' := acc.insert x r'
    have hdisj' : ∀ y ry, (y, ry) ∈ rest → acc'[y]? = none := by
      intro y ry hy
      have hyx : (x == y) = false := beq_false_of_ne (hx_rest y ry hy).symm
      rw [Std.HashMap.getElem?_insert, hyx]
      exact hdisj y ry (List.mem_cons_of_mem _ hy)
    have hr'_free : ∀ v ∈ keys r'.2, acc'[v]? = none ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ v := by
      intro v hv
      have hprop : acc[v]? = none ∧ v ≠ x ∧ ∀ y ry, (y, ry) ∈ rest → y ≠ v := by
        refine mem_keys_substLin1 (m := acc) (l := r)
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
    have hfree' : ∀ (z : ℕ) (rz : Lin F), acc'[z]? = some rz →
        ∀ v ∈ keys rz.2, acc'[v]? = none ∧ ∀ (y : ℕ) (ry : Lin F), (y, ry) ∈ rest → y ≠ v := by
      intro z rz hz v hv
      rw [Std.HashMap.getElem?_insert] at hz
      by_cases hxz : x = z
      · subst hxz
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        exact hr'_free v hv
      · have hbeq : (x == z) = false := beq_false_of_ne hxz
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hz
        obtain ⟨hvn, hvtail⟩ := hfree z rz hz v hv
        have hxv : (x == v) = false := beq_false_of_ne (hvtail x r (List.mem_cons_self ..))
        refine ⟨?_, fun y ry hy => hvtail y ry (List.mem_cons_of_mem _ hy)⟩
        rw [Std.HashMap.getElem?_insert, hxv]
        exact hvn
    have ih := resolveAllAux_spec rest acc' hacyc hdisj' hfree'
    obtain ⟨hmem_rest, hdom_acc', hnone_res, hres_free⟩ := ih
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

private theorem respects_resolveAllAux {env : Environment F} :
    ∀ (tail : List (ℕ × Lin F)) (acc : Std.HashMap ℕ (Lin F)),
      RespectsMap env acc →
      (∀ x r, (x, r) ∈ tail → env.get x = evalLin env r) →
      RespectsMap env (resolveAllAux acc tail)
  | [], acc, hacc, _ => hacc
  | (x, r) :: rest, acc, hacc, htail => by
    apply respects_resolveAllAux rest _ _ (fun y ry hy => htail y ry (List.mem_cons_of_mem _ hy))
    intro z rz hz
    rw [Std.HashMap.getElem?_insert] at hz
    by_cases hxz : x = z
    · subst hxz
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      rw [evalLin_substLin1 hacc]
      exact htail x r (List.mem_cons_self ..)
    · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte] at hz
      exact hacc z rz hz

theorem respects_resolveAll {env : Environment F} {steps : List (ℕ × Lin F)}
    (h : ∀ x r, (x, r) ∈ steps → env.get x = evalLin env r) :
    RespectsMap env (resolveAll steps) :=
  respects_resolveAllAux steps ∅ (fun _ _ hx => by simp at hx) h

theorem resolveAll_mem_isSome {steps : List (ℕ × Lin F)} (hacyc : Acyclic steps)
    {x : ℕ} {r : Lin F} (hx : (x, r) ∈ steps) : (resolveAll steps)[x]?.isSome :=
  (resolveAllAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).1 x r hx

theorem resolveAll_not_mem {steps : List (ℕ × Lin F)} (hacyc : Acyclic steps)
    {u : ℕ} (hu : ∀ y ry, (y, ry) ∈ steps → y ≠ u) : (resolveAll steps)[u]? = none :=
  (resolveAllAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).2.2.1 u (by simp) hu

theorem resolveAll_keys_not_mem {steps : List (ℕ × Lin F)} (hacyc : Acyclic steps)
    {z : ℕ} {rz : Lin F} (hz : (resolveAll steps)[z]? = some rz)
    {v : ℕ} (hv : v ∈ keys rz.2) : ∀ y ry, (y, ry) ∈ steps → y ≠ v := by
  have hnone := (resolveAllAux_spec steps ∅ hacyc (fun _ _ _ => by simp)
    (fun _ _ h => by simp at h)).2.2.2 z rz hz v hv
  intro y ry hy heq
  subst heq
  have his := resolveAll_mem_isSome hacyc hy
  rw [resolveAll, hnone] at his
  exact Bool.noConfusion his

/-- Lookup function backed by a resolved `Std.HashMap`. -/
def lookupMap (m : Std.HashMap ℕ (Lin F)) (v : ℕ) : Lin F :=
  match m[v]? with
  | some r => r
  | none => (0, [(v, 1)])

theorem evalLin_lookupMap {env : Environment F} {m : Std.HashMap ℕ (Lin F)}
    (hm : RespectsMap env m) (v : ℕ) : evalLin env (lookupMap m v) = env.get v := by
  unfold lookupMap
  cases hv : m[v]? with
  | none => simp [evalLin]
  | some r => exact (hm v r hv).symm

theorem keys_lookupMap_resolveAll_not_mem {steps : List (ℕ × Lin F)} (hacyc : Acyclic steps)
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

/-! ## Single-round and multi-round simplification pass -/

/-- Apply an expression rewrite to an operation: only asserts change. -/
def mapAssertOp (f : Expression F → Expression F) : FlatOperation F → FlatOperation F
  | .assert e => .assert (f e)
  | op => op

/-- State of one forward simplification round. -/
structure State (F : Type) [FiniteField F] where
  map : Std.HashMap ℕ (Lin F) := ∅
  /-- Eliminated variables in newest-first order. -/
  steps : List (ℕ × Lin F) := []
  /-- Kept operations, most recent first. -/
  kept : List (FlatOperation F) := []
  /-- Whether any assert was dropped or turned into a substitution. -/
  changed : Bool := false

/-- Default hop bound for chasing substitution chains during the forward scan.
Chains of arbitrary length are resolved completely at the end of each round by `resolveAll`. -/
def resolveFuel : ℕ := 8

/-- Process one operation in a simplification round. -/
def step (fb : ℕ → Bool) (maxVars : ℕ) (st : State F) : FlatOperation F → State F
  | .assert e =>
    match substExprAux (resolveVar st.map resolveFuel) e with
    | .inl l =>
      match classify fb st.map.contains maxVars l with
      | .drop => { st with changed := true }
      | .subst x r =>
        { st with
          map := st.map.insert x r
          steps := (x, r) :: st.steps
          changed := true }
      | .keep => { st with kept := .assert (linToExpr l) :: st.kept }
    | .inr e' => { st with kept := .assert e' :: st.kept }
  | op => { st with kept := op :: st.kept }

/-- One round of certified simplification on flat operations.
Returns `(simplifiedOps, changed)`. -/
def simplifyFlatOnce (fb : ℕ → Bool) (maxVars : ℕ) (ops : List (FlatOperation F)) :
    List (FlatOperation F) × Bool :=
  let st := ops.foldl (step fb maxVars) {}
  if st.steps.isEmpty then
    (st.kept.reverse, st.changed)
  else
    let resolved := resolveAll st.steps
    (st.kept.reverse.map (mapAssertOp (substExpr (lookupMap resolved))), true)

/-- Run up to `maxRounds` rounds of `simplifyFlatOnce`, stopping early at a fixpoint. -/
def simplifyFlatRounds (fb : ℕ → Bool) (maxVars : ℕ) :
    ℕ → List (FlatOperation F) → List (FlatOperation F)
  | 0, ops => ops
  | rounds + 1, ops =>
    let (ops', changed) := simplifyFlatOnce fb maxVars ops
    if changed then simplifyFlatRounds fb maxVars rounds ops' else ops'

/-- The certified multi-round simplification pass on flat operations.
`fb` marks forbidden variables (never eliminated); `maxVars` bounds the number of variables
of a linear assert that may be turned into a substitution; `maxRounds` bounds fixpoint rounds. -/
def simplifyFlat (fb : ℕ → Bool) (maxVars : ℕ) (ops : List (FlatOperation F))
    (maxRounds : ℕ := 10) : List (FlatOperation F) :=
  simplifyFlatRounds fb maxVars maxRounds ops

/-! ## Structural preservation helpers -/

/-- Operations with the asserts removed: the part of a list the pass never changes. -/
def dropAsserts : List (FlatOperation F) → List (FlatOperation F)
  | [] => []
  | .assert _ :: ops => dropAsserts ops
  | op :: ops => op :: dropAsserts ops

omit [FiniteField F] in
theorem dropAsserts_append : ∀ (a b : List (FlatOperation F)),
    dropAsserts (a ++ b) = dropAsserts a ++ dropAsserts b
  | [], _ => rfl
  | .assert _ :: a, b => dropAsserts_append a b
  | .witness _ _ :: a, b => by simp [dropAsserts, dropAsserts_append a b]
  | .lookup _ :: a, b => by simp [dropAsserts, dropAsserts_append a b]
  | .interact _ :: a, b => by simp [dropAsserts, dropAsserts_append a b]

omit [FiniteField F] in
theorem dropAsserts_map_mapAssertOp (f : Expression F → Expression F) :
    ∀ ops : List (FlatOperation F), dropAsserts (ops.map (mapAssertOp f)) = dropAsserts ops
  | [] => rfl
  | .assert _ :: ops => by simp [mapAssertOp, dropAsserts, dropAsserts_map_mapAssertOp f ops]
  | .witness _ _ :: ops => by simp [mapAssertOp, dropAsserts, dropAsserts_map_mapAssertOp f ops]
  | .lookup _ :: ops => by simp [mapAssertOp, dropAsserts, dropAsserts_map_mapAssertOp f ops]
  | .interact _ :: ops => by simp [mapAssertOp, dropAsserts, dropAsserts_map_mapAssertOp f ops]

omit [FiniteField F] in
theorem lookups_dropAsserts : ∀ ops : List (FlatOperation F),
    FlatOperation.lookups (dropAsserts ops) = FlatOperation.lookups ops
  | [] => rfl
  | .assert _ :: ops => by simp [dropAsserts, FlatOperation.lookups, lookups_dropAsserts ops]
  | .witness _ _ :: ops => by simp [dropAsserts, FlatOperation.lookups, lookups_dropAsserts ops]
  | .lookup _ :: ops => by simp [dropAsserts, FlatOperation.lookups, lookups_dropAsserts ops]
  | .interact _ :: ops => by simp [dropAsserts, FlatOperation.lookups, lookups_dropAsserts ops]

omit [FiniteField F] in
theorem constraints_map_mapAssertOp (f : Expression F → Expression F) :
    ∀ ops : List (FlatOperation F),
      FlatOperation.constraints (ops.map (mapAssertOp f)) =
        (FlatOperation.constraints ops).map f
  | [] => rfl
  | .assert _ :: ops => by simp [mapAssertOp, FlatOperation.constraints, constraints_map_mapAssertOp f ops]
  | .witness _ _ :: ops => by simp [mapAssertOp, FlatOperation.constraints, constraints_map_mapAssertOp f ops]
  | .lookup _ :: ops => by simp [mapAssertOp, FlatOperation.constraints, constraints_map_mapAssertOp f ops]
  | .interact _ :: ops => by simp [mapAssertOp, FlatOperation.constraints, constraints_map_mapAssertOp f ops]

omit [FiniteField F] in
theorem constraints_reverse (ops : List (FlatOperation F)) :
    FlatOperation.constraints ops.reverse = (FlatOperation.constraints ops).reverse := by
  induction ops using FlatOperation.induct <;>
    simp_all [FlatOperation.constraints, FlatOperation.constraints_append]

omit [FiniteField F] in
theorem constraints_append_singleton_assert (pre : List (FlatOperation F)) (e : Expression F) :
    FlatOperation.constraints (pre ++ [.assert e]) = FlatOperation.constraints pre ++ [e] := by
  rw [FlatOperation.constraints_append]; rfl

omit [FiniteField F] in
theorem constraints_append_singleton_other (pre : List (FlatOperation F)) (op : FlatOperation F)
    (h : ∀ e, op ≠ .assert e) :
    FlatOperation.constraints (pre ++ [op]) = FlatOperation.constraints pre := by
  rw [FlatOperation.constraints_append]
  cases op with
  | assert e => exact absurd rfl (h e)
  | witness _ _ => simp [FlatOperation.constraints]
  | lookup _ => simp [FlatOperation.constraints]
  | interact _ => simp [FlatOperation.constraints]

/-! ## Correctness of one round -/

/-- The fold invariant for one simplification round. -/
structure RoundInv (fb : ℕ → Bool) (pre : List (FlatOperation F)) (st : State F) : Prop where
  acyclic : Acyclic st.steps
  mapWF : ∀ (x : ℕ) (r : Lin F), st.map[x]? = some r → LinWF r
  mapSync : ∀ (x : ℕ) (r : Lin F), st.map[x]? = some r → (x, r) ∈ st.steps
  mapDom : ∀ x, st.map.contains x = true ↔ ∃ r, (x, r) ∈ st.steps
  forbidden : ∀ x r, (x, r) ∈ st.steps → fb x = false
  shape : dropAsserts st.kept.reverse = dropAsserts pre
  fwd : ∀ env : Environment F, (∀ e ∈ FlatOperation.constraints pre, Expression.eval env e = 0) →
    (∀ x r, (x, r) ∈ st.steps → env.get x = evalLin env r) ∧
    ∀ e ∈ FlatOperation.constraints st.kept, Expression.eval env e = 0
  bwd : ∀ env : Environment F,
    (∀ x r, (x, r) ∈ st.steps → env.get x = evalLin env r) →
    (∀ e ∈ FlatOperation.constraints st.kept, Expression.eval env e = 0) →
    ∀ e ∈ FlatOperation.constraints pre, Expression.eval env e = 0

theorem RoundInv.respectsMap {fb : ℕ → Bool} {pre : List (FlatOperation F)} {st : State F}
    (hinv : RoundInv fb pre st) {env : Environment F}
    (hsteps : ∀ x r, (x, r) ∈ st.steps → env.get x = evalLin env r) :
    RespectsMap env st.map :=
  fun x r hx => hsteps x r (hinv.mapSync x r hx)

theorem inv_init (fb : ℕ → Bool) : RoundInv fb [] ({} : State F) where
  acyclic := trivial
  mapWF := fun _ _ h => by simp at h
  mapSync := fun _ _ h => by simp at h
  mapDom := fun _ => by simp
  forbidden := fun _ _ h => by simp at h
  shape := rfl
  fwd := fun _ _ => ⟨fun _ _ h => by simp at h, fun _ h => by simp [FlatOperation.constraints] at h⟩
  bwd := fun _ _ _ _ h => by simp [FlatOperation.constraints] at h

theorem step_inv_other {fb : ℕ → Bool} {pre : List (FlatOperation F)} {st : State F}
    (hinv : RoundInv fb pre st) (op : FlatOperation F) (h : ∀ e, op ≠ .assert e) :
    RoundInv fb (pre ++ [op]) { st with kept := op :: st.kept } := by
  obtain ⟨hacyc, hwf, hsync, hdom, hforb, hstr, hfwd, hbwd⟩ := hinv
  have hc : FlatOperation.constraints (op :: st.kept) = FlatOperation.constraints st.kept := by
    cases op with
    | assert e => exact absurd rfl (h e)
    | witness _ _ => rfl
    | lookup _ => rfl
    | interact _ => rfl
  refine ⟨hacyc, hwf, hsync, hdom, hforb, ?_, ?_, ?_⟩
  · show dropAsserts (op :: st.kept).reverse = dropAsserts (pre ++ [op])
    rw [List.reverse_cons, dropAsserts_append, dropAsserts_append, hstr]
  · intro env henv
    rw [constraints_append_singleton_other pre op h] at henv
    rw [hc]
    exact hfwd env henv
  · intro env hr hk
    rw [hc] at hk
    rw [constraints_append_singleton_other pre op h]
    exact hbwd env hr hk

theorem step_inv_assert {fb : ℕ → Bool} {m : ℕ} {pre : List (FlatOperation F)} {st : State F}
    (hinv : RoundInv fb pre st) (e : Expression F) :
    RoundInv fb (pre ++ [.assert e]) (step fb m st (.assert e)) := by
  have hwf := hinv.mapWF
  have hdom := hinv.mapDom
  simp only [step]
  cases haux : substExprAux (resolveVar st.map resolveFuel) e with
  | inr e' =>
    dsimp only
    have heval : ∀ env : Environment F,
        (∀ x r, (x, r) ∈ st.steps → env.get x = evalLin env r) →
        Expression.eval env e' = Expression.eval env e := by
      intro env hsteps
      have h := evalSum_substExprAux (evalLin_resolveVar (hinv.respectsMap hsteps) resolveFuel) e
      rw [haux] at h
      exact h
    refine ⟨hinv.acyclic, hinv.mapWF, hinv.mapSync, hinv.mapDom, hinv.forbidden, ?_, ?_, ?_⟩
    · show dropAsserts (FlatOperation.assert e' :: st.kept).reverse = dropAsserts (pre ++ [.assert e])
      rw [List.reverse_cons, dropAsserts_append, dropAsserts_append, hinv.shape]; rfl
    · intro env henv
      rw [constraints_append_singleton_assert] at henv
      obtain ⟨hsteps, hk⟩ := hinv.fwd env (fun a ha => henv a (List.mem_append_left _ ha))
      refine ⟨hsteps, fun a ha => ?_⟩
      simp only [FlatOperation.constraints, List.mem_cons] at ha
      rcases ha with rfl | ha
      · rw [heval env hsteps]
        exact henv e (List.mem_append_right _ (List.mem_singleton_self _))
      · exact hk a ha
    · intro env hsteps hk
      rw [constraints_append_singleton_assert]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hinv.bwd env hsteps (fun b hb => hk b (List.mem_cons_of_mem _ hb)) a ha
      · rw [List.mem_singleton.mp ha, ← heval env hsteps]
        exact hk e' (List.mem_cons_self ..)
  | inl l =>
    dsimp only
    have hlWF : LinWF l := linWF_substExprAux (linWF_resolveVar hwf resolveFuel) haux
    have heval : ∀ env : Environment F,
        (∀ x r, (x, r) ∈ st.steps → env.get x = evalLin env r) →
        evalLin env l = Expression.eval env e := by
      intro env hsteps
      have h := evalSum_substExprAux (evalLin_resolveVar (hinv.respectsMap hsteps) resolveFuel) e
      rw [haux] at h
      exact h
    cases hcl : classify fb st.map.contains m l with
    | drop =>
      dsimp only
      refine ⟨hinv.acyclic, hinv.mapWF, hinv.mapSync, hinv.mapDom, hinv.forbidden, ?_, ?_, ?_⟩
      · show dropAsserts st.kept.reverse = dropAsserts (pre ++ [.assert e])
        rw [dropAsserts_append, hinv.shape]; simp [dropAsserts]
      · intro env henv
        rw [constraints_append_singleton_assert] at henv
        exact hinv.fwd env (fun a ha => henv a (List.mem_append_left _ ha))
      · intro env hsteps hk
        rw [constraints_append_singleton_assert]
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hinv.bwd env hsteps hk a ha
        · rw [List.mem_singleton.mp ha, ← heval env hsteps]
          exact classify_drop hcl env
    | subst x r =>
      dsimp only
      obtain ⟨hfx, hinx, hxr, hr_not_in, hrWF, hcx⟩ := classify_subst hlWF hcl
      have hx_not_steps : ∀ y ry, (y, ry) ∈ st.steps → y ≠ x := by
        intro y ry hy heq
        subst heq
        have hc := (hdom y).mpr ⟨ry, hy⟩
        rw [hc] at hinx
        exact Bool.noConfusion hinx
      have hr_not_steps : ∀ v ∈ keys r.2, v ≠ x ∧ ∀ y ry, (y, ry) ∈ st.steps → y ≠ v := by
        intro v hv
        refine ⟨fun heq => hxr (heq ▸ hv), fun y ry hy heq => ?_⟩
        subst heq
        have hc := (hdom y).mpr ⟨ry, hy⟩
        rw [hr_not_in y hv] at hc
        exact Bool.noConfusion hc
      refine ⟨⟨hinv.acyclic, hx_not_steps, hr_not_steps⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        · subst hxz
          simp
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
      · show dropAsserts st.kept.reverse = dropAsserts (pre ++ [.assert e])
        rw [dropAsserts_append, hinv.shape]; simp [dropAsserts]
      · intro env henv
        rw [constraints_append_singleton_assert] at henv
        obtain ⟨hsteps, hk⟩ := hinv.fwd env (fun a ha => henv a (List.mem_append_left _ ha))
        have he0 : Expression.eval env e = 0 := henv e (List.mem_append_right _ (List.mem_singleton_self _))
        have hxeq : env.get x = evalLin env r := (hcx env).mp (by rw [heval env hsteps]; exact he0)
        refine ⟨fun z rz hz => ?_, hk⟩
        rcases List.mem_cons.mp hz with heq | hmem
        · injection heq with hzx hrz; subst hzx; subst hrz; exact hxeq
        · exact hsteps z rz hmem
      · intro env hsteps hk
        have hsteps' : ∀ z rz, (z, rz) ∈ st.steps → env.get z = evalLin env rz :=
          fun z rz hz => hsteps z rz (List.mem_cons_of_mem _ hz)
        have hxeq : env.get x = evalLin env r := hsteps x r (List.mem_cons_self ..)
        rw [constraints_append_singleton_assert]
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hinv.bwd env hsteps' hk a ha
        · rw [List.mem_singleton.mp ha, ← heval env hsteps']
          exact (hcx env).mpr hxeq
    | keep =>
      dsimp only
      refine ⟨hinv.acyclic, hinv.mapWF, hinv.mapSync, hinv.mapDom, hinv.forbidden, ?_, ?_, ?_⟩
      · show dropAsserts (FlatOperation.assert (linToExpr l) :: st.kept).reverse =
          dropAsserts (pre ++ [.assert e])
        rw [List.reverse_cons, dropAsserts_append, dropAsserts_append, hinv.shape]; rfl
      · intro env henv
        rw [constraints_append_singleton_assert] at henv
        obtain ⟨hsteps, hk⟩ := hinv.fwd env (fun a ha => henv a (List.mem_append_left _ ha))
        refine ⟨hsteps, fun a ha => ?_⟩
        simp only [FlatOperation.constraints, List.mem_cons] at ha
        rcases ha with rfl | ha
        · rw [eval_linToExpr, heval env hsteps]
          exact henv e (List.mem_append_right _ (List.mem_singleton_self _))
        · exact hk a ha
      · intro env hsteps hk
        rw [constraints_append_singleton_assert]
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hinv.bwd env hsteps (fun b hb => hk b (List.mem_cons_of_mem _ hb)) a ha
        · rw [List.mem_singleton.mp ha, ← heval env hsteps, ← eval_linToExpr]
          exact hk (linToExpr l) (List.mem_cons_self ..)

theorem step_inv {fb : ℕ → Bool} {m : ℕ} {pre : List (FlatOperation F)} {st : State F}
    (hinv : RoundInv fb pre st) (op : FlatOperation F) : RoundInv fb (pre ++ [op]) (step fb m st op) := by
  cases op with
  | assert e => exact step_inv_assert hinv e
  | witness n c => exact step_inv_other hinv (.witness n c) (fun _ h => by cases h)
  | lookup l => exact step_inv_other hinv (.lookup l) (fun _ h => by cases h)
  | interact i => exact step_inv_other hinv (.interact i) (fun _ h => by cases h)

theorem foldl_inv {fb : ℕ → Bool} {m : ℕ} :
    ∀ (ops pre : List (FlatOperation F)) (st : State F),
      RoundInv fb pre st → RoundInv fb (pre ++ ops) (ops.foldl (step fb m) st)
  | [], pre, st, h => by rw [List.append_nil]; exact h
  | op :: ops, pre, st, h => by
    rw [List.foldl_cons, ← List.singleton_append, ← List.append_assoc]
    exact foldl_inv ops (pre ++ [op]) (step fb m st op) (step_inv h op)

/-- Non-assert operations are unchanged by one simplification round. -/
theorem dropAsserts_simplifyFlatOnce (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F)) :
    dropAsserts (simplifyFlatOnce fb m ops).1 = dropAsserts ops := by
  have hinv := foldl_inv (fb := fb) (m := m) ops [] {} (inv_init fb)
  rw [List.nil_append] at hinv
  unfold simplifyFlatOnce
  dsimp only
  split_ifs
  · exact hinv.shape
  · rw [dropAsserts_map_mapAssertOp]
    exact hinv.shape

/-- Non-assert operations are unchanged by multi-round simplification. -/
theorem dropAsserts_simplifyFlatRounds (fb : ℕ → Bool) (m : ℕ) :
    ∀ (rounds : ℕ) (ops : List (FlatOperation F)),
      dropAsserts (simplifyFlatRounds fb m rounds ops) = dropAsserts ops
  | 0, _ => rfl
  | rounds + 1, ops => by
    unfold simplifyFlatRounds
    dsimp only
    split_ifs
    · rw [dropAsserts_simplifyFlatRounds fb m rounds, dropAsserts_simplifyFlatOnce]
    · exact dropAsserts_simplifyFlatOnce fb m ops

/-- Non-assert operations are unchanged by `simplifyFlat`. -/
theorem dropAsserts_simplifyFlat (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (maxRounds : ℕ) :
    dropAsserts (simplifyFlat fb m ops maxRounds) = dropAsserts ops :=
  dropAsserts_simplifyFlatRounds fb m maxRounds ops

/-- Variables occurring in a lookup's entry. -/
def lookupVars (l : Lookup F) : List ℕ := l.entry.toList.flatMap Expression.vars

theorem Lookup.contains_congr {l : Lookup F} {env env' : Environment F}
    (hdata : env.data = env'.data) (h : ∀ v ∈ lookupVars l, env.get v = env'.get v) :
    l.Contains env ↔ l.Contains env' := by
  have hmap : l.entry.map env = l.entry.map env' := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map]
    apply Expression.eval_congr
    intro v hv
    apply h
    simp only [lookupVars, List.mem_flatMap]
    exact ⟨l.entry[i], by simp, hv⟩
  simp only [Lookup.Contains, hmap, hdata]

/-- Completeness of one simplification round: the same environment satisfies the simplified ops. -/
theorem simplifyFlatOnce_complete (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (env : Environment F) (h : ConstraintsHoldFlat env ops) :
    ConstraintsHoldFlat env (simplifyFlatOnce fb m ops).1 := by
  have hinv := foldl_inv (fb := fb) (m := m) ops [] {} (inv_init fb)
  rw [List.nil_append] at hinv
  rw [FlatOperation.constraintsHoldFlat_iff_forall_mem] at h ⊢
  obtain ⟨hasserts, hlookups⟩ := h
  obtain ⟨hsteps, hk⟩ := hinv.fwd env hasserts
  have hlook' : ∀ l ∈ FlatOperation.lookups (simplifyFlatOnce fb m ops).1, l.Contains env := by
    intro l hl
    apply hlookups
    rw [← lookups_dropAsserts, ← dropAsserts_simplifyFlatOnce fb m ops, lookups_dropAsserts]
    exact hl
  refine ⟨?_, hlook'⟩
  unfold simplifyFlatOnce
  dsimp only
  split_ifs with hemp
  · intro e he
    rw [constraints_reverse, List.mem_reverse] at he
    exact hk e he
  · intro e he
    rw [constraints_map_mapAssertOp, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [constraints_reverse, List.mem_reverse] at he'
    have hres : RespectsMap env (resolveAll (ops.foldl (step fb m) {}).steps) :=
      respects_resolveAll hsteps
    rw [eval_substExpr (evalLin_lookupMap hres)]
    exact hk e' he'

/-- Soundness of one simplification round: an environment satisfying the simplified operations
extends, agreeing on forbidden variables and `data`, to one satisfying the original operations. -/
theorem simplifyFlatOnce_sound (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (hlv : ∀ l ∈ FlatOperation.lookups ops, ∀ v ∈ lookupVars l, fb v = true)
    (env : Environment F) (h : ConstraintsHoldFlat env (simplifyFlatOnce fb m ops).1) :
    ∃ env' : Environment F, (∀ v, fb v = true → env'.get v = env.get v) ∧ env'.data = env.data ∧
      ConstraintsHoldFlat env' ops := by
  have hinv := foldl_inv (fb := fb) (m := m) ops [] {} (inv_init fb)
  rw [List.nil_append] at hinv
  set st := ops.foldl (step fb m) {}
  have hlook' : ∀ l ∈ FlatOperation.lookups ops, l.Contains env := by
    intro l hl
    have hl' : l ∈ FlatOperation.lookups (simplifyFlatOnce fb m ops).1 := by
      rw [← lookups_dropAsserts, dropAsserts_simplifyFlatOnce fb m ops, lookups_dropAsserts]
      exact hl
    exact (FlatOperation.constraintsHoldFlat_iff_forall_mem.mp h).2 l hl'
  unfold simplifyFlatOnce at h
  dsimp only at h
  split_ifs at h with hemp
  · have hnil : st.steps = [] := List.isEmpty_iff.mp hemp
    refine ⟨env, fun _ _ => rfl, rfl, ?_⟩
    rw [FlatOperation.constraintsHoldFlat_iff_forall_mem] at h ⊢
    refine ⟨hinv.bwd env (fun _ _ hx => by rw [hnil] at hx; simp at hx) ?_, hlook'⟩
    intro e he
    exact h.1 e (by rw [constraints_reverse, List.mem_reverse]; exact he)
  · set env' := extendAcyclic env st.steps
    have hagree : ∀ v, fb v = true → env'.get v = env.get v := by
      intro v hv
      apply extendAcyclic_get_of_not_mem
      intro y ry hy heq
      subst heq
      have hf := hinv.forbidden y ry hy
      rw [hv] at hf
      exact Bool.noConfusion hf
    refine ⟨env', hagree, extendAcyclic_data env st.steps, ?_⟩
    rw [FlatOperation.constraintsHoldFlat_iff_forall_mem] at h ⊢
    obtain ⟨hasserts, _⟩ := h
    have hsteps' : ∀ x r, (x, r) ∈ st.steps → env'.get x = evalLin env' r :=
      respects_extendAcyclic hinv.acyclic env
    have hres' : RespectsMap env' (resolveAll st.steps) := respects_resolveAll hsteps'
    refine ⟨hinv.bwd env' hsteps' ?_, ?_⟩
    · intro e he
      have hmem : substExpr (lookupMap (resolveAll st.steps)) e ∈
          FlatOperation.constraints (st.kept.reverse.map (mapAssertOp (substExpr (lookupMap (resolveAll st.steps))))) := by
        rw [constraints_map_mapAssertOp, List.mem_map]
        exact ⟨e, by rw [constraints_reverse, List.mem_reverse]; exact he, rfl⟩
      have h1 : Expression.eval env (substExpr (lookupMap (resolveAll st.steps)) e) = 0 :=
        hasserts _ hmem
      have h2 : Expression.eval env' (substExpr (lookupMap (resolveAll st.steps)) e) =
          Expression.eval env (substExpr (lookupMap (resolveAll st.steps)) e) := by
        apply Expression.eval_congr
        intro u hu
        apply extendAcyclic_get_of_not_mem
        exact vars_substExpr (fun v u hu => keys_lookupMap_resolveAll_not_mem hinv.acyclic v hu) e hu
      rw [← eval_substExpr (evalLin_lookupMap hres'), h2, h1]
    · intro l hl
      rw [Lookup.contains_congr (extendAcyclic_data env st.steps)
        (fun v hv => hagree v (hlv l hl v hv))]
      exact hlook' l hl

/-- **Completeness of multi-round simplification**: the same environment satisfies the
simplified operations. -/
theorem simplifyFlatRounds_complete (fb : ℕ → Bool) (m : ℕ) :
    ∀ (rounds : ℕ) (ops : List (FlatOperation F)) (env : Environment F),
      ConstraintsHoldFlat env ops →
      ConstraintsHoldFlat env (simplifyFlatRounds fb m rounds ops)
  | 0, _, _, h => h
  | rounds + 1, ops, env, h => by
    unfold simplifyFlatRounds
    dsimp only
    split_ifs
    · exact simplifyFlatRounds_complete fb m rounds _ env (simplifyFlatOnce_complete fb m ops env h)
    · exact simplifyFlatOnce_complete fb m ops env h

/-- **Soundness of multi-round simplification**: an environment satisfying the simplified
operations extends, agreeing on forbidden variables and `data`, to one satisfying the original. -/
theorem simplifyFlatRounds_sound (fb : ℕ → Bool) (m : ℕ) :
    ∀ (rounds : ℕ) (ops : List (FlatOperation F)),
      (∀ l ∈ FlatOperation.lookups ops, ∀ v ∈ lookupVars l, fb v = true) →
      ∀ (env : Environment F),
        ConstraintsHoldFlat env (simplifyFlatRounds fb m rounds ops) →
        ∃ env' : Environment F, (∀ v, fb v = true → env'.get v = env.get v) ∧
          env'.data = env.data ∧ ConstraintsHoldFlat env' ops
  | 0, _, _, env, h => ⟨env, fun _ _ => rfl, rfl, h⟩
  | rounds + 1, ops, hlv, env, h => by
    unfold simplifyFlatRounds at h
    dsimp only at h
    split_ifs at h
    · have hlv' : ∀ l ∈ FlatOperation.lookups (simplifyFlatOnce fb m ops).1,
          ∀ v ∈ lookupVars l, fb v = true := by
        intro l hl
        apply hlv l
        rw [← lookups_dropAsserts, ← dropAsserts_simplifyFlatOnce fb m ops, lookups_dropAsserts]
        exact hl
      obtain ⟨env1, h1, hd1, hflat1⟩ :=
        simplifyFlatRounds_sound fb m rounds _ hlv' env h
      obtain ⟨env2, h2, hd2, hflat2⟩ :=
        simplifyFlatOnce_sound fb m ops hlv env1 hflat1
      exact ⟨env2, fun v hv => (h2 v hv).trans (h1 v hv), hd2.trans hd1, hflat2⟩
    · exact simplifyFlatOnce_sound fb m ops hlv env h

/-- **Completeness of `simplifyFlat`**. -/
theorem simplifyFlat_complete (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (env : Environment F) (h : ConstraintsHoldFlat env ops) (maxRounds : ℕ) :
    ConstraintsHoldFlat env (simplifyFlat fb m ops maxRounds) :=
  simplifyFlatRounds_complete fb m maxRounds ops env h

/-- **Soundness of `simplifyFlat`**. -/
theorem simplifyFlat_sound (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (hlv : ∀ l ∈ FlatOperation.lookups ops, ∀ v ∈ lookupVars l, fb v = true)
    (env : Environment F) (maxRounds : ℕ)
    (h : ConstraintsHoldFlat env (simplifyFlat fb m ops maxRounds)) :
    ∃ env' : Environment F, (∀ v, fb v = true → env'.get v = env.get v) ∧ env'.data = env.data ∧
      ConstraintsHoldFlat env' ops :=
  simplifyFlatRounds_sound fb m maxRounds ops hlv env h

end Circuit.Simplify

end Clean
