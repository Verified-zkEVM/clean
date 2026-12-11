/-
Certified multi-round linear constraint simplification on `List (FlatOperation F)`.
Automatically protects caller-specified forbidden variables and all variables
occurring in `.lookup` operations, preserving `ConstraintsHoldFlat` (soundness
and completeness).
-/
module

public import Clean.Circuit.Operations
public import Clean.Utils.LinearElim
public import Std.Data.HashMap
public import Std.Data.HashSet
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

namespace Circuit.Simplify

open LinearElim

/-! ## Rendering linear forms as expressions -/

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

/-- Render an affine linear form as a compact expression. -/
def linToExpr (l : Aff F) : Expression F :=
  match l.2 with
  | [] => .const l.1
  | (v, c) :: rest =>
    let body := rest.foldl (fun acc (w, d) => .add acc (termToExpr w d)) (termToExpr v c)
    if l.1 = 0 then body else .add (.const l.1) body

private theorem eval_foldl_terms (env : Environment F) (acc : Expression F) :
    ∀ rest : List (ℕ × F),
      Expression.eval env (rest.foldl (fun acc (w, d) => .add acc (termToExpr w d)) acc) =
        Expression.eval env acc + evalTerms env.get rest
  | [] => by simp
  | (w, d) :: tl => by
    simp only [List.foldl_cons, eval_foldl_terms, Expression.eval, eval_termToExpr, evalTerms_cons]
    ring

theorem eval_linToExpr (env : Environment F) (l : Aff F) :
    Expression.eval env (linToExpr l) = evalAff env.get l := by
  rcases l with ⟨k, lc⟩
  cases lc with
  | nil => simp [linToExpr, Expression.eval, evalAff]
  | cons hd tl =>
    obtain ⟨v, c⟩ := hd
    simp only [linToExpr]
    split_ifs with hk
    · rw [eval_foldl_terms, eval_termToExpr]
      simp [evalAff, hk]
    · simp only [Expression.eval, eval_foldl_terms, eval_termToExpr, evalAff, evalTerms_cons]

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

theorem vars_linToExpr (l : Aff F) {u : ℕ} (hu : u ∈ (linToExpr l).vars) : u ∈ keys l.2 := by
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

/-! ## Bottom-up substitution and linear normalization of expressions -/

/-- Bottom-up substitution and linear normalization of an expression.
Every linear sub-expression stays in canonical `Aff F` form, preventing AST blowup and
automatically detecting constant factors after cancellation (e.g. `(x - x + 3) * y`). -/
def substExprAux (lookup : ℕ → Aff F) : Expression F → Sum (Aff F) (Expression F)
  | .var v => .inl (lookup v.index)
  | .const c => .inl (c, [])
  | .add a b =>
    match substExprAux lookup a, substExprAux lookup b with
    | .inl la, .inl lb => .inl (addAff la lb)
    | .inl la, .inr eb =>
      if la.1 = 0 ∧ la.2.isEmpty then .inr eb else .inr (.add (linToExpr la) eb)
    | .inr ea, .inl lb =>
      if lb.1 = 0 ∧ lb.2.isEmpty then .inr ea else .inr (.add ea (linToExpr lb))
    | .inr ea, .inr eb => .inr (.add ea eb)
  | .mul a b =>
    match substExprAux lookup a, substExprAux lookup b with
    | .inl la, .inl lb =>
      if la.2.isEmpty then .inl (scaleAff la.1 lb)
      else if lb.2.isEmpty then .inl (scaleAff lb.1 la)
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
def substExpr (lookup : ℕ → Aff F) (e : Expression F) : Expression F :=
  match substExprAux lookup e with
  | .inl l => linToExpr l
  | .inr e' => e'

/-- Normalize an expression into a canonical `Aff F` if it is linear. -/
def toLinear? (e : Expression F) : Option (Aff F) :=
  match substExprAux (fun v => (0, [(v, 1)])) e with
  | .inl l => some l
  | .inr _ => none

/-- Semantic value of `Sum (Aff F) (Expression F)` under `env`. -/
def evalSum (env : Environment F) : Sum (Aff F) (Expression F) → F
  | .inl l => evalAff env.get l
  | .inr e => Expression.eval env e

theorem evalSum_substExprAux {env : Environment F} {lookup : ℕ → Aff F}
    (hlook : ∀ v, evalAff env.get (lookup v) = env.get v) :
    ∀ e : Expression F, evalSum env (substExprAux lookup e) = Expression.eval env e
  | .var v => hlook v.index
  | .const c => by simp [substExprAux, evalSum, evalAff, Expression.eval]
  | .add a b => by
    have ha := evalSum_substExprAux hlook a
    have hb := evalSum_substExprAux hlook b
    simp only [substExprAux, Expression.eval]
    cases h1 : substExprAux lookup a <;> cases h2 : substExprAux lookup b <;>
      rw [h1] at ha <;> rw [h2] at hb <;> dsimp only
    · simp only [evalSum, evalAff_addAff] at ha hb ⊢
      rw [ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h0
      · have hnil : (↑_ : List (ℕ × F)) = [] := List.isEmpty_iff.mp h0.2
        simp only [evalAff, h0.1, hnil, evalTerms_nil, add_zero] at ha
        simp only [evalSum, ← ha, ← hb, zero_add]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h0
      · have hnil : (↑_ : List (ℕ × F)) = [] := List.isEmpty_iff.mp h0.2
        simp only [evalAff, h0.1, hnil, evalTerms_nil, add_zero] at hb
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
        simp only [evalAff, hnil, evalTerms_nil, add_zero] at ha
        simp only [evalSum, evalAff_scaleAff, ha, hb]
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalAff, hnil, evalTerms_nil, add_zero] at hb
        simp only [evalSum, evalAff_scaleAff, ha, hb]
        ring
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h1e h0 h1k
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalAff, hnil, evalTerms_nil, add_zero, h0] at ha
        simp only [evalSum, evalAff, evalTerms_nil, add_zero, ← ha, zero_mul]
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalAff, hnil, evalTerms_nil, add_zero, h1k] at ha
        simp only [evalSum, ← ha, ← hb, one_mul]
      · have hnil := List.isEmpty_iff.mp h1e
        simp only [evalAff, hnil, evalTerms_nil, add_zero] at ha
        simp only [evalSum, Expression.eval, ha, hb]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum] at ha hb
      split_ifs with h2e h0 h1k
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalAff, hnil, evalTerms_nil, add_zero, h0] at hb
        simp only [evalSum, evalAff, evalTerms_nil, add_zero, ← hb, mul_zero]
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalAff, hnil, evalTerms_nil, add_zero, h1k] at hb
        simp only [evalSum, ← ha, ← hb, mul_one]
      · have hnil := List.isEmpty_iff.mp h2e
        simp only [evalAff, hnil, evalTerms_nil, add_zero] at hb
        simp only [evalSum, Expression.eval, ha, hb]
      · simp only [evalSum, Expression.eval, eval_linToExpr, ha, hb]
    · simp only [evalSum, Expression.eval] at ha hb ⊢
      rw [ha, hb]

theorem eval_substExpr {env : Environment F} {lookup : ℕ → Aff F}
    (hlook : ∀ v, evalAff env.get (lookup v) = env.get v) (e : Expression F) :
    Expression.eval env (substExpr lookup e) = Expression.eval env e := by
  have h := evalSum_substExprAux hlook e
  unfold substExpr
  cases haux : substExprAux lookup e with
  | inl l => rw [haux] at h; rw [eval_linToExpr]; exact h
  | inr e' => rw [haux] at h; exact h

theorem affWF_substExprAux {lookup : ℕ → Aff F} (hwf : ∀ v, AffWF (lookup v)) :
    ∀ {e : Expression F} {l : Aff F}, substExprAux lookup e = .inl l → AffWF l
  | .var v, l, h => by
    simp only [substExprAux, Sum.inl.injEq] at h
    rw [← h]
    exact hwf v.index
  | .const c, l, h => by
    simp only [substExprAux, Sum.inl.injEq] at h
    rw [← h]
    exact termsWF_nil
  | .add a b, l, h => by
    simp only [substExprAux] at h
    cases ha : substExprAux lookup a with
    | inl la =>
      cases hb : substExprAux lookup b with
      | inl lb =>
        simp only [ha, hb, Sum.inl.injEq] at h
        rw [← h]
        exact affWF_addAff (affWF_substExprAux hwf ha) (affWF_substExprAux hwf hb)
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
          exact affWF_scaleAff la.1 (affWF_substExprAux hwf hb)
        · injection h with h; rw [← h]
          exact affWF_scaleAff lb.1 (affWF_substExprAux hwf ha)
      | inr eb =>
        simp only [ha, hb] at h
        split_ifs at h
        injection h with h; rw [← h]
        exact termsWF_nil
    | inr ea =>
      cases hb : substExprAux lookup b with
      | inl lb =>
        simp only [ha, hb] at h
        split_ifs at h
        injection h with h; rw [← h]
        exact termsWF_nil
      | inr eb => simp only [ha, hb] at h; cases h

/-- Variables occurring in a `Sum (Aff F) (Expression F)`. -/
def sumVars : Sum (Aff F) (Expression F) → List ℕ
  | .inl l => keys l.2
  | .inr e => e.vars

theorem sumVars_substExprAux {lookup : ℕ → Aff F} {P : ℕ → Prop}
    (hlook : ∀ v, ∀ u ∈ keys (lookup v).2, P u) :
    ∀ (e : Expression F) {u : ℕ}, u ∈ sumVars (substExprAux lookup e) → P u
  | .var v, u, hu => hlook v.index u hu
  | .const _, _, hu => by simp [substExprAux, sumVars, keys] at hu
  | .add a b, u, hu => by
    simp only [substExprAux] at hu
    cases ha : substExprAux lookup a <;> cases hb : substExprAux lookup b <;>
      simp only [ha, hb] at hu
    · rcases mem_keys_addAff hu with h | h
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
      · exact sumVars_substExprAux hlook b (by rw [hb]; exact mem_keys_scaleAff hu)
      · exact sumVars_substExprAux hlook a (by rw [ha]; exact mem_keys_scaleAff hu)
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

theorem vars_substExpr {lookup : ℕ → Aff F} {P : ℕ → Prop}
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

/-! ## Classifying linear asserts -/

inductive Action (F : Type) where
  | drop
  | subst (x : ℕ) (r : Aff F)
  | keep

/-- Classify a normalized linear form `k + Σ cᵢ·vᵢ = 0`:
drop `0 = 0`, solve for the largest-index non-forbidden variable when the form has at most
`maxVars + 1` variables and none are already eliminated, or keep otherwise (preserving `k ≠ 0`). -/
def classify (fb : ℕ → Bool) (inMap : ℕ → Bool) (maxVars : ℕ) (l : Aff F) : Action F :=
  if l.2.isEmpty then
    if l.1 = 0 then .drop else .keep
  else if l.2.length ≤ maxVars + 1 && l.2.all (fun (v, _) => !inMap v) then
    match solvePivot fb (fun _ => (0, 0)) l.1 l.2 with
    | some (x, r) => .subst x r
    | none => .keep
  else .keep

theorem classify_drop {fb inMap : ℕ → Bool} {m : ℕ} {l : Aff F}
    (h : classify fb inMap m l = .drop) (env : Environment F) : evalAff env.get l = 0 := by
  unfold classify at h
  split_ifs at h with h1 h2 h3
  · have hnil := List.isEmpty_iff.mp h1
    simp [evalAff, hnil, h2]
  · cases hp : solvePivot fb (fun _ => (0, 0)) l.1 l.2 <;> rw [hp] at h <;> cases h

theorem classify_subst {fb inMap : ℕ → Bool} {m : ℕ} {l : Aff F} {x : ℕ} {r : Aff F}
    (hl : AffWF l) (h : classify fb inMap m l = .subst x r) :
    fb x = false ∧ inMap x = false ∧ x ∉ keys r.2 ∧
    (∀ v ∈ keys r.2, inMap v = false) ∧ AffWF r ∧
    (∀ env : Environment F, evalAff env.get l = 0 ↔ env.get x = evalAff env.get r) := by
  unfold classify at h
  split_ifs at h with h1 h2 h3
  · cases hp : solvePivot fb (fun _ => (0, 0)) l.1 l.2 with
    | none => rw [hp] at h; cases h
    | some p =>
      obtain ⟨y, ry⟩ := p
      rw [hp] at h
      injection h with hx hr
      subst hx; subst hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h3
      have hall : ∀ i ∈ keys l.2, inMap i = false := fun i hi => by
        obtain ⟨c, hic⟩ := mem_keys.mp hi
        exact h3.2 (i, c) hic
      obtain ⟨hfb, hinx, hxr, hr_not_in, hrWF, _, heq⟩ := solvePivot_spec hl hall hp
      exact ⟨hfb, hinx, hxr, hr_not_in, hrWF, fun env => heq env.get⟩

/-! ## Single-round and multi-round simplification pass -/

/-- Apply an expression rewrite to an operation: only asserts change. -/
def mapAssertOp (f : Expression F → Expression F) : FlatOperation F → FlatOperation F
  | .assert e => .assert (f e)
  | op => op

/-- State of one forward simplification round. -/
structure State (F : Type) [FiniteField F] where
  map : Std.HashMap ℕ (Aff F) := ∅
  /-- Eliminated variables in newest-first order. -/
  steps : List (ℕ × Aff F) := []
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

/-- One round of certified simplification on flat operations. Returns `(simplifiedOps, changed)`. -/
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

/-- Variables occurring in a lookup's entry. -/
def lookupVars (l : Lookup F) : List ℕ := l.entry.toList.flatMap Expression.vars

/-- Collect all variable indices occurring in `.lookup` operations of `ops` into a `Std.HashSet`. -/
def collectLookupVars (ops : List (FlatOperation F)) : Std.HashSet ℕ :=
  (FlatOperation.lookups ops).foldl
    (fun acc l => (lookupVars l).foldl (fun s v => s.insert v) acc) ∅

/-- Certified multi-round simplification pass on flat operations.
`fb` marks caller-forbidden variables (never eliminated); variables occurring in `.lookup`
operations are automatically protected as well so soundness holds unconditionally for any `fb`. -/
def simplifyFlat (fb : ℕ → Bool) (maxVars : ℕ) (ops : List (FlatOperation F))
    (maxRounds : ℕ := 10) : List (FlatOperation F) :=
  let lookupSet := collectLookupVars ops
  let fb' (v : ℕ) : Bool := fb v || lookupSet.contains v
  simplifyFlatRounds fb' maxVars maxRounds ops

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
  elim : ElimInv fb st.map st.steps
  shape : dropAsserts st.kept.reverse = dropAsserts pre
  fwd : ∀ env : Environment F, (∀ e ∈ FlatOperation.constraints pre, Expression.eval env e = 0) →
    (∀ x r, (x, r) ∈ st.steps → env.get x = evalAff env.get r) ∧
    ∀ e ∈ FlatOperation.constraints st.kept, Expression.eval env e = 0
  bwd : ∀ env : Environment F,
    (∀ x r, (x, r) ∈ st.steps → env.get x = evalAff env.get r) →
    (∀ e ∈ FlatOperation.constraints st.kept, Expression.eval env e = 0) →
    ∀ e ∈ FlatOperation.constraints pre, Expression.eval env e = 0

theorem inv_init (fb : ℕ → Bool) : RoundInv fb [] ({} : State F) where
  elim := elimInv_empty fb
  shape := rfl
  fwd := fun _ _ => ⟨fun _ _ h => by simp at h, fun _ h => by simp [FlatOperation.constraints] at h⟩
  bwd := fun _ _ _ _ h => by simp [FlatOperation.constraints] at h

theorem step_inv_other {fb : ℕ → Bool} {pre : List (FlatOperation F)} {st : State F}
    (hinv : RoundInv fb pre st) (op : FlatOperation F) (h : ∀ e, op ≠ .assert e) :
    RoundInv fb (pre ++ [op]) { st with kept := op :: st.kept } := by
  obtain ⟨helim, hstr, hfwd, hbwd⟩ := hinv
  have hc : FlatOperation.constraints (op :: st.kept) = FlatOperation.constraints st.kept := by
    cases op with
    | assert e => exact absurd rfl (h e)
    | witness _ _ => rfl
    | lookup _ => rfl
    | interact _ => rfl
  refine ⟨helim, ?_, ?_, ?_⟩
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
  simp only [step]
  cases haux : substExprAux (resolveVar st.map resolveFuel) e with
  | inr e' =>
    dsimp only
    have heval : ∀ env : Environment F,
        (∀ x r, (x, r) ∈ st.steps → env.get x = evalAff env.get r) →
        Expression.eval env e' = Expression.eval env e := by
      intro env hsteps
      have h := evalSum_substExprAux (evalAff_resolveVar (hinv.elim.respectsMap hsteps) resolveFuel) e
      rw [haux] at h
      exact h
    refine ⟨hinv.elim, ?_, ?_, ?_⟩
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
    have hlWF : AffWF l := affWF_substExprAux (affWF_resolveVar hinv.elim.mapWF resolveFuel) haux
    have heval : ∀ env : Environment F,
        (∀ x r, (x, r) ∈ st.steps → env.get x = evalAff env.get r) →
        evalAff env.get l = Expression.eval env e := by
      intro env hsteps
      have h := evalSum_substExprAux (evalAff_resolveVar (hinv.elim.respectsMap hsteps) resolveFuel) e
      rw [haux] at h
      exact h
    cases hcl : classify fb st.map.contains m l with
    | drop =>
      dsimp only
      refine ⟨hinv.elim, ?_, ?_, ?_⟩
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
      refine ⟨hinv.elim.insert hfx hinx hxr hr_not_in hrWF, ?_, ?_, ?_⟩
      · show dropAsserts st.kept.reverse = dropAsserts (pre ++ [.assert e])
        rw [dropAsserts_append, hinv.shape]; simp [dropAsserts]
      · intro env henv
        rw [constraints_append_singleton_assert] at henv
        obtain ⟨hsteps, hk⟩ := hinv.fwd env (fun a ha => henv a (List.mem_append_left _ ha))
        have he0 : Expression.eval env e = 0 := henv e (List.mem_append_right _ (List.mem_singleton_self _))
        have hxeq : env.get x = evalAff env.get r := (hcx env).mp (by rw [heval env hsteps]; exact he0)
        refine ⟨fun z rz hz => ?_, hk⟩
        rcases List.mem_cons.mp hz with heq | hmem
        · injection heq with hzx hrz; subst hzx; subst hrz; exact hxeq
        · exact hsteps z rz hmem
      · intro env hsteps hk
        have hsteps' : ∀ z rz, (z, rz) ∈ st.steps → env.get z = evalAff env.get rz :=
          fun z rz hz => hsteps z rz (List.mem_cons_of_mem _ hz)
        have hxeq : env.get x = evalAff env.get r := hsteps x r (List.mem_cons_self ..)
        rw [constraints_append_singleton_assert]
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hinv.bwd env hsteps' hk a ha
        · rw [List.mem_singleton.mp ha, ← heval env hsteps']
          exact (hcx env).mpr hxeq
    | keep =>
      dsimp only
      refine ⟨hinv.elim, ?_, ?_, ?_⟩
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
  dropAsserts_simplifyFlatRounds _ m maxRounds ops

private theorem contains_foldl_insert (xs : List ℕ) :
    ∀ (s : Std.HashSet ℕ) (v : ℕ),
      (s.contains v = true ∨ v ∈ xs) →
      (xs.foldl (fun acc x => acc.insert x) s).contains v = true
  | s, v, h => by
    induction xs generalizing s with
    | nil =>
      rcases h with hs | hmem
      · exact hs
      · cases hmem
    | cons x rest ih =>
      apply ih (s.insert x)
      rcases h with hs | hmem
      · left
        rw [Std.HashSet.contains_insert, hs, Bool.or_true]
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          rw [Std.HashSet.contains_insert, beq_self_eq_true, Bool.true_or]
        · right; exact hrest

omit [FiniteField F] in
private theorem contains_collectLookupVars_aux (ls : List (Lookup F)) :
    ∀ (s : Std.HashSet ℕ) (v : ℕ),
      (s.contains v = true ∨ ∃ l ∈ ls, v ∈ lookupVars l) →
      (ls.foldl (fun acc l => (lookupVars l).foldl (fun s' x => s'.insert x) acc) s).contains v = true
  | s, v, h => by
    induction ls generalizing s with
    | nil =>
      rcases h with hs | ⟨_, hl, _⟩
      · exact hs
      · cases hl
    | cons l rest ih =>
      apply ih ((lookupVars l).foldl (fun s' x => s'.insert x) s)
      rcases h with hs | ⟨l', hl', hv⟩
      · left
        exact contains_foldl_insert (lookupVars l) s v (Or.inl hs)
      · rcases List.mem_cons.mp hl' with rfl | hrest
        · left
          exact contains_foldl_insert (lookupVars l') s v (Or.inr hv)
        · right; exact ⟨l', hrest, hv⟩

omit [FiniteField F] in
theorem contains_collectLookupVars (ops : List (FlatOperation F))
    {l : Lookup F} (hl : l ∈ FlatOperation.lookups ops) {v : ℕ} (hv : v ∈ lookupVars l) :
    (collectLookupVars ops).contains v = true :=
  contains_collectLookupVars_aux (FlatOperation.lookups ops) ∅ v (Or.inr ⟨l, hl, hv⟩)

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
    have hres : RespectsMap env.get (resolveAll (ops.foldl (step fb m) {}).steps) :=
      respects_resolveAll hsteps
    rw [eval_substExpr (evalAff_lookupMap hres)]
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
  · let env' : Environment F := { get := extendAcyclic env.get st.steps, data := env.data }
    have hagree : ∀ v, fb v = true → env'.get v = env.get v :=
      fun _ hv => hinv.elim.extend_agree env.get hv
    refine ⟨env', hagree, rfl, ?_⟩
    rw [FlatOperation.constraintsHoldFlat_iff_forall_mem] at h ⊢
    obtain ⟨hasserts, _⟩ := h
    have hsteps' : ∀ x r, (x, r) ∈ st.steps → env'.get x = evalAff env'.get r :=
      respects_extendAcyclic hinv.elim.acyclic env.get
    have hres' : RespectsMap env'.get (resolveAll st.steps) := respects_resolveAll hsteps'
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
        apply extendAcyclic_of_not_mem
        exact vars_substExpr (fun v u hu => keys_lookupMap_resolveAll_not_mem hinv.elim.acyclic v hu) e hu
      rw [← eval_substExpr (evalAff_lookupMap hres'), h2, h1]
    · intro l hl
      rw [Lookup.contains_congr (env := env') (env' := env) rfl (fun v hv => hagree v (hlv l hl v hv))]
      exact hlook' l hl

/-- Completeness of multi-round simplification: the same environment satisfies the simplified ops. -/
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

/-- Soundness of multi-round simplification: an environment satisfying the simplified operations
extends, agreeing on forbidden variables and `data`, to one satisfying the original. -/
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

/-- Completeness of `simplifyFlat`. -/
theorem simplifyFlat_complete (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (env : Environment F) (h : ConstraintsHoldFlat env ops) (maxRounds : ℕ) :
    ConstraintsHoldFlat env (simplifyFlat fb m ops maxRounds) :=
  simplifyFlatRounds_complete _ m maxRounds ops env h

/-- Soundness of `simplifyFlat`: holds unconditionally for any caller forbidden predicate `fb`
because `simplifyFlat` automatically protects all variables occurring in `.lookup` operations. -/
theorem simplifyFlat_sound (fb : ℕ → Bool) (m : ℕ) (ops : List (FlatOperation F))
    (env : Environment F) (maxRounds : ℕ)
    (h : ConstraintsHoldFlat env (simplifyFlat fb m ops maxRounds)) :
    ∃ env' : Environment F, (∀ v, fb v = true → env'.get v = env.get v) ∧ env'.data = env.data ∧
      ConstraintsHoldFlat env' ops := by
  have hlv : ∀ l ∈ FlatOperation.lookups ops, ∀ v ∈ lookupVars l,
      (fb v || (collectLookupVars ops).contains v) = true := by
    intro l hl v hv
    rw [contains_collectLookupVars ops hl hv, Bool.or_true]
  obtain ⟨env', hagree, hdata, hflat⟩ :=
    simplifyFlatRounds_sound (fun v => fb v || (collectLookupVars ops).contains v) m maxRounds ops hlv env h
  exact ⟨env', fun v hv => hagree v (by rw [hv, Bool.true_or]), hdata, hflat⟩

end Circuit.Simplify

end Clean
