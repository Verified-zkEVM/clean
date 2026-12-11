module

public meta import Lean.Elab.Tactic
public meta import Clean.Halo2.Subcircuit
public meta import Clean.Halo2.Tactics.SubcircuitRw

public meta section

/-!
`abstract_outputs` tactic for Halo2 proofs. Canonicalizes child-call output terms
and abstracts each distinct output (innermost-first) to an opaque local variable
with a `h_gen_out_<i>` equation so `subcircuit_rw` emits child contracts over it.
-/

open Lean Elab Tactic Meta

namespace Halo2

initialize registerTraceClass `Halo2.abstract_outputs

namespace AbstractOutputs

/-! ## Recognizing a child-call output term (guises 1–2) -/

/-- Is `e` a canonical output-form application `FormalRegionCircuit.output …` /
`FormalCircuit.output …`? -/
def isCanonicalOutput (e : Expr) : Bool :=
  e.isAppOf ``FormalRegionCircuit.output || e.isAppOf ``FormalCircuit.output

/-- Is `e` a **raw composed** output — `RegionCircuit.output body self` / `Circuit.output body i₀`
with a `Bind.bind`-headed `body` (an unfolded do-block, e.g. a parent's own composed main region)?

These are abstracted alongside child-bundle outputs: the opacity thesis applies uniformly to ALL
output expressions. A raw region output has no child `Spec`, but that doesn't matter for opacity —
its value facts flow through the parent's own `h_output`/witness/constraint equations, which the
abstraction equation reconnects (`rw [← h_gen_out_i]`) at componentwise sites exactly like a bundle
output.

The `Bind.bind` gate is the design choice (vs abstracting all `.output` applications uniformly): a
FOLDED def application (`(mainRegion cfg inp).output i₀`) is already opaque — the def name *is* the
abstraction, and consumers own `rfl` projection lemmas for it — and single-op primitives
(`(assignAdvice …).output`, cell handles) are the shallow atoms proofs consume via their `output_*`
lemmas. Only the composed bind chain has lost its name and goes deep, so only it is abstracted.
(Call-form child outputs share these heads but are canonicalized to bundle form before collection;
their body is a folded `call`, never a bind.) Consumers whose witness facts still carry the FOLDED
spelling of the same output must unfold it to the goal's bind spelling first (Mul completeness:
`simp only [mainRegion] at hWOv`), so one local serves both sides. -/
def isRawComposedOutput (e : Expr) : Bool :=
  (e.isAppOfArity ``RegionCircuit.output 5 || e.isAppOfArity ``Circuit.output 5)
    && (e.getAppArgs[3]!).isAppOf ``Bind.bind

/-- If `e` is a **call-form** output `RegionCircuit.output (child.call …) self` /
`Circuit.output (child.call …) i₀`, return the equivalent **canonical output-form** term. `none`
otherwise. Reads `child`/`cfg`/`off`/`inp` off the folded `call` boundary (`whnfR` + head-const
check), mirroring `SubcircuitRw.matchChunk?`. The result is `rfl`-equal to `e`. -/
def callFormToCanonical? (e : Expr) : MetaM (Option Expr) := do
  let fn := e.getAppFn
  let .const headName _ := fn | return none
  let args := e.getAppArgs
  let (isRegion, body, regionIdx) ←
    if headName == ``RegionCircuit.output && args.size == 5 then pure (true, args[3]!, args[4]!)
    else if headName == ``Circuit.output && args.size == 5 then pure (false, args[3]!, args[4]!)
    else return none
  let body ← whnfR body
  let bodyFn := body.getAppFn
  let .const callName _ := bodyFn | return none
  let callArgs := body.getAppArgs
  if isRegion && callName == ``FormalRegionCircuit.call && callArgs.size == 12 then
    -- callArgs: [8]child [9]config [10]offset [11]input; `mkAppM` infers the type implicits from
    -- these explicit args, so we don't hand-thread the ConfigInput/Config/Input/Output params.
    return some (← mkAppM ``FormalRegionCircuit.output
      #[callArgs[8]!, callArgs[9]!, callArgs[10]!, callArgs[11]!, regionIdx])
  else if !isRegion && callName == ``FormalCircuit.call && callArgs.size == 11 then
    -- callArgs: [8]child [9]config [10]input
    return some (← mkAppM ``FormalCircuit.output
      #[callArgs[8]!, callArgs[9]!, callArgs[10]!, regionIdx])
  else
    return none

/-! ## Canonicalization: call form → output form, as a pure syntactic substitution

We turn every call-form output occurrence (guise 1) into canonical output form (guise 2) by a
single `Expr.replace` over each target (goal + hyps), justified by a `rfl` proof of `old = new`
(they are definitionally equal). Pure syntactic replacement avoids simp's discrimination-tree
spelling fragility and never reduces the deep composed input. Innermost-first so nested call forms
(guise 4) canonicalize bottom-up. -/

/-- Build the call-form → canonical-form replacement as a function usable by `Expr.replace`.
Returns `some new` when `e` is a call-form output, else `none` (so `replace` recurses). -/
partial def canonicalizeExpr (e : Expr) : MetaM Expr := do
  -- `Expr.replaceM`-style: try the whole node; if it's a call form, replace and recurse into the
  -- (already-canonical) result's arguments to catch nested outputs inside the input record.
  match ← callFormToCanonical? e with
  | some canon =>
    -- recurse into the canonical form's arguments (the input record may embed further outputs)
    canonicalizeChildren canon
  | none => canonicalizeChildren e
where
  canonicalizeChildren (e : Expr) : MetaM Expr := do
    match e with
    | .app f a => return .app (← canonicalizeExpr f) (← canonicalizeExpr a)
    | .lam n t b bi => return .lam n (← canonicalizeExpr t) (← canonicalizeExpr b) bi
    | .forallE n t b bi => return .forallE n (← canonicalizeExpr t) (← canonicalizeExpr b) bi
    | .letE n t v b nd => return .letE n (← canonicalizeExpr t) (← canonicalizeExpr v) (← canonicalizeExpr b) nd
    | .mdata m b => return .mdata m (← canonicalizeExpr b)
    | .proj s i b => return .proj s i (← canonicalizeExpr b)
    | _ => return e

/-- The simp context that canonicalizes call-form outputs to output form: the four `output_call`
lemmas (generic + concrete-`α`, both levels). Under full-`call` opacity `(child.call …).output`
is no longer *definitionally* equal to `child.output …`, so canonicalization must carry a genuine
`output_call` congruence proof — the syntactic-replace-plus-`rfl` route the custom
`canonicalizeExpr` used is a kernel-invalid `rfl` now. simp with these lemmas produces both the
canonicalized type and its proof. -/
def outputCallSimpContext : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  thms ← thms.addConst ``FormalRegionCircuit.output_call
  thms ← thms.addConst ``FormalRegionCircuit.output_call'
  thms ← thms.addConst ``FormalCircuit.output_call
  thms ← thms.addConst ``FormalCircuit.output_call'
  -- rewrites ONLY: no beta/eta/iota/zeta/proj/etc. so the *only* change to a target is the
  -- `output_call` canonicalization — other subterms keep their exact spelling, matching what
  -- the custom syntactic pass produced (downstream tactics `generalize`/`subcircuit_rw` are
  -- shape-sensitive).
  Simp.mkContext
    { beta := false, eta := false, etaStruct := .none, iota := false, zeta := false,
      zetaDelta := false, proj := false, decide := false, arith := false, ground := false,
      dsimp := false, failIfUnchanged := false }
    (simpTheorems := #[thms])

/-- Prove `ty = ty'`, where `ty'` is the custom-syntactic canonicalization of `ty` (call-form
outputs rewritten to output form via `mkAppM`). Under full-`call` opacity the two are no longer
`rfl`-equal, so we discharge the equation with the `output_call` lemmas (simp), falling back to a
definitional `rfl` on any residual (the custom `mkAppM` output spelling and simp's lemma-guided
spelling are defeq). Keeping `ty'` = the *custom* form (not simp's) is what preserves the exact
output-local spelling downstream tactics (`cases`/`generalize` over `Vector`/`Fin` goals) depend on. -/
def proveCanonEq (ty ty' : Expr) : MetaM Expr := do
  let eqTy ← mkEq ty ty'
  let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
  let ctx ← outputCallSimpContext
  let (res?, _) ← simpGoal mv.mvarId! ctx
  match res? with
  | none => pure ()
  | some (_, mv') => mv'.refl
  instantiateMVars mv

/-- Canonicalize call-form outputs to output form in the goal + every non-implementation
hypothesis, via `replaceTargetEq`/`replaceLocalDecl`. The canonical form is computed by the custom
syntactic pass (`canonicalizeExpr`, exact `mkAppM` spelling), and the justifying equation by
`proveCanonEq` (valid `output_call` congruence proof — the syntactic-replace-plus-bare-`rfl` route
was the kernel-invalid defeq dependency under full opacity). No-op when everything is already
canonical. Returns the number of targets changed. -/
def canonicalizePass : TacticM Nat := withMainContext do
  let mut changed := 0
  -- goal
  let goalTy ← instantiateMVars (← getMainTarget)
  let goalTy' ← canonicalizeExpr goalTy
  unless goalTy' == goalTy do
    let g ← getMainGoal
    let eqPf ← proveCanonEq goalTy goalTy'
    let g' ← g.replaceTargetEq goalTy' eqPf
    replaceMainGoal [g']
    changed := changed + 1
  -- hypotheses (snapshot fvarIds; re-fetch each decl fresh since replaceLocalDecl remaps the goal)
  let fvarIds := (← getLCtx).foldl (init := #[]) fun acc decl =>
    if decl.isImplementationDetail then acc else acc.push decl.fvarId
  for fvarId in fvarIds do
    let didChange ← withMainContext do
      let some decl := (← getLCtx).find? fvarId | return false
      let ty ← instantiateMVars decl.type
      let ty' ← canonicalizeExpr ty
      if ty' == ty then return false
      let g ← getMainGoal
      let eqPf ← proveCanonEq ty ty'
      let r ← g.replaceLocalDecl fvarId ty' eqPf
      replaceMainGoal [r.mvarId]
      return true
    if didChange then changed := changed + 1
  return changed

/-! ## Collecting the outputs (canonical + raw-composed form, innermost-first) -/

/-- Collect every canonical output-form subterm of `e` (child bundle outputs) AND every
raw-composed output (`Bind.bind`-bodied, guise 8 — a parent's own unfolded composed region),
innermost first, deduped by `Expr` equality. Skips subterms with loose bvars — in particular, the
child calls inside a raw output's bind continuations sit under the continuation lambdas, so a raw
output abstracts as ONE whole opaque local; the child outputs proofs consume appear as separate
closed occurrences in chunk inputs and get their own locals first (innermost-first). -/
partial def collectOutputs (e : Expr) : StateRefT (Array Expr) MetaM Unit := do
  let e := e.consumeMData
  match e with
  | .app .. =>
    for a in e.getAppArgs do collectOutputs a
    collectOutputs e.getAppFn
    if (isCanonicalOutput e || isRawComposedOutput e) && !e.hasLooseBVars then
      modify fun acc => if acc.any (· == e) then acc else acc.push e
  | .lam _ t b _ | .forallE _ t b _ => collectOutputs t; collectOutputs b
  | .letE _ t v b _ => collectOutputs t; collectOutputs v; collectOutputs b
  | .proj _ _ b => collectOutputs b
  | .mdata _ b => collectOutputs b
  | _ => pure ()

/-- All canonical outputs across goal + non-implementation hyps, innermost-first, deduped. Two
occurrences of the SAME child output can be collected in different implicit-instance spellings (the
goal's vs a hypothesis's), which are `==`-distinct but reducibly defeq; a second `reducible`-defeq
dedup pass merges them (keeping the first, innermost-first spelling) so we mint ONE local per output
rather than an aliased chain `x_gen_out_i = x_gen_out_j`. `.reducible` never unfolds a composed
`.output`, and distinct children (different child/offset) are not defeq, so genuinely distinct
outputs stay separate. -/
def collectAllOutputs : TacticM (Array Expr) := withMainContext do
  let mut acc : Array Expr := #[]
  let (_, acc1) ← (collectOutputs (← instantiateMVars (← getMainTarget))).run acc
  acc := acc1
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let (_, acc2) ← (collectOutputs (← instantiateMVars decl.type)).run acc
    acc := acc2
  -- reducible-defeq dedup (preserves innermost-first order)
  let mut deduped : Array Expr := #[]
  for e in acc do
    let mut dup := false
    for k in deduped do
      if ← withTransparency .reducible <| isDefEq k e then dup := true; break
    unless dup do deduped := deduped.push e
  return deduped

/-! ## Abstraction via reducible `kabstract` -/

/-- Abstract the outputs `es` (innermost-first) in `target`, threading the substitution so nested
outputs (guise 4) still match after their inner output has been abstracted. Returns
`(target', wrap)` where `target' = ∀ x₀ (h₀ : e₀ = x₀) x₁ (h₁ : e₁' = x₁) …, target[eᵢ := xᵢ]` (with
`eᵢ'` = `eᵢ` with each earlier `eⱼ` replaced by `xⱼ`), and `wrap : target' → target` supplies each
`xᵢ := eᵢ`, `hᵢ := rfl`.

Unlike a plain single-target `kabstract`, after abstracting `eᵢ ↦ xᵢ` in the body we ALSO rewrite
the remaining targets `eⱼ` (j>i) by `eᵢ ↦ xᵢ`, so an outer output whose input embedded the inner output
matches the (now inner-abstracted) occurrence in the body. Non-forcing `kabstract` at `.reducible`;
no `isTypeCorrect` re-check (a deep composed `.output` never unfolds). `wrap`'s `rfl` proofs
typecheck because each `xᵢ := eᵢ` and, by the `eⱼ' = eⱼ[eⱼ's earlier ⱼ := xⱼ]` construction with
`xⱼ := eⱼ`, `eⱼ'[x := e]` is defeq to `eⱼ`. -/
def abstractOutputsInExpr (target : Expr) (es : Array Expr) :
    MetaM (Expr × (Expr → Expr)) := do
  let n := es.size
  let body ← instantiateMVars target
  let mut tys : Array Expr := #[]
  let mut lvls : Array Level := #[]
  for e in es do
    let ty ← inferType e
    tys := tys.push ty
    lvls := lvls.push (← getLevel ty)
  let xNames := (Array.range n).map fun i => Name.mkSimple s!"x_gen_out_{i}"
  let hNames := (Array.range n).map fun i => Name.mkSimple s!"h_gen_out_{i}"
  withLocalDeclsD (xNames.mapIdx fun i nm => (nm, fun _ => pure tys[i]!)) fun xs => do
    let mut b := body
    -- the running substitution image of each target (updated as earlier ones are abstracted)
    let mut cur := es
    let mut eqLHS : Array Expr := #[]   -- the LHS spelled in each hᵢ (after earlier substitutions)
    for i in [0:n] do
      let ei := cur[i]!
      eqLHS := eqLHS.push ei
      -- abstract `ei` in the body
      let abs ← withTransparency .reducible <| kabstract b ei
      trace[Halo2.abstract_outputs] "kabstract target {i}: matched={abs.hasLooseBVars}"
      b := abs.instantiate1 xs[i]!
      -- thread the substitution into the remaining targets so nested outputs still match
      for j in [i+1:n] do
        let absj ← withTransparency .reducible <| kabstract cur[j]! ei
        cur := cur.set! j (absj.instantiate1 xs[i]!)
    -- build `∀ x₀ h₀ x₁ h₁ …, b` with hᵢ : eqLHS[i] = xᵢ
    let mut result := b
    for i in (List.range n).reverse do
      let eqTy ← mkEq eqLHS[i]! xs[i]!
      result ← mkForallFVars #[xs[i]!] (Expr.forallE hNames[i]! eqTy result .default)
    let esC := es; let tysC := tys; let lvlsC := lvls
    let wrap := fun (f : Expr) =>
      Id.run do
        let mut acc := f
        for i in [0:n] do
          acc := mkApp acc esC[i]!
          acc := mkApp acc (mkApp2 (.const ``Eq.refl [lvlsC[i]!]) tysC[i]! esC[i]!)
        pure acc
    return (result, wrap)

/-- The set of fvars an output term (transitively) depends on — the circuit parameters (`cfg`,
`offset`, `acc`, `self`, …). These MUST stay in the local context during the revert-and-abstract,
so the output terms remain closed and `kabstract` (over closed terms) matches occurrences inside
the reverted hypotheses. -/
def outputDeps (outs : Array Expr) : MetaM (Std.HashSet FVarId) := do
  let mut deps : Std.HashSet FVarId := {}
  for e in outs do
    for fv in (← getFVarsInExpr e) do
      deps := deps.insert fv
  return deps
where
  getFVarsInExpr (e : Expr) : MetaM (Array FVarId) := do
    let fvs := (Lean.collectFVars {} e).fvarIds
    return fvs

/-! ## The runner -/

/-- Abstract each collected output to a fresh `x_gen_out_<i>` local with an equation
`h_gen_out_<i> : eᵢ = x_gen_out_<i>` in context, replacing every occurrence in the goal AND every
non-implementation hypothesis by the local.

Whole-goal design: revert every non-implementation hypothesis EXCEPT those the outputs depend on
(the circuit parameters — reverting them would turn the outputs' atoms into bvars and defeat
`kabstract`), abstract all outputs in the combined goal (via `abstractOutputsInExpr`, non-forcing
kabstract at `.reducible`, no `isTypeCorrect` re-check ⇒ a deep composed `.output` never unfolds),
then re-intro the abstraction binders + equations + the reverted hyps. Outputs are innermost-first,
so a nested output is abstracted before the enclosing one (whose input is then already the opaque
local).

Engine cooperation is now one-directional: `abstract_outputs` runs FIRST, leaving the `h_gen_out_i`
equations, and `subcircuit_rw` emits its `h_spec_i`/soundness consequences OVER those locals (via
`SubcircuitRw.abstractOutputsIn`, keyed on the same equations). So the engine never re-materializes
a concrete output, and no post-hoc reuse/re-substitution pass is needed here — a single fresh-mint
pass suffices. -/
def runAbstractOutputs : TacticM Unit := withMainContext do
  -- 0. canonicalize call forms to output form (to a fixpoint — nested forms need repeats)
  let mut guard := 0
  while (← canonicalizePass) > 0 && guard < 8 do
    guard := guard + 1
  withMainContext do
  -- 1. collect the outputs to abstract (innermost-first, canonical form)
  let outs ← collectAllOutputs
  trace[Halo2.abstract_outputs] "collected {outs.size} output(s) to abstract"
  if outs.isEmpty then
    trace[Halo2.abstract_outputs] "no subcircuit-call outputs found — no-op"
    return
  -- 2. revert every non-implementation hyp EXCEPT the outputs' dependencies (circuit params).
  let deps ← outputDeps outs
  let hyps := (← getLCtx).foldl (init := #[]) fun acc decl =>
    if decl.isImplementationDetail || deps.contains decl.fvarId then acc else acc.push decl.fvarId
  -- `revert` also pulls in any hyp that depends on a reverted one; `deps` stay put because the
  -- reverted set excludes them and Lean keeps a hyp iff nothing reverted mentions it — but a
  -- reverted Spec hyp does not appear in the type of a `deps` param, so the split is clean.
  let (reverted, g) ← (← getMainGoal).revert hyps true
  -- 3. abstract the outputs in the combined goal (non-forcing kabstract at reducible), threading
  --    the substitution: after abstracting `eᵢ ↦ xᵢ`, later targets `eⱼ` (j>i) that embed `eᵢ`
  --    (guise 4, nested output-in-output) are updated to reference `xᵢ`, so they still match the
  --    now-rewritten occurrences. Innermost-first collection guarantees `eᵢ ⊑ eⱼ` for `i<j`.
  let gTy ← instantiateMVars (← g.getType)
  let (gTy', wrap) ← abstractOutputsInExpr gTy outs
  let m ← mkFreshExprSyntheticOpaqueMVar gTy' (tag := ← g.getTag)
  g.assign (wrap m)
  -- 4. re-intro: the `2 * outs.size` abstraction binders (x_gen_out_i, h_gen_out_i), then the hyps.
  let (_absVars, g2) ← m.mvarId!.introNP (2 * outs.size)
  let (_reIntros, g3) ← g2.introNP reverted.size
  replaceMainGoal [g3]

end AbstractOutputs

/-- `abstract_outputs` — replace every subcircuit-call output in the proof state by an opaque local.

Canonicalizes call-form outputs (`(child.call …).output self`) to output form
(`child.output … self`), then abstracts every distinct child output to a fresh `x_gen_out_<i>`
local, leaving `h_gen_out_<i> : <output> = x_gen_out_<i>` in context. Every occurrence — inside later inputs, under
`eval`, under projections, in hypotheses and the goal — is replaced by the local. Innermost-first,
so nested composed outputs abstract bottom-up. Silent no-op when no child output is present (leaf
gadgets). `set_option trace.Halo2.abstract_outputs true` to debug. -/
syntax (name := abstractOutputs) "abstract_outputs" : tactic

@[tactic abstractOutputs]
def evalAbstractOutputs : Tactic := fun _ => AbstractOutputs.runAbstractOutputs

end Halo2
