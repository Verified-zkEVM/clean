module

public meta import Lean.Elab.Tactic
public meta import Clean.Halo2.Formal.Tactics
public meta import Clean.Halo2.Loops
public meta import Clean.Halo2.Tactics.ProvableTypeSimp
public meta import Clean.Halo2.Tactics.AbstractOutputs
public meta import Clean.Halo2.Tactics.SubcircuitRw
public meta import Clean.Halo2.Tactics.ContractBridges
public meta import Clean.Utils.Tactics.CircuitProofStart

public meta section

/-!
`circuit_proof_start` for Halo2 `FormalRegionCircuit` and `FormalCircuit` proofs.
Auto-detects direction (region/layouter × soundness/completeness), introduces the
standard binders, peels constraints with `circuit_norm`, normalizes provable types,
abstracts child outputs, rewrites subcircuit calls, and chains leaf row facts.
-/

open Lean Elab Tactic Meta

namespace Halo2

namespace CircuitProofStart

/-- The four supported bundle-proof head constants, and the axes they fix. -/
inductive Direction where
  | regionSoundness | regionCompleteness | layouterSoundness | layouterCompleteness
deriving Repr, BEq, Inhabited

namespace Direction

/-- `true` for the two soundness directions. -/
def isSoundness : Direction → Bool
  | regionSoundness | layouterSoundness => true
  | _ => false

/-- `true` for the two region-level directions (`self`/`offset`); `false` for layouter (`i₀`). -/
def isRegion : Direction → Bool
  | regionSoundness | regionCompleteness => true
  | _ => false

/-- The head constant this direction corresponds to. -/
def headConst : Direction → Name
  | regionSoundness => ``FormalRegionCircuit.Soundness
  | regionCompleteness => ``FormalRegionCircuit.Completeness
  | layouterSoundness => ``FormalCircuit.Soundness
  | layouterCompleteness => ``FormalCircuit.Completeness

/-- The `_iff` lemma to `rw` for this direction. -/
def iffLemma : Direction → Name
  | regionSoundness => ``FormalRegionCircuit.soundness_iff
  | regionCompleteness => ``FormalRegionCircuit.completeness_iff
  | layouterSoundness => ``FormalCircuit.soundness_iff
  | layouterCompleteness => ``FormalCircuit.completeness_iff

/-- The recognized head constant of `e`, if it is one of the four bundle-proof heads. -/
def ofHead? (e : Expr) : Option Direction :=
  match e.getAppFn.constName? with
  | some n =>
    if n == ``FormalRegionCircuit.Soundness then some regionSoundness
    else if n == ``FormalRegionCircuit.Completeness then some regionCompleteness
    else if n == ``FormalCircuit.Soundness then some layouterSoundness
    else if n == ``FormalCircuit.Completeness then some layouterCompleteness
    else none
  | none => none

/-- The region-index binder name (`self` at region level, `i₀` at layouter level). -/
def regionIdxName (d : Direction) : Name := if d.isRegion then `self else `i₀

/-- The post-`_iff` binder names, in the `_iff` RHS order. Soundness has no `hwit`; completeness
does and ends with `hPA` (its ProverAssumptions) rather than soundness's constraints hyp `hc`. The
`EnvAssumptions` hypothesis is `_hE` (unused by leaf user halves; underscore avoids the linter). -/
def introNames (d : Direction) : List Name :=
  let idx := d.regionIdxName
  if d.isSoundness then
    [idx, `env, `input_var, `input, `output, `h_input, `h_output, `_hE, `hA, `hc]
  else
    [idx, `env, `input_var, `input, `output, `h_input, `h_output, `hwit, `_hE, `hA, `hPA]

end Direction

/-- Whether the goal (or any prefix of its leading `∀` telescope) is a halo2 bundle-proof head.
`forallTelescopeReducing` would peel past the leading bundle binders AND into the `Soundness`
definition's own `∀`s, so we instead peel binders one at a time and stop at the first recognized
head. We weak-head-normalize at **reducible** transparency (`whnfR`): a default `whnf` would
unfold the semireducible `Soundness`/`Completeness` defs and hide their head constant (see the
module docstring — this was the skeleton's detection bug). Non-mutating. -/
def detectDirection? : TacticM (Option Direction) := withMainContext do
  let rec go (ty : Expr) (fuel : Nat) : MetaM (Option Direction) := do
    let ty ← whnfR ty
    if let some d := Direction.ofHead? ty then
      return some d
    match fuel, ty with
    | fuel + 1, .forallE n t b bi =>
      withLocalDecl n bi t fun x => go (b.instantiate1 x) fuel
    | _, _ => return none
  go (← instantiateMVars (← getMainTarget)) 8

/-- Step (a) part 1: intro the leading bundle binders (`config`, and `offset` at region level),
returning the detected `Direction`. Introduces `∀`-binders with generated names until the goal's
head constant is one of the four bundle-proof heads. Fails loudly if no such head is ever reached
(the goal is not a bundle proof). -/
def introBundleBindersAndDetect : TacticM Direction := do
  -- fixed generated names for the leading bundle binders, in order (`cfg` matches the migrated
  -- gadgets' user halves, which refer to the config as `cfg`)
  let bundleNames : Array Name := #[`cfg, `offset]
  let mut i := 0
  -- guard against runaway (bundle prefixes are at most `config offset`)
  for _ in [0:8] do
    let goalTy ← withMainContext do instantiateMVars (← getMainTarget)
    if let some d := Direction.ofHead? goalTy then
      return d
    -- not yet at the head: must be a leading `∀`; intro it
    unless goalTy.isForall do
      throwError "circuit_proof_start: goal is not a bundle Soundness/Completeness proof (head is {goalTy.getAppFn})"
    let nm := if i < bundleNames.size then bundleNames[i]! else Name.mkSimple s!"cfg_binder_{i}"
    evalTactic (← `(tactic| intro $(mkIdent nm):ident))
    i := i + 1
  throwError "circuit_proof_start: could not locate a bundle Soundness/Completeness head after introducing leading binders"

/-- Replace the goal, the left-hand side of the theorem `iffName`, by its right-hand side.
This is the rewrite `rw [iffName]` performs, without abstracting a motive over the goal. -/
def applyIffMpr (iffName : Name) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let iff ← mkConstWithFreshMVarLevels iffName
  let (args, _, statement) ← forallMetaTelescopeReducing (← inferType iff)
  let some (lhs, rhs) := statement.iff?
    | throwError "{iffName} is not an equivalence"
  unless ← isDefEq lhs (← goal.getType) do
    throwError "the goal is not the left-hand side of {iffName}"
  let rhsGoal ← mkFreshExprSyntheticOpaqueMVar (← instantiateMVars rhs) (← goal.getTag)
  goal.assign (← mkAppM ``Iff.mpr #[mkAppN iff args, rhsGoal])
  replaceMainGoal [rhsGoal.mvarId!]

/-- Step (a) part 2: enter the direction's `_iff` form and intro the post-iff binders with the
house names. The goal is the `_iff`'s left-hand side, so it is entered by `Iff.mpr` rather
than by rewriting: the goal mentions the circuit's elaborated record, whose proof fields need
not be type-correct at the implicit transparency a rewrite motive is checked at. Immediately after introducing the placed environment binder `env`
(`env : Placed (Prover)Environment F`), destructure it into its two fields — the placement
`place : RegionIndex → ℕ` and the underlying environment `env : (Prover)Environment F` — so that
every `env.place`/`env.env` projection in the introduced hypotheses and goal reduces to bare
`place`/`env`, and any engine-reconstructed `Placed` literal becomes `⟨place, env⟩` over the two
variables. Both directions, both region and layouter paths (all four go through this loop).

`subcircuit_rw` (step e) needs no special handling: `SubcircuitRw.placedEnv?` reconstructs the
`⟨place, env⟩` literal from the bare pair when the common-`penv` projection shape is absent, so
the engine's `*_placed` leaves instantiate directly against the split context. -/
def rwIffAndIntro (d : Direction) : TacticM Unit := do
  applyIffMpr d.iffLemma
  for nm in d.introNames do
    evalTactic (← `(tactic| intro $(mkIdent nm):ident))
    if nm == `env then
      evalTactic (← `(tactic| obtain ⟨$(mkIdent `place):ident, $(mkIdent `env):ident⟩ := $(mkIdent `env):ident))

/-- Best-effort step: run `tac`, restoring the tactic state on ANY failure — including
runtime exceptions (deep recursion / stack overflow), which the tactic-level `try`
combinator RETHROWS (its `orElse` treats them as non-recoverable, so a plain
`try … catch _ => pure ()` guard is porous exactly for them). A pathological gadget —
e.g. FullWidth's sealed 85-window inner region, whose spelled output blows `maxRecDepth`
when step (f) matches `h_output` against `hc` — must degrade to fewer cps services, not
kill the whole tactic. Interrupts are rethrown (cancellation must propagate), and so is
heartbeat exhaustion: the declaration's budget is global, so continuing would only move
the error somewhere misleading. -/
def bestEffort (tac : TacticM Unit) : TacticM Unit := do
  let s ← saveState
  -- The catch must live at the CoreM layer: the Elab-layer `tryCatch` instances
  -- rethrow runtime exceptions before a TacticM-level handler ever sees them.
  controlAt Lean.CoreM fun runInCore =>
    Lean.Core.tryCatchRuntimeEx (runInCore tac) fun ex =>
      runInCore do
        if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
        s.restore

/-- The set of names that are already `circuit_norm` members — the union of the extension's
simp-theorem origins (tagged theorems) and its `toUnfold` set (tagged `def`s, e.g.
`Gate.withSelector`, `Witgen.evalSteps`). Empty if the extension is somehow absent (never,
in a build that imported `circuit_norm`). Used to lint the unfold list (see `warnRedundantUnfold`). -/
def circuitNormMembers : CoreM NameSet := do
  match ← getSimpExtension? `circuit_norm with
  | none => return {}
  | some ext =>
    let thms ← SimpExtension.getTheorems ext
    let mut s : NameSet := {}
    for o in SimpTheorems.lemmaNames thms |>.toList do
      s := s.insert (Origin.key o)
    for n in SimpTheorems.toUnfold thms |>.toList do
      s := s.insert n
    return s

/-- **Unfold-list lint (the gadget-file-names-only rule).** `circuit_proof_start [<list>]` and the
peel-step `simp only [circuit_norm, …]` calls it feeds already run `circuit_norm`, so the list must
carry ONLY names *not* already in that set — in practice, names defined in the gadget's own file
(its gates, witness programs, `Spec`). A passed name that is already a `circuit_norm` member is pure
noise: it changes nothing and, left unchecked, accretes across the corpus. We emit a **warning** on
each such argument. Under CI's `--wfail` this fails the build, so the class of noise cannot
re-accumulate; interactively it is a loud, precisely-located diagnostic. Non-identifier arguments
(rare — the list is idents in practice) are left alone. -/
def warnRedundantUnfold (t : Term) (members : NameSet) : TacticM Unit := do
  -- resolve the argument to a global constant, if it is a plain (possibly dotted) identifier
  let names ← try
      pure (← resolveGlobalConst t.raw)
    catch _ => pure []
  for n in names do
    if members.contains n then
      logWarningAt t m!"circuit_proof_start: `{n}` is already a `@[circuit_norm]` member, so passing \
it in the unfold list is redundant (it changes nothing). Remove it — the unfold list should carry \
only names defined in this gadget's own file (gates, witness programs, `Spec`)."
      return

/-- Whether the constant is a formal-circuit bundle: its type, behind any parameter binders, is a
`FormalRegionCircuit`/`FormalCircuit` application. -/
def isBundleConst (n : Name) : MetaM Bool := do
  let some info := (← getEnv).find? n | return false
  forallTelescopeReducing info.type fun _ ty =>
    match ty.getAppFn.constName? with
    | some ``FormalRegionCircuit => return true
    | some ``FormalCircuit => return true
    | _ => return false

/-- The loop-combinator registry (see `atomic-binds-design.md`, "Raw binds, loops, and
the mint gate"): heads that elaborate to a SINGLE application node whose body is a bind
chain. They must never unfold before a peel walks the do-spine — the self-recursion
detector below keeps their recursive CORES folded, but these non-recursive WRAPPERS
would pass it, and unfolding one lets a bind peel eat loop iterations as top-level
steps, destroying the folded induction interface. Kept as an explicit name list for
now; graduate to an attribute when combinators start living outside `Clean/Halo2`. -/
def circuitLoopHeads : Array Name :=
  #[``Halo2.RegionCircuit.forRange, ``Halo2.RegionCircuit.forRange',
    ``Halo2.RegionCircuit.forRangeVar', ``Halo2.RegionCircuit.foldRange,
    ``Halo2.RegionCircuit.foldRangeVar, ``Halo2.RegionCircuit.foldRangeVarAux,
    ``Halo2.FormalCircuit.foldCall, ``Halo2.FormalCircuit.foldOps]

/-- Auto-unfold candidates from the goal's `main` argument (main-Clean parity: "any `main`
in scope unfolds automatically"). After the bundle binders are introduced, the goal is one
of the four proof heads applied to `main` (the bundle's `synthesize` body, substituted).
A factored body (`synth`, `startCopy`, …) appears there as a plain definition whose result
type is a circuit; collect those, excluding bundles (their contracts stay folded for the
chunk engine), projections, and `circuit_norm` members (already in the peel set). An
inline-do `main` contributes no constants — the structural `circuit_norm` lemmas walk it
without unfolding, as before. -/
def autoUnfoldsOfMain (excludeLoops : Bool := false) : TacticM (Array Name) := withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  -- The synthesis argument is the unique explicit argument whose one- to
  -- three-binder result is `Circuit`/`RegionCircuit`: standalone statements used to
  -- pass the already-applied `main`, while the merged elaboration API passes the full
  -- `Config → ... → Circuit` family.
  let mut mainArg? : Option Expr := none
  for a in goal.getAppArgs do
    let ty ← instantiateMVars (← inferType a)
    let rec hasCircuitResult (ty : Expr) (fuel : Nat) : Bool :=
      if fuel = 0 then false
      else
        match ty with
        | .forallE _ _ body _ =>
          body.getAppFn.constName? == some ``Circuit ||
          body.getAppFn.constName? == some ``RegionCircuit ||
          hasCircuitResult body (fuel - 1)
        | _ => false
    let ok := hasCircuitResult ty 3
    if ok then
      mainArg? := some a
      break
  let some mainArg := mainArg? | return #[]
  let members ← circuitNormMembers
  let env ← getEnv
  let mut out : Array Name := #[]
  for c in mainArg.foldConsts (#[] : Array Name) (fun n acc => acc.push n) do
    if out.contains c || members.contains c then continue
    let some (.defnInfo di) := env.find? c | continue
    if (← getProjectionFnInfo? c).isSome then continue
    if ← isBundleConst c then continue
    -- `seal`ed defs stay folded: irreducibility is the author's "this is a proof
    -- boundary" declaration (e.g. FullWidth's 85-window `innerRegion`), and while the
    -- seal already suppresses whnf, the def's *equation* in a simp set would not be.
    if getReducibilityStatusCore (← getEnv) c matches .irreducible then continue
    -- loop-combinator wrappers stay folded for the v2 SPINE peel (see
    -- `circuitLoopHeads`); v1's peel WANTS them unfolded — its canonical ∀-round
    -- split lemmas fire on the opened spelling
    if excludeLoops && circuitLoopHeads.contains c then continue
    let isCircuitTy ← forallTelescope di.type fun _ body =>
      pure (body.getAppFn.constName? == some ``Circuit ||
            body.getAppFn.constName? == some ``RegionCircuit)
    unless isCircuitTy do continue
    -- LOOPS stay folded (like bundles): a structurally/WF-recursive circuit def has its
    -- own induction lemmas stated over the folded spelling; unfolding it in the peel
    -- would sever that interface. Detect recursion by the compiled value's constants.
    let isRecursive := di.value.foldConsts false fun n acc => acc ||
      n == c ||
      -- c-prefixed internal auxiliaries signal recursion (`X.rec`, `X.brecOn`,
      -- eq-compiler internals) — EXCEPT, for the v2 peel (`excludeLoops`), extracted
      -- proof terms (`X._proof_N`, e.g. a getElem bound in the do-block), which any
      -- def may carry (found on Short/BFE, whose `synthesize` never unfolded). v1
      -- keeps the conservative gate: its corpus landed against the old unfold set,
      -- and v1 files are being retired rather than re-stabilized.
      (n.isInternal && n.getPrefix == c &&
        !(excludeLoops &&
          (match n with | .str _ s => s.startsWith "_proof" | _ => false))) ||
      n == ``WellFounded.fix || (`brecOn).isSuffixOf n || (`rec).isSuffixOf n
    if isRecursive then continue
    out := out.push c
  return out

/-- Contract bridges for a bundle constant, as inline `simpLemma` terms: bind the bundle's
parameters, run `ContractBridges.buildBridges` on the applied bundle (yielding the closed
`∀ params, (bundle params).Spec = <reduced>` equations and their `rfl` proofs), and quote each
proof back to syntax. This is `derive_contract_bridges` on the fly — the caller passes the bundle
itself in the unfold list and never declares or names the bridge lemmas. -/
def mkBundleBridges (n : Name) : TermElabM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  let some info := (← getEnv).find? n | return #[]
  let bridges ← forallTelescopeReducing info.type fun params _ =>
    Halo2.ContractBridges.buildBridges n (mkAppN (mkConst n (info.levelParams.map mkLevelParam)) params)
  bridges.mapM fun (_, ty, pf) => do
    -- ascribe the bridge's `lhs = rhs` statement: the proof is a bare `Eq.refl`, whose inferred
    -- type is the useless `lhs = lhs`
    let stx ← Term.exprToSyntax (← mkExpectedTypeHint pf ty)
    `(Lean.Parser.Tactic.simpLemma| $stx:term)

/-- Build the extra-lemma `simpLemma` syntaxes from the user's `[<unfold list>]`, warning on any
argument that is already a `circuit_norm` member (see `warnRedundantUnfold`). A list entry that
resolves to a **formal-circuit bundle** is NOT unfolded (delta-unfolding a bundle materializes its
proof-carrying structure literal — the whnf/kernel hazard); instead its contract bridges are built
on the fly and returned separately, to be applied by the post-chunk normalize step (e′), where the
child's contract projections first appear. -/
def mkUnfoldLemmas (terms : Option (Array Term)) :
    TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma) ×
             Array (TSyntax `Lean.Parser.Tactic.simpLemma)) := do
  match terms with
  | some ts =>
    let members ← circuitNormMembers
    let mut unfold := #[]
    let mut bridges := #[]
    for t in ts do
      let names ← try pure (← resolveGlobalConst t.raw) catch _ => pure []
      match ← names.findM? (fun n => isBundleConst n) with
      | some n => bridges := bridges ++ (← mkBundleBridges n)
      | none =>
        warnRedundantUnfold t members
        unfold := unfold.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
    return (unfold, bridges)
  | none => pure (#[], #[])

/-- Canonical-instance unfold (main-Clean parity: `Clean/Utils/Tactics/CircuitProofStart.lean`
does exactly this with the same name). A factored bundle names its standalone
`Elaborated(Region)Circuit` instance `elaborated`; dsimp-unfolding that name exposes the
instance literal, so the `Elaborated*.output`/`.regionCount` projections reduce to the
EXPLICIT fields the author established once — `h_output` then arrives in the neat
cell-record form, like `h_input` does. `dsimp` is definitional (no rewrite proof terms),
so this adds zero kernel obligations. Silent no-op when no `elaborated` is in scope.

This replaces the deleted `rescueFoldedOutput` experiment (see the leakage-audit doc):
reduce output representations ONCE at the instance, never per parent proof site. -/
def unfoldCanonicalElaborated : TacticM Unit := do
  -- Resolve the bare name and keep ONLY genuine instance definitions: the unqualified
  -- `elaborated` also resolves to the bundle FIELD projections
  -- (`FormalCircuit.elaborated` / `FormalRegionCircuit.elaborated`), and dsimp-unfolding
  -- those rewrites every bundle-metadata spelling in every proof (53-error corpus
  -- fallout when tried). An instance def's type telescopes to `Elaborated*Circuit …`;
  -- a projection's type telescopes to a function out of the bundle structure.
  let cands ← try resolveGlobalConst (mkIdent `elaborated) catch _ => pure []
  let env ← getEnv
  let mut insts : Array Name := #[]
  for c in cands do
    if (← getProjectionFnInfo? c).isSome then continue
    let some ci := env.find? c | continue
    let isInst ← Meta.forallTelescopeReducing ci.type fun _ body =>
      pure (body.getAppFn.constName? == some ``ElaboratedRegionCircuit ||
            body.getAppFn.constName? == some ``ElaboratedCircuit)
    if isInst then insts := insts.push c
  if insts.isEmpty then return
  let ids := insts.map mkIdent
  -- `at *` was measurably costly on files where the name newly resolves (a full
  -- +instances dsimp traversal of every hypothesis); the projections we exist to
  -- reduce only ever appear in the statement-provided equations and the goal.
  bestEffort <| evalTactic (← `(tactic|
    dsimp +instances only [$[$ids:ident],*] at $(mkIdent `h_output):ident ⊢))
  bestEffort <| evalTactic (← `(tactic|
    dsimp +instances only [$[$ids:ident],*] at $(mkIdent `h_input):ident))

/-- Step (b): `simp only [circuit_norm, <unfold list>]` at the direction's established constraints
target set. Soundness peels `hc`, `h_output` and the goal (the constraints hyp, the output-value
equation, and the goal `Spec`). Completeness peels `hwit`, `hA`, `hPA`, `h_input`, `h_output` and
the goal — the witness hyp, the (prover) assumptions, the input/output equations, and the goal
constraints (matching the reference completeness prefix). Guarded: a multi-target
`simp only … at …` fails only when NO target makes progress, so this is a no-op on a gadget
already in normal form. -/
def peelConstraints (d : Direction) (unfold : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :
    TacticM Unit := do
  -- One bestEffort PER target: a single pathological target (e.g. a region that inlines
  -- gate assertions around a child call, whose unfold deep-recurses) must degrade alone,
  -- not roll back the peel of every other target — the Short/BaseFieldElem bundles lost
  -- the whole peel to exactly that with the earlier single multi-target call.
  if d.isSoundness then
    -- Peel the constraints hyp and the output-value equation, AND the goal (the `Spec`): the
    -- unfold list carries the gadget's `Spec` def (e.g. `RoundInvariant`), which must fire at the
    -- goal too — otherwise a composite gadget's user half has to re-run `simp [circuit_norm, Spec]`
    -- by hand. Guarded, so each stays a no-op on a leaf whose part is already atomic.
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $unfold,*] at $(mkIdent `hc):ident))
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $unfold,*] at $(mkIdent `h_output):ident))
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $unfold,*]))
  else
    for h in [`hwit, `hA, `hPA, `h_input, `h_output] do
      bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $unfold,*] at $(mkIdent h):ident))
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $unfold,*]))

/-- Step (c): `provable_type_simp` (never fails; runs to a fixpoint). -/
def normalizeProvable : TacticM Unit := do
  bestEffort <| evalTactic (← `(tactic| provable_type_simp))

/-- Step (d): `abstract_outputs` (silent no-op on leaf gadgets — no child outputs). -/
def abstractOutputs : TacticM Unit := do
  bestEffort <| evalTactic (← `(tactic| abstract_outputs))

/-- Step (e): consume the child chunks — `subcircuit_rw at hc` (soundness) / `subcircuit_rw`
(completeness). Silent no-op when there are no chunks (leaf gadgets), so this is total.

No env re-bundling is needed on either path: `SubcircuitRw.placedEnv?` reconstructs
`⟨place, env⟩` from the split pair for the completeness `*_placed` leaves (its split-shape
fallback), and soundness's leaves read `place`/`env` positionally. -/
def consumeChunks (d : Direction) : TacticM Unit := do
  if d.isSoundness then
    bestEffort <| evalTactic (← `(tactic| subcircuit_rw at $(mkIdent `hc):ident))
  else
    bestEffort <| evalTactic (← `(tactic| subcircuit_rw))

/-- The engine-emitted `h_spec_*` hypotheses (the completeness-side child contracts). -/
def specHypIdents : TacticM (Array Ident) := withMainContext do
  let mut acc : Array Ident := #[]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && decl.userName.getString!.startsWith "h_spec" then
      acc := acc.push (mkIdent decl.userName)
  return acc

/-- Step (e′): normalize what `subcircuit_rw` created. The child chunks' consumption is the first
time `(child).output`/`.extract`/contract-projection spellings exist, so the `circuit_norm` set —
including the gadget's own tagged output lemmas — plus the unfold list and any on-the-fly contract
bridges (bundle entries of the unfold list) must run again over that material: `hc` for soundness,
the engine-emitted `h_spec_*` hypotheses and the goal for completeness. `try`-guarded no-op on
leaves (nothing new appeared). -/
def normalizeEmitted (d : Direction)
    (unfold bridges : Array (TSyntax `Lean.Parser.Tactic.simpLemma)) : TacticM Unit := do
  if d.isSoundness then
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $(unfold ++ bridges),*] at $(mkIdent `hc):ident))
  else
    let specHyps ← specHypIdents
    for h in specHyps do
      bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $(unfold ++ bridges),*] at $h:ident))
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $(unfold ++ bridges),*]))

/-- Whether an expression still carries **unpeeled circuit structure** — an application of one of
the constraint predicates `RegionOperations.Constraints` / `Constraints` (layouter) /
`RegionOperations.ExtendsWitnesses`. This is the leaf/composite discriminator that survives the
loop case: a **leaf** gadget (Add), once its constraints hyp is fully peeled by step (b), holds
only pure field equations — no constraint-predicate application remains; a **composite** gadget
(MulComplete, Mul) still carries `Constraints … ((loop/…).operations …)` (its child chunks, whether
directly exposed or hidden behind a recursive loop def), which its manual continuation peels and
routes into the child lemmas. Checking for the *predicate* rather than the `.call` marker is what
catches loop-based composites, whose chunks are folded inside the recursion. -/
def exprHasCircuitStructure (e : Expr) : Bool :=
  e.find? (fun sub =>
    match sub.getAppFn.constName? with
    | some ``RegionOperations.Constraints => true
    | some ``Halo2.Constraints => true
    | some ``RegionOperations.ExtendsWitnesses => true
    | _ => false) |>.isSome

/-- `true` when the state is still composite: the soundness constraints hyp `hc` (or, at
completeness, the goal) still carries an unpeeled constraint predicate. The leaf-only finish
(step (f) + cleanup) is skipped when this holds, leaving `hc`/`h_input`/`h_output`/`hwit` intact
for the manual continuation. A missing target hyp counts as leaf (nothing to protect). -/
def stateIsComposite (d : Direction) : TacticM Bool := withMainContext do
  if d.isSoundness then
    match (← getLCtx).findFromUserName? `hc with
    | some decl => return exprHasCircuitStructure (← instantiateMVars decl.type)
    | none => return false
  else
    if exprHasCircuitStructure (← instantiateMVars (← getMainTarget)) then
      return true
    -- a loop gadget's goal can be fully unfolded (bare gate polys under a ∀-round binder)
    -- while `hwit` still carries per-round witness facts (∀-bound over `Fin`) that the
    -- manual chain induction consumes — value replacement cannot instantiate a symbolic
    -- round index, so that state is composite for cleanup purposes: keep `hwit`.
    let hasFinForall (e : Expr) : Bool :=
      e.find? (fun sub => match sub with
        | .forallE _ t _ _ => t.getAppFn.constName? == some ``Fin
        | _ => false) |>.isSome
    match (← getLCtx).findFromUserName? `hwit with
    | some decl =>
      let ty ← instantiateMVars decl.type
      return exprHasCircuitStructure ty || hasFinForall ty
    | none => return false

/-- Whether a hypothesis with the given user name exists (the splitter in
`provable_type_simp` may have consumed `h_output` into per-component facts). -/
def hypExists (n : Name) : TacticM Bool := withMainContext do
  return ((← getLCtx).findFromUserName? n).isSome

/-- Step (f): the row-fact chaining idiom, per the established shapes. Soundness lands the copied
input/output cells on the input coordinates in the constraints hyp and the goal
(`simp only [h_input, h_output] at hc ⊢`). Completeness first lands `hwit` on the input coordinates
(`simp only [circuit_norm, h_input] at hwit`), then propagates it into the goal and `hA`
(`simp only [circuit_norm, h_input, hwit] at ⊢ hA`). Each is `try`-guarded: a leaf/no-copy gadget
whose hyps are already in normal form is a no-op. -/
def rowFactChaining (d : Direction) : TacticM Unit := do
  let hOut ← hypExists `h_output
  if d.isSoundness then
    -- `h_output` plays `hwit`'s role, landing the copied output cells alongside the input cells
    -- in the constraints hyp and the goal. (No `circuit_norm` here: the gate simprocs already
    -- fired in step (b); re-running them is wasted work and risks re-folding the split conjuncts.)
    if hOut then
      bestEffort <| evalTactic (← `(tactic| simp +instances only [$(mkIdent `h_input):ident, $(mkIdent `h_output):ident] at $(mkIdent `hc):ident ⊢))
    else
      bestEffort <| evalTactic (← `(tactic| simp +instances only [$(mkIdent `h_input):ident] at $(mkIdent `hc):ident ⊢))
  else
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $(mkIdent `h_input):ident] at $(mkIdent `hwit):ident))
    bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $(mkIdent `h_input):ident, $(mkIdent `hwit):ident] at ⊢ $(mkIdent `hA):ident $(mkIdent `hPA):ident))
    -- Land `h_output` on the input/witness values. A leaf whose `ProverSpec` is a value equation
    -- (`output = input`, e.g. WitnessPoint) leaves that obligation as a goal conjunct over the free
    -- `output` coords; after this rewrite `h_output` reads as the per-coordinate value equation
    -- (`output_i = input_i`), which its user half supplies directly (kept in scope by the
    -- `try clear` below). No-op / cleared for a gadget whose completeness goal is pure constraints
    -- (e.g. Add).
    if hOut then
      bestEffort <| evalTactic (← `(tactic| simp +instances only [circuit_norm, $(mkIdent `h_input):ident, $(mkIdent `hwit):ident] at $(mkIdent `h_output):ident))

/-- Whether an expression still carries a **folded child contract** — an application of a
bundle's `Spec`/`ProverSpec` projection (the shape `subcircuit_rw` leaves for consumers of
`.call` chunks, including `∀`-bound loop chunks). While such applications remain, the
input/output equations must survive the finish: after the consumer opens the contract
bridges, the child's cell-spelled values need `h_input`/`h_output` to land on the parent's
locals. -/
def exprHasFoldedContract (e : Expr) : Bool :=
  e.find? (fun sub =>
    match sub.getAppFn.constName? with
    | some ``FormalRegionCircuit.Spec => true
    | some ``FormalRegionCircuit.ProverSpec => true
    | some ``FormalCircuit.Spec => true
    | some ``FormalCircuit.ProverSpec => true
    | _ => false) |>.isSome

/-- Whether the goal or any hypothesis — other than the `exclude`d hypotheses and the
vars' own declarations — mentions a var whose name is `name` or starts with `name_`
(the destructure pass renames `input_var` to `input_var_<field>` components, which must
count as references for the cleanup's load-bearing check). `false` when none exists. -/
def stateReferencesFVar (name : Name) (exclude : List Name) : TacticM Bool := withMainContext do
  let prefixStr := name.toString ++ "_"
  let vars := (← getLCtx).foldl (init := (#[] : Array FVarId)) fun acc d =>
    if !d.isImplementationDetail &&
        (d.userName == name || (d.userName.toString.startsWith prefixStr)) then
      acc.push d.fvarId
    else acc
  if vars.isEmpty then return false
  let refs := fun (e : Expr) => vars.any e.containsFVar
  if refs (← instantiateMVars (← getMainTarget)) then
    return true
  for d in ← getLCtx do
    if d.isImplementationDetail || vars.contains d.fvarId || exclude.contains d.userName then
      continue
    if refs (← instantiateMVars d.type) then
      return true
  return false

/-- `true` when any hypothesis or the goal still carries a folded child contract. -/
def stateHasFoldedContract : TacticM Bool := withMainContext do
  if exprHasFoldedContract (← instantiateMVars (← getMainTarget)) then
    return true
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      if exprHasFoldedContract (← instantiateMVars decl.type) then
        return true
  return false

/-- Cleanup: drop the input/output (and, for completeness, witness) equations that steps (b)/(f)
have already fully consumed — matching the reference proofs' `clear` after row-fact chaining. Kept
`try`-guarded and total: if a hypothesis is still referenced (a diverging gadget's manual half may
need it), `clear` fails and is silently skipped, leaving it in scope.

When the state still reads the input var's cells outside the equations themselves, the input
equations are kept even if step (f) fired — a PARTIAL landing (the mixed hint+provable input
record shape: direct fields land, nested/hint components may not) leaves them as the only tie
between the remaining cell reads and the input values, and the user half must consume them
manually. A leaf whose state ended in normal form (no `input_var` reference outside the
equations) still drops them, as before. -/
def clearConsumed (d : Direction) : TacticM Unit := do
  -- a consumer of child contracts — folded, or already opened by (e′)'s bridges but with the
  -- engine-emitted `h_spec_*` hypotheses still to consume — needs the input/output equations
  -- in its manual continuation; keep them (the linter treats them as used via the return)
  if (← stateHasFoldedContract) || !(← specHypIdents).isEmpty then
    return
  if ← stateReferencesFVar `input_var [`h_input, `h_output, `hwit] then
    return
  if d.isSoundness then
    if ← hypExists `h_output then
      bestEffort <| evalTactic (← `(tactic| clear $(mkIdent `h_input):ident $(mkIdent `h_output):ident))
    else
      bestEffort <| evalTactic (← `(tactic| clear $(mkIdent `h_input):ident))
  else
    -- `h_input`/`hwit` are always spent by the finish. `h_output` is deliberately KEPT: after the
    -- value-landing in the finish it reads as the per-coordinate value equation
    -- (`output_i = input_i`), which a leaf whose `ProverSpec` is a value equation (WitnessPoint)
    -- needs in its user half. A pure-constraint gadget (Add) does not reference it — but the finish
    -- leaves it in its original `eval … = output` form, which the linter treats as used by the
    -- gadget's return, so this does not introduce an unused-hyp lint.
    bestEffort <| evalTactic (← `(tactic| clear $(mkIdent `h_input):ident $(mkIdent `hwit):ident))

/-- The composite runner: steps (a)–(f) plus the consumed-equation cleanup, each no-op-tolerant.

Steps (a)–(e) are universal (intro / peel / `provable_type_simp` / `abstract_outputs` /
`subcircuit_rw`); they are idempotent or no-op-tolerant and never mangle a composite gadget's
constraints. The row-fact chaining (f) — the VALUE-REPLACEMENT half — also runs universally:
it rewrites the constraint/witness hypotheses and the goal with the `h_input`/`h_output`/`hwit`
equations, so every hint-program eval and copied-cell read lands on its prover-value variable.
On a composite this is safe (folded child chunks are operations-data, not eval atoms) and is
what lets the manual continuation live at VALUES instead of hand-bridging framework spellings.
Only the destructive cleanup — clearing the spent equations — stays leaf-gated: on a **leaf**
(Add) it drops them, closing the prefix; on a **composite** (MulComplete, Mul) they survive for
the manual continuation (and `clearConsumed`'s own folded-contract/`h_spec_*`/reference guards
protect them besides). -/
def run (terms : Option (Array Term)) : TacticM Unit := do
  let d ← introBundleBindersAndDetect
  -- main-Clean parity: the bundle's factored `synthesize` body (and its circuit-shaped
  -- helpers) unfold automatically; capture them while the goal still shows `main`.
  let autos ← autoUnfoldsOfMain
  rwIffAndIntro d
  unfoldCanonicalElaborated
  let (unfold, bridges) ← mkUnfoldLemmas terms
  let unfold := unfold ++ (← autos.filterMapM fun n => do
    if unfold.any (fun t => t.raw.isIdent && t.raw.getId == n) then return none
    return some (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):ident)))
  peelConstraints d unfold
  normalizeProvable
  abstractOutputs
  consumeChunks d
  normalizeEmitted d unfold bridges
  rowFactChaining d
  unless (← stateIsComposite d) do
    clearConsumed d

end CircuitProofStart

/-- `circuit_proof_start [<unfold list>]` — Halo2 bundle-proof prefix. Auto-detects the
direction (`FormalRegionCircuit`/`FormalCircuit` × `Soundness`/`Completeness` via `whnfR`),
intros house-named binders (`self`/`i₀`, `env`, `input_var`, `input`, `output`, `h_input`,
`h_output`, `[hwit]`, `_hE`, `hA`, `hc`/`hPA`), peels constraints with `circuit_norm` plus the
given non-`circuit_norm` unfold list (bundle entries derive contract bridges instead of
unfolding), runs `provable_type_simp`, `abstract_outputs`, and `subcircuit_rw`, and chains
leaf row facts. Shares the `circuit_proof_start` token with main Clean, falling back via
`throwUnsupportedSyntax` on non-Halo2 goals. -/
elab_rules : tactic
  | `(tactic| circuit_proof_start $[[$terms:term,*]]?) => do
    -- defer to main Clean's identically-named tactic unless this is a halo2 bundle goal
    let some _ ← CircuitProofStart.detectDirection? | throwUnsupportedSyntax
    let terms := terms.map (·.getElems)
    CircuitProofStart.run terms

end Halo2
