module

public meta import Lean.Elab.Command
public meta import Clean.Halo2.Formal.Tactics
public meta import Clean.Halo2.Subcircuit

public meta section

/-!
`derive_contract_bridges` command for Halo2 `FormalRegionCircuit` and `FormalCircuit`
bundles. Emits per-field `rfl` projection equalities (and region-count/output bridges
for `FormalCircuit`) so parent proofs can open child contracts without unfolding bundle
literals.
-/

open Lean Elab Command Meta Term

namespace Halo2.ContractBridges

/-- The contract fields to bridge, with the theorem-name suffix used for each. -/
def contractFields : Array (Name × String) := #[
  (`Spec, "spec"), (`Assumptions, "assumptions"), (`EnvAssumptions, "envAssumptions"),
  (`ProverAssumptions, "proverAssumptions"), (`ProverSpec, "proverSpec"),
  (`extract, "extract"), (`synthesize, "synthesize")]

/-- Elaborate `bundle`, and for each contract field build the `rfl`-bridge
`<projection> = <whnf projection>`, generalized over the term's free variables. Returns the
theorem name + type + proof for the ones that hold by `rfl`. -/
def buildBridges (baseName : Name) (bundle : Expr) :
    MetaM (Array (Name × Expr × Expr)) := do
  let mut out := #[]
  let bundleTy ← inferType bundle
  -- the structure the bundle inhabits (FormalRegionCircuit / FormalCircuit), to resolve the
  -- projection function names
  let .const structName _ := bundleTy.getAppFn |
    throwError "derive_contract_bridges: bundle type is not a structure application: {bundleTy}"
  for (fieldName, suffix) in contractFields do
    let projName := structName ++ fieldName
    unless (← getEnv).contains projName do continue
    let lhs ← try mkProjection bundle fieldName catch _ => continue
    -- `extract` is read off VERBATIM (the author's written spelling — a full whnf keeps
    -- unfolding the field value's own head, so an eta-reduced `extract := fwExtract`
    -- would dissolve). The other contract fields reduce at `.default` transparency as
    -- before: for a parameter-applied bundle the structure literal is behind the bundle
    -- def, so a single WHNF leaves the projection stuck (finding #4), and for `toFormal`
    -- lifts the deep reduction lands on the child's contract, which is the spelling
    -- consumers use.
    let rhs ← if fieldName == `extract then
        match ← readField? bundle fieldName with
        | some r => pure r
        | none => continue
      else
        withTransparency .default (whnf lhs)
    let eqTy ← mkEq lhs rhs
    -- generalize over the free variables the equation mentions (section vars + explicit args)
    let fvars ← getFVars eqTy
    let genTy ← mkForallFVars fvars eqTy
    -- prove by rfl (validating the projection reduces to `rhs` definitionally). The proof is a
    -- TERM, so abstract the binders with `mkLambdaFVars` (not `mkForallFVars`, which would try to
    -- form a Π type over a proof — the latent bug that surfaced once binders were allowed).
    let proof? ← try
      let pf ← mkLambdaFVars fvars (← mkEqRefl lhs)
      if ← withTransparency .default (isDefEq (← inferType pf) genTy) then
        -- re-instantiate AFTER the defeq check (it may assign remaining mvars, e.g. from
        -- instance synthesis under Prop-typed binders); a decl with mvars is kernel-rejected
        let genTy ← instantiateMVars genTy
        let pf ← instantiateMVars pf
        if genTy.hasMVar || pf.hasMVar then pure none else pure (some (genTy, pf))
      else pure none
    catch _ => pure none
    match proof? with
    | some (genTy, pf) =>
      -- single-component name `<base>_<suffix>_eq`, in the base's namespace
      let thmName := match baseName with
        | .str p s => p ++ Name.mkSimple (s ++ "_" ++ suffix ++ "_eq")
        | _ => baseName ++ Name.mkSimple (suffix ++ "_eq")
      out := out.push (thmName, genTy, pf)
    | none =>
      logWarning m!"derive_contract_bridges: {projName} did not reduce by rfl; skipped"
  return out
where
  /-- Read a structure field's value off a bundle term verbatim: delta the head once, then
  `whnfCore` (beta/iota/proj, no delta) so the projection fires on the exposed literal. -/
  readField? (bundle : Expr) (fieldName : Name) : MetaM (Option Expr) := do
    -- chase the definition chain down to the structure literal (a `toFormal`-lifted
    -- bundle is two hops: the bundle def, then the lift), but never reduce INTO field
    -- values — the whole point is the author's spelling, verbatim
    let mut e := bundle
    for _ in [0:8] do
      if e.getAppFn.isConst && (← isConstructorApp e) then
        break
      let some u ← withTransparency .default (unfoldDefinition? e) | return none
      e := u.headBeta
    unless ← isConstructorApp e do return none
    let proj ← try mkProjection e fieldName catch _ => return none
    -- reducible-transparency whnf: unfolds the projection FUNCTION and fires the
    -- proj-of-mk iota; a lambda/regular-def field value stays untouched
    return some (← withTransparency .reducible (whnf proj))
  /-- The free variables appearing in `e`, in context order. -/
  getFVars (e : Expr) : MetaM (Array Expr) := do
    let fvarIds := (collectFVars {} e).fvarSet
    let mut acc := #[]
    for decl in ← getLCtx do
      if fvarIds.contains decl.fvarId && !decl.isImplementationDetail then
        acc := acc.push (.fvar decl.fvarId)
    return acc

/-- The output bridge, from the author's OPT-IN reduced representation: reads the
`elaborated` field's `output` component verbatim and states

    <base>_output : (bundle).output config (offset) input region = <that representation>

proved by `rfl` (`FormalCircuit.output`/`FormalRegionCircuit.output` project the
elaborated instance, so the equation is a projection chain — the synthesize side is
never reduced). Skipped when the representation is the class default (detected by the
inlined synthesize do-block: the default spells `(main input).output region`, so it
mentions `Bind.bind`; author representations are reduced cell spellings and do not).
NOT tagged `@[circuit_norm]`: outputs stay opaque by default (the atomic-binds
asymmetry) — consumers pass the bridge explicitly where they chain through outputs. -/
def buildOutputBridge (baseName : Name) (bundle : Expr) :
    MetaM (Option (Name × Expr × Expr)) := do
  let bundleTy ← whnf (← inferType bundle)
  let .const structName _ := bundleTy.getAppFn | return none
  let projName := structName ++ `output
  unless (← getEnv).contains projName do return none
  let some elabField ← buildBridges.readField? bundle `elaborated | return none
  let lhs0 ← mkAppM projName #[bundle]
  forallTelescope (← inferType lhs0) fun args _ => do
    unless args.size ≥ 2 do return none
    -- The merged elaboration record covers the whole configure/synthesize family.
    -- Its `output` field itself receives (config, [offset,] input, region).
    let inst ← withTransparency .reducible (whnf elabField)
    let outField ← try mkProjection inst `output catch _ => return none
    -- the class-method projection only unfolds at default transparency; the field value
    -- itself is a lambda (the `output := fun input self => …` shape), so the whnf stops
    -- there and the author's body is not reduced further
    let rhs := (mkAppN (← withTransparency .default (whnf outField)) args).headBeta
    if (rhs.find? (·.isConstOf ``Bind.bind)).isSome then return none
    let lhs := mkAppN lhs0 args
    let eqTy ← mkEq lhs rhs
    let fvars ← buildBridges.getFVars eqTy
    let genTy ← mkForallFVars fvars eqTy
    let proof? ← try
      let pf ← mkLambdaFVars fvars (← mkEqRefl lhs)
      if ← withTransparency .default (isDefEq (← inferType pf) genTy) then
        let genTy ← instantiateMVars genTy
        let pf ← instantiateMVars pf
        if genTy.hasMVar || pf.hasMVar then pure none else pure (some (genTy, pf))
      else pure none
    catch _ => pure none
    match proof? with
    | some (genTy, pf) =>
      let thmName := match baseName with
        | .str p s => p ++ Name.mkSimple (s ++ "_output")
        | _ => baseName ++ Name.mkSimple "output"
      return some (thmName, genTy, pf)
    | none =>
      logWarning m!"derive_contract_bridges: output bridge did not validate; skipped"
      return none

/-- The call-chunk region-count bridge for a layouter-level bundle (see the module
docstring): `<base>_call_regionCount : Operations.regionCount ((bundle.call config
input).operations j) = <whnf of bundle.regionCount input>`, proved by the generic
`FormalCircuit.call_regionCount` (the kernel closes the metadata gap definitionally).
For manual `rw`s only — simp-side folding is the `foldCallRegionCount` simproc
(`Clean/Halo2/Subcircuit.lean`), which handles every bundle and α-spelling without
per-bundle simp lemmas. Returns `none` for non-`FormalCircuit` bundles. -/
def buildRegionCountBridge (baseName : Name) (bundle : Expr) :
    MetaM (Option (Name × Expr × Expr)) := do
  let bundleTy ← whnf (← inferType bundle)
  let .const structName _ := bundleTy.getAppFn | return none
  unless structName == ``Halo2.FormalCircuit do return none
  -- FormalCircuit F [FiniteField F] CI Cfg Input Output [CircuitType Input] [CircuitType Output]
  let args := bundleTy.getAppArgs
  let some cfgTy := args[3]? | return none
  let some inputM := args[4]? | return none
  let some instIn := args[6]? | return none
  let F := args[0]!
  let varInputTy := mkApp (← mkAppOptM ``Halo2.Var #[some inputM, some instIn]) F
  withLocalDeclD `config cfgTy fun config =>
  withLocalDeclD `input varInputTy fun input =>
  withLocalDeclD `j (mkConst ``Halo2.RegionIndex) fun j => do
    let call ← mkAppM ``Halo2.FormalCircuit.call #[bundle, config, input]
    let ops ← mkAppM ``Halo2.Circuit.operations #[call, j]
    let lhs ← mkAppM ``Halo2.Operations.regionCount #[ops]
    let rhs ← withTransparency .default
      (whnf (← mkAppM ``Halo2.FormalCircuit.regionCount #[bundle, input]))
    let eqTy ← mkEq lhs rhs
    let fvars ← buildBridges.getFVars eqTy
    let genTy ← mkForallFVars fvars eqTy
    -- the proof's stated RHS is the reduced metadata; `call_regionCount`'s is the
    -- folded projection — defeq, validated here and re-checked by the kernel
    let proof? ← try
      let pf ← mkLambdaFVars fvars
        (← mkAppM ``Halo2.FormalCircuit.call_regionCount #[bundle, config, input, j])
      if ← withTransparency .default (isDefEq (← inferType pf) genTy) then
        let genTy ← instantiateMVars genTy
        let pf ← instantiateMVars pf
        if genTy.hasMVar || pf.hasMVar then pure none else pure (some (genTy, pf))
      else pure none
    catch _ => pure none
    match proof? with
    | some (genTy, pf) =>
      let thmName := match baseName with
        | .str p s => p ++ Name.mkSimple (s ++ "_call_regionCount")
        | _ => baseName ++ Name.mkSimple "call_regionCount"
      return some (thmName, genTy, pf)
    | none =>
      logWarning m!"derive_contract_bridges: call_regionCount bridge did not validate; skipped"
      return none

/-- `derive_contract_bridges name (binder)* := bundle` generates `rfl` projection
bridges (`<name>_spec_eq`, `<name>_assumptions_eq`, etc.) generalized over any
leading parameter binders, plus `<name>_call_regionCount` and `<name>_output_eq` for
layouter-level `FormalCircuit` bundles. -/
syntax (name := deriveContractBridges)
  "derive_contract_bridges" ident (bracketedBinder)* " := " term : command

open Lean.Elab.Term in
@[command_elab deriveContractBridges]
def elabDeriveContractBridges : CommandElab := fun stx => do
  match stx with
  | `(derive_contract_bridges $name:ident $binders* := $t:term) =>
    let baseName := (← getCurrNamespace) ++ name.getId
    liftTermElabM do
      -- Elaborate the bundle under the user-supplied binders (the bundle's parameters), so
      -- `buildBridges` sees them as local fvars and generalizes the emitted equalities over them.
      Term.elabBinders binders fun _ => do
        let bundle ← Term.elabTermAndSynthesize t none
        let mut bridges ← buildBridges baseName bundle
        let rc? ← buildRegionCountBridge baseName bundle
        if let some rc := rc? then
          bridges := bridges.push rc
        if let some ob := ← buildOutputBridge baseName bundle then
          bridges := bridges.push ob
        -- NOTHING is tagged into a simp set: simp-side region-count folding is the
        -- generic `foldCallRegionCount` simproc, and auto-rewriting the CONTRACT
        -- projections would break the folded-child discipline.
        for (thmName, ty, pf) in bridges do
          addDecl (.thmDecl {
            name := thmName, levelParams := [], type := ty, value := pf })
        -- register the region-count bridge so the simproc's fast path instantiates the
        -- once-proven equation instead of re-deriving the fold per use site
        if let some (rcName, _, _) := rc? then
          if let some key := Halo2.bundleRegistryKey bundle then
            modifyEnv fun env => Halo2.regionCountBridges.addEntry env (key, rcName)
  | _ => throwUnsupportedSyntax

end Halo2.ContractBridges
