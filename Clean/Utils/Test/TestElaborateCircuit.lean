module

public import Clean.Circuit
public import Clean.Circuit.StructuralLemmas
public import Clean.Gadgets.Equality
public import Clean.Utils.Primes

open Clean

/-!
# Regression tests for `elaborate_circuit`'s output quality

`elaborate_circuit` must produce **fully reduced** `localLength` and `output` data:
subcircuit metadata (`ElaboratedCircuit.localLength <sub>.main`,
`FormalCircuitBase.elaborated`, ...) has to be computed away at instance-creation
time, so that parent circuits and proofs never see stuck projections.

This property is invisible to `rfl`/`simp`-style tests (everything is defeq);
these tests inspect the *syntactic* result of elaboration instead:

* `assert_reduced t` normalizes `t` (applied to fresh variables) and fails if any
  circuit-metadata projection still occurs in the result.
* `assert_nat_literal t n` additionally checks a closed `localLength` is the
  expected `Nat` literal.

Regression context (Lean 4.30 bump): simp no longer rewrites inside
instance-implicit arguments, so the meta-level normalization inside
`elaborate_circuit` must run with `+instances`; without it, subcircuit data
stays stuck and blows up all downstream elaboration (e.g. the loop body of
Keccak's Permutation).
-/

@[expose] public section

open Lean Meta Elab Command

/-- Fail if any of the `forbidden` constants occurs in the normalized form of `e`. -/
private meta def checkNoConsts (forbidden : List Name) (e : Expr) : MetaM Unit := do
  let e ← instantiateMVars e
  let e ← withTransparency .instances <| whnf e
  let bad := forbidden.filter fun n => (e.find? fun sub => sub.isConstOf n).isSome
  unless bad.isEmpty do
    throwError "elaborated data is not reduced: found {bad} in{indentExpr e}"

/-- The circuit-metadata projections that must never survive elaboration. -/
private meta def forbiddenMeta : List Name :=
  [``ElaboratedCircuit.localLength, ``ElaboratedCircuit.output,
   ``FormalCircuitBase.elaborated, ``FormalCircuit.base,
   ``Circuit.localLength, ``Circuit.output]

/-- Assert that `t`, fully applied to fresh variables, normalizes without any
circuit-metadata projections left. -/
elab "assert_reduced " t:term : command => runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  forallTelescopeReducing (← inferType e) fun args _ => do
    checkNoConsts forbiddenMeta (mkAppN e args)

/-- Assert that `t` (of type `ℕ`, possibly under binders) reduces to the literal `n`. -/
elab "assert_nat_literal " t:term:max ppSpace n:num : command => runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  forallTelescopeReducing (← inferType e) fun args _ => do
    let v ← withTransparency .instances <| whnf (mkAppN e args)
    let some lit := v.rawNatLit? <|> v.nat?
      | throwError "localLength is not a literal:{indentExpr v}"
    unless lit == n.getNat do
      throwError "localLength is {lit}, expected {n.getNat}"

/-- Unfold only the outer `ElaboratedCircuit` field projection and beta-reduce its arguments,
without `whnf`-reducing the stored field body (so `@[reducible]` markers like `Circuit.output`
remain directly observable). Fails rather than falling back silently if the outer projection
does not reduce (preventing false positives on non-instance definitions). -/
private meta def storedFieldBody (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  withTransparency .instances do
    let some e' ← unfoldDefinition? e
      | throwError "storedFieldBody: could not unfold outer projection in{indentExpr e}"
    let fn := e'.getAppFn
    let args := e'.getAppArgs
    match fn with
    | .proj .. =>
      let some body ← reduceProj? fn
        | throwError "storedFieldBody: could not reduce outer projection in{indentExpr e'}"
      return (mkAppN body args).headBeta
    | _ => return e'.headBeta

/-- Assert that `c` occurs in the stored field body of `t` applied to fresh variables. -/
elab "assert_has_const " t:term:max ppSpace c:ident : command => runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let constName ← resolveGlobalConstNoOverload c
  forallTelescopeReducing (← inferType e) fun args _ => do
    let v ← storedFieldBody (mkAppN e args)
    unless (v.find? fun sub => sub.isConstOf constName).isSome do
      throwError "expected constant {constName} in{indentExpr v}"

/-- Assert that `c` does not occur in the stored field body of `t` applied to fresh variables. -/
elab "assert_no_const " t:term:max ppSpace c:ident : command => runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let constName ← resolveGlobalConstNoOverload c
  forallTelescopeReducing (← inferType e) fun args _ => do
    let v ← storedFieldBody (mkAppN e args)
    if (v.find? fun sub => sub.isConstOf constName).isSome then
      throwError "unexpected constant {constName} in{indentExpr v}"

/-- Assert that `t` (a `List`) reduces at `.instances` transparency to a literal list of length `n`. -/
elab "assert_list_length " t:term:max ppSpace n:num : command => runTermElabM fun _ => do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let mut cur := e
  let mut len := 0
  for _ in [0:64] do
    cur ← withTransparency .instances <| whnf cur
    if cur.getAppFn.isConstOf ``List.nil then
      break
    else if cur.getAppFn.isConstOf ``List.cons && cur.getAppArgs.size == 3 then
      len := len + 1
      cur := cur.getAppArgs[2]!
    else
      throwError "expected literal list, got{indentExpr cur}"
  unless cur.getAppFn.isConstOf ``List.nil do
    throwError "list exceeded 64 elements or stayed stuck at{indentExpr cur}"
  unless len == n.getNat do
    throwError "list length is {len}, expected {n.getNat}"

namespace TestElaborateCircuit
variable {p : ℕ} [Fact p.Prime]

/-! ### 1. Plain subcircuit composition (the `Equality.circuit` probe) -/

def mainPair (input : Var fieldPair (F p)) : Circuit (F p) (Expression (F p)) := do
  let z ← witnessField (.expr (input.1 + input.2))
  z === input.1
  return z

instance elaboratedPair : ElaboratedCircuit (F p) fieldPair field mainPair := by
  elaborate_circuit

-- one witness; the Equality subcircuit adds no witnesses
assert_nat_literal (elaboratedPair (p := pBabybear)).localLength 1
assert_reduced (elaboratedPair (p := pBabybear)).localLength
assert_reduced (elaboratedPair (p := pBabybear)).output

/-! ### 2. Named circuit wrapper

Lean 4.33 compares metavariable types at implicit transparency by default. The inferred
instance must therefore remain indexed by `namedPair`, rather than by its unfolded body,
after the tactic's scoped compatibility setting ends. -/

def namedPair (input : Var fieldPair (F p)) : Circuit (F p) (Expression (F p)) :=
  mainPair input

instance explicitNamedPair : ExplicitCircuits (namedPair (p := p)) := by
  infer_explicit_circuits

example : ExplicitCircuit.localLength (namedPair (p := pBabybear) default) 0 = 1 := rfl

/-! ### 3. Loop (`Circuit.foldl`) whose body contains a subcircuit -/

def loopBody (acc x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let y ← witnessField (.expr (acc + x))
  y === acc + x
  return y

def mainLoop (input : Var (fields 3) (F p)) : Circuit (F p) (Expression (F p)) :=
  .foldl input 0 loopBody

instance elaboratedLoop : ElaboratedCircuit (F p) (fields 3) field mainLoop := by
  elaborate_circuit

-- 3 iterations × one witness each
assert_nat_literal (elaboratedLoop (p := pBabybear)).localLength 3
assert_reduced (elaboratedLoop (p := pBabybear)).localLength
assert_reduced (elaboratedLoop (p := pBabybear)).output

/-! ### 4. Parametric circuit: a loop over a variable bound with a subcircuit body.
`localLength` cannot be a literal, but must be arithmetic over `n` — free of
metadata projections (regression: the parametric path used to store the raw
`ExplicitCircuits.localLength (main n) ⟨inferred instance⟩` projection, a
~600KB term that blows up all downstream proofs; cf. Orchard `Mul/Incomplete`). -/

def mainParam (n : ℕ) [NeZero n] (input : Var field (F p)) : Circuit (F p) (Expression (F p)) :=
  .foldlRange n input fun acc _ => loopBody acc acc

instance elaboratedParam (n : ℕ) [NeZero n] :
    ElaboratedCircuit (F p) field field (mainParam n) := by
  elaborate_circuit

assert_reduced fun (n : ℕ) [NeZero n] => (elaboratedParam (p := pBabybear) n).localLength
assert_reduced fun (n : ℕ) [NeZero n] => (elaboratedParam (p := pBabybear) n).output

/-! ### 5. Parametric output type: the shape that used to produce an `Eq.mpr`-wrapped
instance from `infer_explicit_circuits`' goal-simp, blocking all projection reduction
(cf. Orchard `Mul/Incomplete.DoubleAndAdd`). -/

def mainParamOut (n : ℕ) (input : Var field (F p)) :
    Circuit (F p) (Var (fields (n + 1)) (F p)) := do
  let v ← witnessVector (n + 1) (.mapRange (n + 1) (.expr input))
  v[0]'(Nat.succ_pos n) === input
  return v

instance elaboratedParamOut (n : ℕ) :
    ElaboratedCircuit (F p) field (fields (n + 1)) (mainParamOut n) := by
  elaborate_circuit

assert_reduced fun (n : ℕ) => (elaboratedParamOut (p := pBabybear) n).localLength
assert_reduced fun (n : ℕ) => (elaboratedParamOut (p := pBabybear) n).output

/-! ### 6. Transitive subcircuit chain (`concat` + `weakenSpec`) with opaque leaf `output`
Regression test for issue #394: `localLength` and `channelsWithGuarantees` must unfold
transitively through chained `FormalCircuit` combinators down to constants, while `output`
keeps its shallow subcircuit boundary and never inlines a leaf `.main` hidden behind
`Circuit.output`. -/

def opaqueLeafMain (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let y ← witnessField (.expr (x + 1))
  let z ← witnessField (.expr (y + 1))
  return z

@[reducible] instance opaqueLeafElaborated :
    ElaboratedCircuit (F p) field field opaqueLeafMain := by
  elaborate_circuit_with {
    output input i0 := opaqueLeafMain input |>.output i0
  }

def opaqueLeaf : FormalCircuit (F p) field field where
  main := opaqueLeafMain
  elaborated := opaqueLeafElaborated
  Assumptions _ := True
  Spec _ _ := True
  soundness := by
    intro _ _ _ _ _ _ _
    exact ⟨trivial, by simp only [opaqueLeafMain, circuit_norm, and_self]⟩
  completeness := by
    intro _ _ _ _ _ _ _
    simp only [opaqueLeafMain, circuit_norm, and_self]

def chainConcat : FormalCircuit (F p) field field :=
  opaqueLeaf.concat opaqueLeaf (fun _ _ _ _ => trivial) (fun _ _ => rfl)

def chainWeakened : FormalCircuit (F p) field field :=
  chainConcat.weakenSpec (fun _ _ => True) (fun _ _ _ _ => trivial)

def mainChain (x : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  chainWeakened x

instance elaboratedChain : ElaboratedCircuit (F p) field field mainChain := by
  elaborate_circuit

-- 2 chained leaves × 2 witnesses each; localLength and channels reduce transitively
assert_nat_literal (elaboratedChain (p := pBabybear)).localLength 4
assert_reduced (elaboratedChain (p := pBabybear)).localLength
assert_list_length (elaboratedChain (p := pBabybear)).channelsWithGuarantees 0
-- output stays shallow at the chain boundary and does not inline opaqueLeafMain
assert_has_const (elaboratedChain (p := pBabybear)).output chainConcat
assert_no_const (elaboratedChain (p := pBabybear)).output opaqueLeafMain
assert_no_const (elaboratedChain (p := pBabybear)).output witnessField

-- Calling a witness after a chained subcircuit must also reduce the chain's `localLength`
-- inside the downstream offset expression of `output` (no stuck metadata in `output`).
def mainChainThenWitness (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← chainWeakened x
  witnessField (.expr x)

instance elaboratedChainThenWitness :
    ElaboratedCircuit (F p) field field mainChainThenWitness := by
  elaborate_circuit

assert_nat_literal (elaboratedChainThenWitness (p := pBabybear)).localLength 5
assert_reduced (elaboratedChainThenWitness (p := pBabybear)).localLength
assert_reduced (elaboratedChainThenWitness (p := pBabybear)).output
assert_list_length (elaboratedChainThenWitness (p := pBabybear)).channelsWithGuarantees 0

/-! ### 7. Direct opaque `Circuit.output` boundary (scalar and projected struct)
Even when `output` unfolds a child directly exposing `Circuit.output (childMain input) offset`,
including under a structure projection, `elaborate_circuit` must keep `childMain` opaque. -/

def mainDirectOpaque (x : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  opaqueLeaf x

instance elaboratedDirectOpaque : ElaboratedCircuit (F p) field field mainDirectOpaque := by
  elaborate_circuit

assert_nat_literal (elaboratedDirectOpaque (p := pBabybear)).localLength 2
assert_reduced (elaboratedDirectOpaque (p := pBabybear)).localLength
assert_has_const (elaboratedDirectOpaque (p := pBabybear)).output Circuit.output
assert_has_const (elaboratedDirectOpaque (p := pBabybear)).output opaqueLeafMain
assert_no_const (elaboratedDirectOpaque (p := pBabybear)).output witnessField

def opaquePairMain (x : Expression (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let y ← witnessField (.expr (x + 1))
  let z ← witnessField (.expr (y + 1))
  return (y, z)

@[reducible] instance opaquePairElaborated :
    ElaboratedCircuit (F p) field fieldPair opaquePairMain := by
  elaborate_circuit_with {
    output input i0 := opaquePairMain input |>.output i0
  }

def opaquePair : FormalCircuit (F p) field fieldPair where
  main := opaquePairMain
  elaborated := opaquePairElaborated
  Assumptions _ := True
  Spec _ _ := True
  soundness := by
    intro _ _ _ _ _ _ _
    exact ⟨trivial, by simp only [opaquePairMain, circuit_norm, and_self]⟩
  completeness := by
    intro _ _ _ _ _ _ _
    simp only [opaquePairMain, circuit_norm, and_self]

def mainOpaqueProj (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let r ← opaquePair x
  return r.1

instance elaboratedOpaqueProj : ElaboratedCircuit (F p) field field mainOpaqueProj := by
  elaborate_circuit

assert_nat_literal (elaboratedOpaqueProj (p := pBabybear)).localLength 2
assert_reduced (elaboratedOpaqueProj (p := pBabybear)).localLength
assert_has_const (elaboratedOpaqueProj (p := pBabybear)).output Circuit.output
assert_has_const (elaboratedOpaqueProj (p := pBabybear)).output opaquePairMain
assert_no_const (elaboratedOpaqueProj (p := pBabybear)).output witnessField

/-! ### 8. Nested chained `localLength` in `output` when `localLength` is already literal
Even if a child circuit overrides `localLength` with a literal (so deep `localLength`
normalization adds no new declarations), a chained `localLength` subterm inside `output`
must still reduce without deep-unfolding `output` itself. -/

def customLenMain (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← chainWeakened x
  witnessField (.expr x)

@[reducible] instance customLenElaborated :
    ElaboratedCircuit (F p) field field customLenMain := by
  elaborate_circuit_with {
    localLength _ := 5
    output input i0 := var { index := i0 + (chainWeakened (p := p)).localLength input }
  } using by
    have h4 : (chainWeakened (p := p)).localLength = fun _ => 4 := by
      funext a
      change (elaboratedChain (p := p)).localLength a = 4
      rfl
    simp only [circuit_norm, h4, and_self, implies_true]

def customLenCircuit : FormalCircuit (F p) field field where
  main := customLenMain
  elaborated := customLenElaborated
  Assumptions _ := True
  Spec _ _ := True
  soundness := by
    intro _ _ _ _ _ _ _
    exact ⟨trivial, by simp only [customLenMain, chainWeakened, chainConcat, opaqueLeaf,
      FormalCircuit.weakenSpec, FormalCircuit.concat, circuit_norm, and_self, or_true]⟩
  completeness := by
    intro _ _ _ _ _ _ _
    simp only [customLenMain, chainWeakened, chainConcat, opaqueLeaf,
      FormalCircuit.weakenSpec, FormalCircuit.concat, circuit_norm, and_self]

def mainCustomLenNested (x : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  customLenCircuit x

instance elaboratedCustomLenNested :
    ElaboratedCircuit (F p) field field mainCustomLenNested := by
  elaborate_circuit

assert_nat_literal (elaboratedCustomLenNested (p := pBabybear)).localLength 5
assert_reduced (elaboratedCustomLenNested (p := pBabybear)).localLength
assert_reduced (elaboratedCustomLenNested (p := pBabybear)).output
assert_no_const (elaboratedCustomLenNested (p := pBabybear)).output chainWeakened
assert_no_const (elaboratedCustomLenNested (p := pBabybear)).output opaqueLeafMain

/-! ### 9. Chained `FormalCircuit` with non-empty `channelsWithGuarantees`
Verify transitive reduction of `channelsWithGuarantees` (and `channelsLawful` transport)
on a `concat` + `weakenSpec` chain emitting real channel guarantees while keeping `output` shallow. -/

def dummyChannel : Channel (F p) field where
  name := "dummy"
  Guarantees _ _ := True

def chanLeafMain (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let y ← witnessField (.expr (x + 1))
  dummyChannel.pull y
  return y

@[reducible] instance chanLeafElaborated :
    ElaboratedCircuit (F p) field field chanLeafMain := by
  elaborate_circuit_with {
    output input i0 := chanLeafMain input |>.output i0
  }

def chanLeaf : FormalCircuit (F p) field field where
  main := chanLeafMain
  elaborated := chanLeafElaborated
  Assumptions _ := True
  Spec _ _ := True
  soundness := by
    intro _ _ _ _ _ _ _
    exact ⟨trivial, by simp only [chanLeafMain, dummyChannel, circuit_norm]⟩
  completeness := by
    intro _ _ _ _ _ _ _
    simp only [chanLeafMain, dummyChannel, circuit_norm]

def chanChain : FormalCircuit (F p) field field :=
  (chanLeaf.concat chanLeaf (fun _ _ _ _ => trivial) (fun _ _ => rfl)).weakenSpec
    (fun _ _ => True) (fun _ _ _ _ => trivial)

def mainChanChain (x : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  chanChain x

instance elaboratedChanChain : ElaboratedCircuit (F p) field field mainChanChain := by
  elaborate_circuit

assert_nat_literal (elaboratedChanChain (p := pBabybear)).localLength 2
assert_reduced (elaboratedChanChain (p := pBabybear)).localLength
assert_list_length (elaboratedChanChain (p := pBabybear)).channelsWithGuarantees 2
assert_has_const (elaboratedChanChain (p := pBabybear)).channelsWithGuarantees dummyChannel
assert_has_const (elaboratedChanChain (p := pBabybear)).output chanLeaf
assert_no_const (elaboratedChanChain (p := pBabybear)).output chanLeafMain
assert_no_const (elaboratedChanChain (p := pBabybear)).output witnessField

/-! ### 10. Conditional, match-selected, and mixed active/conditional `FormalCircuit` bundles
When a circuit bundle appears inside an unreduced conditional (`if b`, `if true`, or `match b`),
`elaborate_circuit` must not descend into the unreduced scrutinee, leak child `.main` bodies, or
cause exponential blowup across chained compositions. Even when the same leaf bundle or `.main`
helper is also unfolded at an active site earlier in the same circuit, site-scoped unfolding must
keep unreduced branches and opaque `Circuit.output` boundaries intact. -/

def chain4 : FormalCircuit (F p) field field :=
  (chainWeakened.concat chainWeakened (fun _ _ _ _ => trivial) (by
    intro _ _; simp only [chainWeakened, chainConcat, opaqueLeaf, circuit_norm])).weakenSpec
    (fun _ _ => True) (fun _ _ _ _ => trivial)

def chain8 : FormalCircuit (F p) field field :=
  (chain4.concat chain4 (fun _ _ _ _ => trivial) (by
    intro _ _; simp only [chain4, chainWeakened, chainConcat, opaqueLeaf, circuit_norm])).weakenSpec
    (fun _ _ => True) (fun _ _ _ _ => trivial)

def mainChooseOpaque (b : Bool) (x : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  (if b then opaqueLeaf else opaqueLeaf) x

set_option maxHeartbeats 10000 in
instance elaboratedChooseOpaque (b : Bool) :
    ElaboratedCircuit (F p) field field (mainChooseOpaque b) := by
  elaborate_circuit

assert_has_const (elaboratedChooseOpaque (p := pBabybear) true).localLength opaqueLeaf
assert_no_const (elaboratedChooseOpaque (p := pBabybear) true).localLength opaqueLeafMain
assert_no_const (elaboratedChooseOpaque (p := pBabybear) true).localLength witnessField
assert_no_const (elaboratedChooseOpaque (p := pBabybear) true).output opaqueLeafMain
assert_no_const (elaboratedChooseOpaque (p := pBabybear) true).output witnessField

def mainChooseTrue (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← (if true then chainWeakened else opaqueLeaf) x
  witnessField (.expr x)

set_option maxHeartbeats 10000 in
instance elaboratedChooseTrue : ElaboratedCircuit (F p) field field mainChooseTrue := by
  elaborate_circuit

assert_no_const (elaboratedChooseTrue (p := pBabybear)).localLength opaqueLeafMain
assert_no_const (elaboratedChooseTrue (p := pBabybear)).localLength witnessField
assert_no_const (elaboratedChooseTrue (p := pBabybear)).output opaqueLeafMain
assert_no_const (elaboratedChooseTrue (p := pBabybear)).output witnessField

def mainChooseMatch (b : Bool) (x : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  (match b with | true => chain8 | false => opaqueLeaf) x

set_option maxHeartbeats 10000 in
instance elaboratedChooseMatch (b : Bool) :
    ElaboratedCircuit (F p) field field (mainChooseMatch b) := by
  elaborate_circuit

assert_has_const (elaboratedChooseMatch (p := pBabybear) true).localLength chain8
assert_no_const (elaboratedChooseMatch (p := pBabybear) true).localLength opaqueLeafMain
assert_no_const (elaboratedChooseMatch (p := pBabybear) true).localLength witnessField
assert_no_const (elaboratedChooseMatch (p := pBabybear) true).output opaqueLeafMain
assert_no_const (elaboratedChooseMatch (p := pBabybear) true).output witnessField

def mainChooseDeep (b : Bool) (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← (if b then chain8 else chainWeakened) x
  witnessField (.expr x)

set_option maxHeartbeats 10000 in
instance elaboratedChooseDeep (b : Bool) :
    ElaboratedCircuit (F p) field field (mainChooseDeep b) := by
  elaborate_circuit

assert_has_const (elaboratedChooseDeep (p := pBabybear) true).localLength chain8
assert_no_const (elaboratedChooseDeep (p := pBabybear) true).localLength opaqueLeafMain
assert_no_const (elaboratedChooseDeep (p := pBabybear) true).localLength witnessField
assert_no_const (elaboratedChooseDeep (p := pBabybear) true).output opaqueLeafMain
assert_no_const (elaboratedChooseDeep (p := pBabybear) true).output witnessField

-- Regression test for site-scoped unfolding: unfolding `opaqueLeaf` through an active chain call
-- (`chainWeakened`) must not leak into a later conditional bundle (`chooseOpaqueBundle b`) that
-- reuses `opaqueLeaf` inside an unreduced `if` branch.
def chooseOpaqueBundle (b : Bool) : FormalCircuit (F p) field field :=
  if b then opaqueLeaf else opaqueLeaf

def mainChooseAfterChain (b : Bool) (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← chainWeakened x
  let _ ← chooseOpaqueBundle b x
  witnessField (.expr x)

set_option maxHeartbeats 10000 in
instance elaboratedChooseAfterChain (b : Bool) :
    ElaboratedCircuit (F p) field field (mainChooseAfterChain b) := by
  elaborate_circuit

assert_no_const (elaboratedChooseAfterChain (p := pBabybear) true).localLength chainWeakened
assert_no_const (elaboratedChooseAfterChain (p := pBabybear) true).localLength opaqueLeafMain
assert_no_const (elaboratedChooseAfterChain (p := pBabybear) true).output chainWeakened
assert_no_const (elaboratedChooseAfterChain (p := pBabybear) true).output opaqueLeafMain
assert_no_const (elaboratedChooseAfterChain (p := pBabybear) true).output witnessField

-- Direct leaf call followed by a conditional reusing the same leaf bundle.
def mainDuplicateConditional (b : Bool) (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← opaqueLeaf x
  (if b then opaqueLeaf else opaqueLeaf) x

set_option maxHeartbeats 10000 in
instance elaboratedDuplicateConditional (b : Bool) :
    ElaboratedCircuit (F p) field field (mainDuplicateConditional b) := by
  elaborate_circuit

assert_no_const (elaboratedDuplicateConditional (p := pBabybear) true).localLength opaqueLeafMain
assert_no_const (elaboratedDuplicateConditional (p := pBabybear) true).output opaqueLeafMain
assert_no_const (elaboratedDuplicateConditional (p := pBabybear) true).output witnessField

-- Direct `.main` helper call followed by a subcircuit call whose opaque `output` wraps the same `.main`.
def mainMixedHelperAndOpaque (x : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let _ ← opaqueLeafMain x
  opaqueLeaf x

set_option maxHeartbeats 10000 in
instance elaboratedMixedHelperAndOpaque :
    ElaboratedCircuit (F p) field field mainMixedHelperAndOpaque := by
  elaborate_circuit

assert_nat_literal (elaboratedMixedHelperAndOpaque (p := pBabybear)).localLength 4
assert_has_const (elaboratedMixedHelperAndOpaque (p := pBabybear)).output opaqueLeafMain
assert_no_const (elaboratedMixedHelperAndOpaque (p := pBabybear)).output witnessField

end TestElaborateCircuit
