/-
Adapted from Zcash/Meta/AxiomCheck.lean in zcash/ironwood at
86e3c7026db8c9af27ca731e6b5c7f2d8fc7f0fc.
Copyright (c) 2026 Zcash Protocol Developers
Released under the MIT license as described in LICENSE.
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
public meta import Lean.DeclarationRange
public meta import Lean.Compiler.CSimpAttr
public meta import Lean.Compiler.ExternAttr
public meta import Lean.Compiler.ImplementedByAttr
public meta import Lean.Compiler.NoncomputableAttr
public meta import Lean.Compiler.Old

/-!
# Pinning axiom footprints

Both commands check the kernel's transitive axiom set and reject unchecked compiled-body
overrides in the current module and its imports, except for the ambient dependencies below.
Write full declaration names so an `open` cannot silently redirect a pin.

Use `import all` for a module whose private native auxiliaries or unexposed definitions
need to be inspected. Ordinary imports can hide their bodies and source ranges.
-/

public meta section

open Lean Elab Command

namespace Clean.Meta.AxiomCheck

private def resolvePin (id : Ident) : CommandElabM Name := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let full := privateToUserName name
  unless id.getId == full || id.getId == rootNamespace ++ full do
    throwErrorAt id "Write the fully qualified name '{full}'"
  return name

/-- The toolchain and Mathlib stack already use foreign primitives. Check every other
module, including new dependencies, even for overrides outside the pinned term. -/
private def isAmbient (mod : Name) : Bool :=
  #[`Init, `Lean, `Std, `Lake, `Batteries, `Mathlib, `Aesop, `Qq, `Plausible, `ProofWidgets,
    `ImportGraph, `LeanSearchClient, `Cli].contains mod.getRoot

private def resolveTarget (id : Ident) : CommandElabM Name := do
  let name ← resolvePin id
  let env ← getEnv
  -- Even an ambient declaration must use its own body when pinned directly.
  if (Compiler.getImplementedBy? env name).isSome then
    throwError "{id} has a compiled-body override (@[implemented_by])"
  if isExtern env name then
    throwError "{id} has a compiled-body override (@[extern])"

  -- Parametric attributes index imported entries by module and keep local names separately.
  let impl := Compiler.implementedByAttr.ext
  let ext := externAttr.ext
  let mut overrides := (impl.getState env).1.map (·, `implemented_by) ++
    (ext.getState env).1.map (·, `extern)
  let mods := env.header.moduleNames
  for h : i in [:mods.size] do
    let impls := impl.getModuleEntries env i
    let externs := ext.getModuleEntries env i
    if impls.isEmpty && externs.isEmpty then continue
    if isAmbient mods[i] then continue
    for (decl, _) in impls do overrides := (decl, `implemented_by) :: overrides
    for (decl, _) in externs do overrides := (decl, `extern) :: overrides
  unless overrides.isEmpty do
    let entries := overrides.map fun (decl, attr) => s!"{privateToUserName decl} (@[{attr}])"
    throwError "Cannot pin {id} with compiled-body overrides in scope: \
      {String.intercalate ", " entries.mergeSort}"
  return name

/-- Read from the right, since the owner's name can itself contain the marker. Lean gives
the auxiliary a private prefix in a module, even when the owner is public. -/
private def nativeOwner? : Name → Option Name
  | .str (.str owner "_native") "native_decide" => some (privateToUserName owner)
  | .str p _ | .num p _ => nativeOwner? p
  | .anonymous => none

/-- A matching name alone could be a hand-written axiom. Check where Lean emitted it.
The start must be strictly inside the owner (macro-generated siblings can share a range).
The end can extend past the owner when a tactic discharges an auto-parameter. -/
private def checkOrigin (owner ax : Name) : CommandElabM Unit := do
  let env ← getEnv
  -- A later declaration under the owner's namespace can hide an earlier auxiliary
  -- from prefix-based asynchronous lookup. Read the merged ranges, as for the kernel below.
  let some outer := declRangeExt.find? env owner (asyncMode := .sync)
    | throwError "Missing source range for {owner}. Use 'import all' for its module."
  let some inner := declRangeExt.find? env ax (asyncMode := .sync)
    | throwError "Missing source range for {ax}. Use 'import all' for its module."
  unless env.getModuleIdxFor? owner == env.getModuleIdxFor? ax &&
      outer.range.pos.lt inner.range.pos && !outer.range.endPos.lt inner.range.pos do
    throwError "Axiom {ax} was not emitted inside {owner}"

/-- The type of a native axiom mentions the term that ran. Follow its data dependencies
and compiler simplifications, skipping erased proofs. A partial definition has an opaque
kernel constant and a separate, unchecked recursive implementation. -/
private def checkNativeEvaluation (native : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let kernel := env.checked.get
  let replacements := (Compiler.CSimp.ext.getState env).map
  let mut todo := native
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let decl := todo.back!
    todo := todo.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := kernel.find? decl | continue
    if info matches .opaqueInfo _ then
      let ambient := (env.getModuleIdxFor? decl).any fun i =>
        isAmbient env.header.moduleNames[i.toNat]!
      if !ambient && (kernel.find? (Compiler.mkUnsafeRecName decl)).isSome then
        throwError "Native evaluation depends on partial definition {privateToUserName decl}"
    todo := todo ++ info.type.getUsedConstants
    if let some value := info.value? then
      todo := todo ++ value.getUsedConstants
    if let .inductInfo ind := info then
      todo := todo ++ ind.ctors.toArray
    if let some replacement := replacements.find? decl then
      todo := todo.push replacement.toDeclName

private def checkNative (id : Ident) (native : Array Name) (ids : Array Ident) :
    CommandElabM Unit := do
  let owners ← ids.mapM resolvePin
  if native.isEmpty then
    unless owners.isEmpty do
      throwError "{id} uses no native_decide axioms. Drop '+native(...)'."
    return
  let actual := (native.filterMap nativeOwner?).toList.eraseDups
  unless (owners.map privateToUserName).toList.mergeSort Name.lt == actual.mergeSort Name.lt do
    let expected := String.intercalate ", " (actual.map toString)
    throwError "The native_decide axioms of {id} require '+native({expected})'"
  -- Compare the axioms themselves as well. A different axiom can mimic the same owner.
  for owner in owners do
    let ownedBy := fun ax => nativeOwner? ax == some (privateToUserName owner)
    let owned := (← collectAxioms owner).filter ownedBy
    unless owned == native.filter ownedBy do
      throwError "{id} does not use exactly the native_decide axioms owned by {owner}"
    for ax in owned do checkOrigin owner ax
  checkNativeEvaluation native

private def checkBudget (id : Ident) (axs : Array Name) (allowChoice : Bool) :
    CommandElabM Unit := do
  let unexpected := axs.filter fun ax =>
    ax != ``propext && ax != ``Quot.sound && !(allowChoice && ax == ``Classical.choice)
  unless unexpected.isEmpty do
    throwError "{id} depends on unexpected axioms: {unexpected.toList}"

/-- `assert_axioms foo` permits only `propext`, `Classical.choice` and `Quot.sound`.
`+native(A, B)` additionally permits exactly the native_decide axioms owned by the
fully qualified declarations `A` and `B`. Both forms reject compiled-body overrides. -/
syntax "assert_axioms " ident (" +native" "(" ident,+ ")")? : command

elab_rules : command
  | `(assert_axioms $id:ident $[+native($owners:ident,*)]?) => do
    let name ← resolveTarget id
    let (native, other) := (← collectAxioms name).partition fun ax => (nativeOwner? ax).isSome
    checkNative id native (owners.map (·.getElems) |>.getD #[])
    checkBudget id other true

/-- `assert_computable foo` requires a safe, computable `def` using only `propext` and
`Quot.sound`. Use `+choice` exactly when `Classical.choice` occurs in erased positions.
The compiler checks that the definition computes without it. -/
elab "assert_computable " id:ident choice:("+choice")? : command => do
  let name ← resolveTarget id
  let .defnInfo info ← liftCoreM <| getConstInfo name
    | throwError "{id} is not a def"
  if info.hints matches .abbrev then
    throwError "{id} is an abbrev"
  match info.safety with
  | .safe => pure ()
  | .unsafe => throwError "{id} is unsafe"
  | .partial => throwError "{id} is partial"
  if isNoncomputable (← getEnv) name then
    throwError "{id} is noncomputable"
  let axs ← collectAxioms name
  if choice.isSome && !axs.contains ``Classical.choice then
    throwError "{id} does not depend on Classical.choice. Drop '+choice'."
  if axs.any fun ax => (nativeOwner? ax).isSome then
    throwError "{id} depends on native_decide"
  checkBudget id axs choice.isSome

end Clean.Meta.AxiomCheck
