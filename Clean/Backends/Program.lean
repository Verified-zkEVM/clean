module

public import Clean.Air.WitnessGeneration

open Clean

@[expose] public section

/-!
Backend-independent extraction representation (`Backends.Program`) for flat AIR
ensembles, reusing Clean's expression and witness IR nodes, together with `lower`
to validate and convert an ensemble.
-/

namespace Backends

open Air.Flat
open Air.Flat.WitnessGeneration

variable {F : Type} [FiniteField F]
variable {PublicIO : TypeMap} [ProvableType PublicIO]

inductive LocalSort where
  | field
  | u64
deriving Repr, DecidableEq, BEq

def localHasSort (locals : List LocalSort) (index : ℕ) (sort : LocalSort) : Bool :=
  locals[index]? == some sort

mutual

def fexprWellFormed (locals : List LocalSort) : FExpr F → Bool
  | .expr _ | .const _ => true
  | .localVar index => localHasSort locals index .field
  | .add left right | .mul left right =>
      fexprWellFormed locals left && fexprWellFormed locals right
  | .inv value => fexprWellFormed locals value
  | .ofU64 value => u64exprWellFormed locals value
  | .ite condition thenValue elseValue =>
      bexprWellFormed locals condition && fexprWellFormed locals thenValue &&
        fexprWellFormed locals elseValue
  | .listGet values index =>
      fexprListWellFormed locals values && u64exprWellFormed locals index
  | .dataGet _ _ row _ | .hintGet _ _ row _ => u64exprWellFormed locals row

def fexprListWellFormed (locals : List LocalSort) : List (FExpr F) → Bool
  | [] => true
  | value :: values => fexprWellFormed locals value && fexprListWellFormed locals values

def u64exprWellFormed (locals : List LocalSort) : U64Expr F → Bool
  | .const _ | .idx => true
  | .localVar index => localHasSort locals index .u64
  | .val value => fexprWellFormed locals value
  | .add left right | .mul left right | .div left right | .mod left right |
      .land left right | .lor left right | .lxor left right |
      .shiftL left right | .shiftR left right =>
        u64exprWellFormed locals left && u64exprWellFormed locals right
  | .ite condition thenValue elseValue =>
      bexprWellFormed locals condition && u64exprWellFormed locals thenValue &&
        u64exprWellFormed locals elseValue

def bexprWellFormed (locals : List LocalSort) : BExpr F → Bool
  | .true | .false => true
  | .feq left right | .flt left right =>
      fexprWellFormed locals left && fexprWellFormed locals right
  | .neq left right | .lt left right =>
      u64exprWellFormed locals left && u64exprWellFormed locals right
  | .bit value _ => fexprWellFormed locals value
  | .not condition => bexprWellFormed locals condition
  | .and left right => bexprWellFormed locals left && bexprWellFormed locals right

end

def vexprWellFormed (locals : List LocalSort) : {n : ℕ} → VExpr F n → Bool
  | _, .lit values => values.toList.all (fexprWellFormed locals)
  | _, .mapRange _ body => fexprWellFormed locals body
  | _, .envRange _ => true
  | _, .bitsOf value => fexprWellFormed locals value
  | _, .append left right => vexprWellFormed locals left && vexprWellFormed locals right

def appendStepSort (locals : List LocalSort) : Step F → List LocalSort
  | .letF _ => locals ++ [.field]
  | .letU _ => locals ++ [.u64]

def stepsWellFormedFrom : List LocalSort → List (Step F) → Bool
  | _, [] => true
  | locals, .letF value :: steps =>
      fexprWellFormed locals value && stepsWellFormedFrom (locals ++ [.field]) steps
  | locals, .letU value :: steps =>
      u64exprWellFormed locals value && stepsWellFormedFrom (locals ++ [.u64]) steps

def stepSorts (initial : List LocalSort) (steps : List (Step F)) : List LocalSort :=
  steps.foldl appendStepSort initial

def witnessProgramWellFormed {n : ℕ} (steps : List (Step F))
    (output : VExpr F n) : Bool :=
  stepsWellFormedFrom [] steps && vexprWellFormed (stepSorts [] steps) output

/-- A witness program, whose local references all have the sort of an earlier step. -/
structure WitnessBlock (F : Type) [FiniteField F] where
  outputWidth : ℕ
  steps : List (Step F)
  output : VExpr F outputWidth
  well_formed : witnessProgramWellFormed steps output = true

def cellWellFormed (locals : List LocalSort) : Cell F → Bool
  | .fixed value | .witness value => fexprWellFormed locals value
  | .multiplicity => true

/-- The input program of a generation mode: its `let`-steps, and its input cells. -/
structure InputProgram (F : Type) [FiniteField F] where
  steps : List (Step F)
  cells : List (Cell F)
  well_formed :
    (stepsWellFormedFrom [] steps && cells.all (cellWellFormed (stepSorts [] steps))) = true

/-- The input columns of the fixed cells. -/
def InputProgram.fixedColumns (input : InputProgram F) : List ℕ :=
  (input.cells.zipIdx.filter (·.1.isFixed)).map (·.2)

structure ComponentProgram (F : Type) [FiniteField F] where
  name : String
  inputWidth : ℕ
  width : ℕ
  witnesses : List (WitnessBlock F)
  constraints : List (Expression F)
  interactions : List (AbstractInteraction F)

/-- A `DemandMode`. -/
structure DemandProgram (F : Type) [FiniteField F] where
  channel : String
  trigger : Channel.Direction
  /-- The guard, as a condition on the message cells. -/
  guard : BExpr F
  /-- The input of a new row, reading the message cells. -/
  input : InputProgram F
  /-- The input column of the multiplicity cell. -/
  multiplicity : Option ℕ
  padding : Array F

/-- How the rows of one component are generated. -/
inductive ModeProgram (F : Type) [FiniteField F] where
  | demand (mode : DemandProgram F)
  /-- `rows` rows, whose inputs are `input` at the row index, with multiplicity 0 in input column
  `multiplicity`. `rowOf` reads the message cells. -/
  | preallocated (channel : String) (trigger : Channel.Direction) (rows : UInt64)
      (input : InputProgram F)
      (rowOf : U64Expr F) (multiplicity : ℕ)

/-- An ensemble in the form that source-code backends print. -/
structure Program (F : Type) [FiniteField F] where
  publicInputWidth : ℕ
  proverInputWidth : ℕ
  hintTables : List HintTable
  components : List (ComponentProgram F)
  verifierInteractions : List (AbstractInteraction F)
  modes : List (ModeProgram F)
  fuel : ℕ
  /-- Printing keeps only the channel name. Check the full channels of the emitted interactions
  against one set of declarations before their predicates are erased. -/
  unique_channel_names : ∃ channels : List (RawChannel F), (channels.map (·.name)).Nodup ∧
    (∀ component ∈ components, component.interactions.map (·.channel) ⊆ channels) ∧
    verifierInteractions.map (·.channel) ⊆ channels

/-! ## Lowering a flat Clean ensemble to an extraction program -/

inductive LoweringError where
  | validation (error : ValidationError)
  | noComponents
  | duplicateChannelName (name : String)
  | nativeWitness (component operation : ℕ)
  | malformedWitnessLocals (component operation : ℕ)
  | malformedInputProgram (component : ℕ)
  | malformedGuard (component : ℕ)
  | malformedRowOf (component : ℕ)
  | legacyLookup (component : ℕ)
  | componentVariable (component index width : ℕ)
  | verifierVariable (index width : ℕ)
deriving Repr, DecidableEq

instance : ToString LoweringError where
  toString
    | .validation error => toString error
    | .noComponents => "the ensemble has no components"
    | .duplicateChannelName name => s!"duplicate channel name '{name}'"
    | .nativeWitness component operation =>
        s!"component {component} witness operation {operation} is a native Lean closure"
    | .malformedWitnessLocals component operation =>
        s!"component {component} witness operation {operation} has an invalid local reference"
    | .malformedInputProgram component =>
        s!"component {component} input program has an invalid local reference"
    | .malformedGuard component =>
        s!"component {component} guard has an invalid local reference"
    | .malformedRowOf component =>
        s!"component {component} row index program has an invalid local reference"
    | .legacyLookup component =>
        s!"component {component} contains a legacy lookup; extraction supports channels only"
    | .componentVariable component index width =>
        s!"component {component} expression reads cell {index}, but its width is {width}"
    | .verifierVariable index width =>
        s!"verifier interaction reads public cell {index}, but the public input width is {width}"

/-- Report a conflicting bus name on a list of declarations, even before building an
`Ensemble`. An ensemble already proves uniqueness. `Program.unique_channel_names` extends
this guarantee to the interactions printed by the backend. -/
def validateChannelNames (channels : List (RawChannel F)) : Except LoweringError Unit := do
  let mut seen : Std.HashSet String := {}
  for channel in channels do
    if seen.contains channel.name then throw (.duplicateChannelName channel.name)
    seen := seen.insert channel.name

def expressionBadVariable (width : ℕ) : Expression F → Option ℕ
  | .var cell => if cell.index < width then none else some cell.index
  | .const _ => none
  | .add left right | .mul left right =>
      expressionBadVariable width left |>.orElse (fun _ => expressionBadVariable width right)

def expressionsBadVariable (width : ℕ) (expressions : List (Expression F)) : Option ℕ :=
  expressions.findSome? (expressionBadVariable width)

def lowerWitness (component operation : ℕ) {width : ℕ}
    (code : WitgenIR F width) : Except LoweringError (WitnessBlock F) :=
  match code with
  | .native _ => .error (.nativeWitness component operation)
  | .ir steps output =>
      if h : witnessProgramWellFormed steps output then
        .ok { outputWidth := width, steps, output, well_formed := h }
      else
        .error (.malformedWitnessLocals component operation)

def lowerWitnesses (component : ℕ) (operations : List (FlatOperation F)) :
    Except LoweringError (List (WitnessBlock F)) := do
  operations.zipIdx.filterMapM fun (operation, index) =>
    match operation with
    | .witness _ code => return some (← lowerWitness component index code)
    | _ => return none

def lowerInputProgram {Input : TypeMap} [ProvableType Input] (index : ℕ)
    (cells : Vector (Cell F) (size Input)) (steps : List (Step F)) :
    Except LoweringError (InputProgram F) :=
  let cells := cells.toList
  if h : (stepsWellFormedFrom [] steps && cells.all (cellWellFormed (stepSorts [] steps))) = true
  then .ok { steps, cells, well_formed := h }
  else .error (.malformedInputProgram index)

/-- Carry the channel membership proof through lowering, including subcircuit interactions. -/
def lowerDeclaredComponent (index : ℕ) (component : Component F)
    {channels : List (RawChannel F)}
    (declared : component.circuit.channels ⊆ channels) :
    Except LoweringError { c : ComponentProgram F // c.interactions.map (·.channel) ⊆ channels } := do
  let operations := component.rowOperations
  unless operations.lookups.isEmpty do
    throw (.legacyLookup index)
  let flat := operations.toFlat
  let witnesses ← lowerWitnesses index flat
  let constraints := operations.constraints
  let interactions := operations.interactions
  let expressions := constraints ++ interactions.flatMap fun interaction =>
    interaction.mult :: interaction.msg.toList
  match expressionsBadVariable component.width expressions with
  | some cellIndex => throw (.componentVariable index cellIndex component.width)
  | none => pure ()
  return ⟨{
    name := component.circuit.name
    inputWidth := component.rowOffset
    width := component.width
    witnesses
    constraints
    interactions
  }, List.Subset.trans (component.circuit.channels_subset component.rowInputVar component.rowOffset)
    declared⟩

def lowerComponent (index : ℕ) (component : Component F) :
    Except LoweringError (ComponentProgram F) :=
  (lowerDeclaredComponent index component (List.Subset.refl _)).map Subtype.val

def lowerGeneration (index : ℕ) (component : Component F) (multiplicity : Option ℕ) :
    Except LoweringError (ModeProgram F) := do
  let (cells, steps) := component.generation.cells
  let input ← lowerInputProgram index cells steps
  let channel := component.generation.channelName
  match component.generation, multiplicity with
  | .demand mode, multiplicity =>
      let guard := mode.guardCondition
      unless bexprWellFormed [] guard do
        throw (.malformedGuard index)
      return .demand {
        channel, trigger := mode.trigger, guard, input, multiplicity
        padding := (toElements mode.padding).toArray }
  | .preallocated mode, some multiplicity =>
      unless u64exprWellFormed [] mode.rowIndex do
        throw (.malformedRowOf index)
      return .preallocated channel mode.trigger mode.height input mode.rowIndex multiplicity
  | .preallocated _, none =>
      throw (.validation (.multiplicityCells component.circuit.name 0))

/-- Validate the generation of an ensemble, and lower it to an extraction program. `fuel` bounds the
number of witness generation steps. -/
def lower (ensemble : Ensemble F PublicIO) (fuel : ℕ) : Except LoweringError (Program F) := do
  if ensemble.tables.isEmpty then throw .noComponents
  validateChannelNames ensemble.channels
  match validateGeneration ensemble with
  | .error error => throw (.validation error)
  | .ok valid =>
    let components ← ensemble.tables.attach.zipIdx.mapM fun (component, index) =>
      lowerDeclaredComponent index component.val (ensemble.tables_channels _ component.property)
    let modes ← (ensemble.tables.zip valid.multiplicities).zipIdx.mapM
      fun ((component, multiplicity), index) => lowerGeneration index component multiplicity
    let verifierInteractions := ensemble.verifier.interactions
    let verifierExpressions := verifierInteractions.flatMap fun interaction =>
      interaction.mult :: interaction.msg.toList
    match expressionsBadVariable (size PublicIO) verifierExpressions with
    | some cellIndex => throw (.verifierVariable cellIndex (size PublicIO))
    | none => pure ()
    return {
      publicInputWidth := size PublicIO
      proverInputWidth := size ensemble.ProverInput
      hintTables := ensemble.hintTables
      components := components.map Subtype.val
      verifierInteractions
      modes
      fuel
      unique_channel_names := by
        refine ⟨ensemble.channels, ensemble.unique_channel_names, ?_, ?_⟩
        · rw [List.forall_mem_map]
          exact fun component _ => component.property
        · intro channel h
          obtain ⟨interaction, hi, rfl⟩ := List.mem_map.mp h
          exact ensemble.verifier_channels (Verifier.Operations.channel_mem_of_mem_interactions hi)
    }

end Backends
