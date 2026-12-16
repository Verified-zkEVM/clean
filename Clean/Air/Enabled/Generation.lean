module

public import Clean.Air.Enabled.Statement
public import Clean.Air.WitnessGeneration

@[expose] public section

/-!
# Generating a witness with public capacities

Balance real interactions once, then fill the remaining slots with disabled rows.
-/

namespace Clean.Air.Flat.Enabled
open WitnessGeneration

variable {F : Type} [FiniteField F]
variable {PublicIO : TypeMap} [ProvableType PublicIO]

def generate (ens : Ensemble F PublicIO) (balance : Balance F) (p : CapacityProfile) (fuel : ℕ)
    (publicInput : PublicIO F) (proverInput : ens.ProverInput F) :
    Except GenerationError (Witness ens) := do
  match validateGeneration ens with
  | .error e => throw (.validation e)
  | .ok valid => do
    unless ∀ c ∈ ens.tables, Supported c do
      throw (.assembly "enabled rows require in-bounds expressions and channel lookups")
    unless ens.interactionsFit balance (heights ens p) do
      throw (.assembly "capacity profile exceeds the interaction bound")
    let (rows, _, _) ← generateRows valid fuel publicInput proverInput
    let w ← assemble ens publicInput rows
    for t in w.tables do
      unless t.table.length ≤ height p t.component do
        throw (.assembly s!"component '{t.component.circuit.name}' exceeds its capacity")
    return Witness.pad p w

end Clean.Air.Flat.Enabled
