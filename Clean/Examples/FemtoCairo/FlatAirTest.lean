module

public import Clean.Examples.FemtoCairo.FlatAir
public import Clean.Examples.FemtoCairo.FlatAirTestData
public import Clean.Utils.Primes

-- `native_decide` runs compiled code from these modules.
public meta import Clean.Examples.FemtoCairo.FlatAir
public meta import Clean.Examples.FemtoCairo.FlatAirTestData
public meta import Clean.Utils.Primes

@[expose] public section

namespace Examples.FemtoCairo.FlatAirTest

open Clean.Air.Flat
open Types
open FlatAir
open FlatAirTestData
open Clean.Air.Flat.WitnessGeneration

def result : Except String (List ℕ × Bool × Bool) :=
  match femtoCairoGenerate (p := pBabybear) testProgram testProgram_valid
      memorySize_lt testMemory publicInput 1000 with
  | .error error => .error (toString error)
  | .ok witness =>
    .ok (witness.tables.map (·.table.length), constraintsHold witness, channelsBalanced witness)

/-- The witness has eight execution rows, a 32-row memory, and a 32-row program. -/
example : result = .ok ([8, 32, 32], true, true) := by native_decide

end Examples.FemtoCairo.FlatAirTest
