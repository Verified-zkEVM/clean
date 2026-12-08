module

public import Clean.Circuit.WitnessExport
public import Clean.Circuit.WitnessGeneration
public import Clean.Gadgets.Poseidon2.Permutation

public meta import Clean.Circuit.WitnessExport
public meta import Clean.Circuit.WitnessGeneration
public meta import Clean.Gadgets.Poseidon2.Permutation

open Clean

@[expose] public section

namespace Gadgets.Poseidon2.Test

/-- info: exportable ✓ (577 witness cells) -/
#guard_msgs in
#assert_exportable babyBear16

/-- info: exportable ✓ (316 witness cells) -/
#guard_msgs in
#assert_exportable koalaBear16

/-- Run a width-`t` `FormalCircuit` through `Circuit.witgen` and evaluate its output vector. -/
def runPermutation {p t : ℕ} [Fact p.Prime]
    (c : FormalCircuit (F p) (fields t) (fields t))
    (input : Vector (F p) t) : Vector (F p) t :=
  let inputVar : Vector (Expression (F p)) t := Vector.ofFn fun i => var { index := i.val }
  let data := ProverData.empty (F p)
  let hint := ProverHint.empty (F p)
  let trace := (c.main inputVar).witgen data hint input.toArray
  let env : Environment (F p) := Environment.fromArray trace data
  eval env (c.output inputVar t)

/-- End-to-end witness execution of BabyBear width-16 Poseidon2 matches Plonky3's reference vector. -/
example : runPermutation babyBear16 Specs.Poseidon2.BabyBear16.testInput =
    Specs.Poseidon2.BabyBear16.testExpected := by
  native_decide

/-- End-to-end witness execution of KoalaBear width-16 Poseidon2 matches Plonky3's reference vector. -/
example : runPermutation koalaBear16 Specs.Poseidon2.KoalaBear16.testInput =
    Specs.Poseidon2.KoalaBear16.testExpected := by
  native_decide

/-- Minimal Mersenne31 width-4 (`d = 5`) configuration exercising `SboxDegree.d5` and `k = 1`. -/
def mersenne4Params : Specs.Poseidon2.Params pMersenne 1 where
  deg := .d5
  halfFullRounds := 1
  nPartial := 1
  blocks_pos := by decide
  halfFullRounds_pos := by decide
  nPartial_pos := by decide
  externalInitConstants := #v[#v[1, 2, 3, 4]]
  internalConstants := #v[5]
  externalFinalConstants := #v[#v[6, 7, 8, 9]]
  internalDiag := #v[2147483645, 1, 2, 3]

/-- info: exportable ✓ (28 witness cells) -/
#guard_msgs in
#assert_exportable (Permutation.circuit mersenne4Params)

example : runPermutation (Permutation.circuit mersenne4Params) #v[1, 2, 3, 4] =
    Specs.Poseidon2.permutation mersenne4Params #v[1, 2, 3, 4] := by
  native_decide

end Gadgets.Poseidon2.Test
