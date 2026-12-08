/-
BLS12-381 Poseidon reference vectors for input arities 1 through 16 (state widths 2 through 17).

Generated against the official HadesHash Grain-LFSR specification
(`generate_params_poseidon.sage`, 128-bit security, `fieldSize = 255`, `alpha = 5`,
`R_F = 8`, `R_P = [56, 56, 56, 56, 57, ..., 57]`, zero initial capacity `[0, inputs...]`),
matching `jmagan/poseidon-bls12381` (commit `3c9cbf9a466721ebd2f8d19286a5f5a67b7574a0`) and
`jmagan/poseidon-bls12381-circom` (commit `d4f60a7ee906aa2aa06179d6a3d2b7a8dbb2b36e`).

Inputs for arity `n` are `[1, 2, ..., n]`.
-/
module

public import Clean.Specs.PoseidonOptimized

public meta import Clean.Specs.PoseidonOptimized

@[expose] public section

namespace Specs.PoseidonOptimized.BLS12_381

open Specs.Poseidon (F_BLS12_381)

example : poseidon params_t2 #v[(1 : F_BLS12_381)] =
    (33312903538086167554741214005086116725441315171650202128840830167854170336490 : F_BLS12_381) := by
  native_decide

-- Matches poseidon-bls12381 / poseidon-bls12381-circom test vector
-- 0x3fb8310b0e962b75bffec5f9cfcbf3f965a7b1d2dcac8d95ccb13d434e08e5fa
example : poseidon params_t3 #v[(1 : F_BLS12_381), 2] =
    (28821147804331559602169231704816259064962739503761913593647409715501647586810 : F_BLS12_381) := by
  native_decide

example : poseidon params_t4 #v[(1 : F_BLS12_381), 2, 3] =
    (41091099622722973056082071867846799679887891223501702244297781245659866568853 : F_BLS12_381) := by
  native_decide

example : poseidon params_t5 #v[(1 : F_BLS12_381), 2, 3, 4] =
    (21145329782224435656281698581333264404190182101555512590871803982657985796198 : F_BLS12_381) := by
  native_decide

example : poseidon params_t6 #v[(1 : F_BLS12_381), 2, 3, 4, 5] =
    (19910650718767919841341369211498575831516882113024471841705162516008347228033 : F_BLS12_381) := by
  native_decide

example : poseidon params_t7 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6] =
    (5976081871653250910620874069795420868936043846713243447124754802886779448220 : F_BLS12_381) := by
  native_decide

example : poseidon params_t8 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7] =
    (5951794095757481085919779002345090095026100094016102501996479854585033927390 : F_BLS12_381) := by
  native_decide

example : poseidon params_t9 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8] =
    (15367865982286806831160580074019332501176678691949824692745571370261751686839 : F_BLS12_381) := by
  native_decide

example : poseidon params_t10 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9] =
    (46425227340207990137169937929723316863802237483385758910191844188222150184714 : F_BLS12_381) := by
  native_decide

example : poseidon params_t11 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10] =
    (16482173003825121341410568624232112608747493961303939350213628491940846641688 : F_BLS12_381) := by
  native_decide

example : poseidon params_t12 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] =
    (25359853447062652827289896628603549519506498150713728726425441660092934397783 : F_BLS12_381) := by
  native_decide

example : poseidon params_t13 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] =
    (46752266178820119634591315081953340931227436217827550053657522059494450075410 : F_BLS12_381) := by
  native_decide

example : poseidon params_t14 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] =
    (19258313966991359521209093835891791139388377170889583023893531205006257480687 : F_BLS12_381) := by
  native_decide

example : poseidon params_t15 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] =
    (10638344602422740268745599433503396075930999277533738240642740921758047840142 : F_BLS12_381) := by
  native_decide

example : poseidon params_t16 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] =
    (568089291587783306990405751556738513924655934662720631854734143721381374404 : F_BLS12_381) := by
  native_decide

example : poseidon params_t17 #v[(1 : F_BLS12_381), 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] =
    (25855229287100031581361858649880969370309977279221631489485682419164947063378 : F_BLS12_381) := by
  native_decide

end Specs.PoseidonOptimized.BLS12_381
