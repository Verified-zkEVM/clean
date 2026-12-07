/-
BLS12-381 Poseidon constants for state widths 2-17.

The values are generated deterministically during elaboration using the official
HadesHash Grain-LFSR construction (`generate_params_poseidon.sage`, 128-bit
security, `fieldSize = 255`, `alpha = 5`, `R_F = 8`,
`R_P = [56, 56, 56, 56, 57, ..., 57]`) and transformed into circomlib's
optimized C/M/P/S representation.

All 11,650 base constants and MDS matrix entries across widths 2-17 match:
- Official HadesHash `generate_params_poseidon.sage`
- `jmagan/poseidon-bls12381` (commit `3c9cbf9a466721ebd2f8d19286a5f5a67b7574a0`)
- `jmagan/poseidon-bls12381-circom` (`circuits/poseidon255_constants.circom`,
  commit `d4f60a7ee906aa2aa06179d6a3d2b7a8dbb2b36e`,
  SHA-256 `77aa69beaffe8686bae8cc022bc414203a81879c3aeac83247b8e94fa6657396`)

The offline audit in `scripts/reproduce_poseidon_constants.py` pins canonical
SHA-256 digests of every generated table for both BN254 and BLS12-381.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Clean.Specs.PoseidonParameterElaboration

@[expose] public section

namespace Specs.Poseidon.ParameterGeneration.Generated.BLS12_381

set_option maxRecDepth 8192 in
def t2 : GeneratedVectors 2 56 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 2 56

set_option maxRecDepth 8192 in
def t3 : GeneratedVectors 3 56 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 3 56

set_option maxRecDepth 8192 in
def t4 : GeneratedVectors 4 56 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 4 56

set_option maxRecDepth 8192 in
def t5 : GeneratedVectors 5 56 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 5 56

set_option maxRecDepth 8192 in
def t6 : GeneratedVectors 6 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 6 57

set_option maxRecDepth 8192 in
def t7 : GeneratedVectors 7 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 7 57

set_option maxRecDepth 8192 in
def t8 : GeneratedVectors 8 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 8 57

set_option maxRecDepth 8192 in
def t9 : GeneratedVectors 9 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 9 57

set_option maxRecDepth 8192 in
def t10 : GeneratedVectors 10 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 10 57

set_option maxRecDepth 8192 in
def t11 : GeneratedVectors 11 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 11 57

set_option maxRecDepth 8192 in
def t12 : GeneratedVectors 12 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 12 57

set_option maxRecDepth 32768 in
def t13 : GeneratedVectors 13 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 13 57

set_option maxRecDepth 32768 in
def t14 : GeneratedVectors 14 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 14 57

set_option maxRecDepth 32768 in
def t15 : GeneratedVectors 15 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 15 57

set_option maxRecDepth 32768 in
def t16 : GeneratedVectors 16 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 16 57

set_option maxRecDepth 32768 in
def t17 : GeneratedVectors 17 57 :=
  poseidon_parameters% (0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001, 255) 17 57

end Specs.Poseidon.ParameterGeneration.Generated.BLS12_381

namespace Specs.Poseidon.BLS12_381

def C_t2 : Vector ℕ 72 := ParameterGeneration.Generated.BLS12_381.t2.C
def M_t2 : Vector (Vector ℕ 2) 2 := ParameterGeneration.Generated.BLS12_381.t2.M

def C_t3 : Vector ℕ 80 := ParameterGeneration.Generated.BLS12_381.t3.C
def M_t3 : Vector (Vector ℕ 3) 3 := ParameterGeneration.Generated.BLS12_381.t3.M

def C_t4 : Vector ℕ 88 := ParameterGeneration.Generated.BLS12_381.t4.C
def M_t4 : Vector (Vector ℕ 4) 4 := ParameterGeneration.Generated.BLS12_381.t4.M

def C_t5 : Vector ℕ 96 := ParameterGeneration.Generated.BLS12_381.t5.C
def M_t5 : Vector (Vector ℕ 5) 5 := ParameterGeneration.Generated.BLS12_381.t5.M

def C_t6 : Vector ℕ 105 := ParameterGeneration.Generated.BLS12_381.t6.C
def M_t6 : Vector (Vector ℕ 6) 6 := ParameterGeneration.Generated.BLS12_381.t6.M

def C_t7 : Vector ℕ 113 := ParameterGeneration.Generated.BLS12_381.t7.C
def M_t7 : Vector (Vector ℕ 7) 7 := ParameterGeneration.Generated.BLS12_381.t7.M

def C_t8 : Vector ℕ 121 := ParameterGeneration.Generated.BLS12_381.t8.C
def M_t8 : Vector (Vector ℕ 8) 8 := ParameterGeneration.Generated.BLS12_381.t8.M

def C_t9 : Vector ℕ 129 := ParameterGeneration.Generated.BLS12_381.t9.C
def M_t9 : Vector (Vector ℕ 9) 9 := ParameterGeneration.Generated.BLS12_381.t9.M

def C_t10 : Vector ℕ 137 := ParameterGeneration.Generated.BLS12_381.t10.C
def M_t10 : Vector (Vector ℕ 10) 10 := ParameterGeneration.Generated.BLS12_381.t10.M

def C_t11 : Vector ℕ 145 := ParameterGeneration.Generated.BLS12_381.t11.C
def M_t11 : Vector (Vector ℕ 11) 11 := ParameterGeneration.Generated.BLS12_381.t11.M

def C_t12 : Vector ℕ 153 := ParameterGeneration.Generated.BLS12_381.t12.C
def M_t12 : Vector (Vector ℕ 12) 12 := ParameterGeneration.Generated.BLS12_381.t12.M

def C_t13 : Vector ℕ 161 := ParameterGeneration.Generated.BLS12_381.t13.C
def M_t13 : Vector (Vector ℕ 13) 13 := ParameterGeneration.Generated.BLS12_381.t13.M

def C_t14 : Vector ℕ 169 := ParameterGeneration.Generated.BLS12_381.t14.C
def M_t14 : Vector (Vector ℕ 14) 14 := ParameterGeneration.Generated.BLS12_381.t14.M

def C_t15 : Vector ℕ 177 := ParameterGeneration.Generated.BLS12_381.t15.C
def M_t15 : Vector (Vector ℕ 15) 15 := ParameterGeneration.Generated.BLS12_381.t15.M

def C_t16 : Vector ℕ 185 := ParameterGeneration.Generated.BLS12_381.t16.C
def M_t16 : Vector (Vector ℕ 16) 16 := ParameterGeneration.Generated.BLS12_381.t16.M

def C_t17 : Vector ℕ 193 := ParameterGeneration.Generated.BLS12_381.t17.C
def M_t17 : Vector (Vector ℕ 17) 17 := ParameterGeneration.Generated.BLS12_381.t17.M

end Specs.Poseidon.BLS12_381

namespace Specs.PoseidonOptimized.BLS12_381

def P_t2 : Vector (Vector ℕ 2) 2 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t2.P
def S_t2 : Vector ℕ 168 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t2.S

def P_t3 : Vector (Vector ℕ 3) 3 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t3.P
def S_t3 : Vector ℕ 280 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t3.S

def P_t4 : Vector (Vector ℕ 4) 4 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t4.P
def S_t4 : Vector ℕ 392 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t4.S

def P_t5 : Vector (Vector ℕ 5) 5 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t5.P
def S_t5 : Vector ℕ 504 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t5.S

def P_t6 : Vector (Vector ℕ 6) 6 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t6.P
def S_t6 : Vector ℕ 627 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t6.S

def P_t7 : Vector (Vector ℕ 7) 7 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t7.P
def S_t7 : Vector ℕ 741 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t7.S

def P_t8 : Vector (Vector ℕ 8) 8 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t8.P
def S_t8 : Vector ℕ 855 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t8.S

def P_t9 : Vector (Vector ℕ 9) 9 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t9.P
def S_t9 : Vector ℕ 969 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t9.S

def P_t10 : Vector (Vector ℕ 10) 10 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t10.P
def S_t10 : Vector ℕ 1083 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t10.S

def P_t11 : Vector (Vector ℕ 11) 11 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t11.P
def S_t11 : Vector ℕ 1197 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t11.S

def P_t12 : Vector (Vector ℕ 12) 12 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t12.P
def S_t12 : Vector ℕ 1311 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t12.S

def P_t13 : Vector (Vector ℕ 13) 13 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t13.P
def S_t13 : Vector ℕ 1425 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t13.S

def P_t14 : Vector (Vector ℕ 14) 14 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t14.P
def S_t14 : Vector ℕ 1539 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t14.S

def P_t15 : Vector (Vector ℕ 15) 15 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t15.P
def S_t15 : Vector ℕ 1653 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t15.S

def P_t16 : Vector (Vector ℕ 16) 16 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t16.P
def S_t16 : Vector ℕ 1767 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t16.S

def P_t17 : Vector (Vector ℕ 17) 17 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t17.P
def S_t17 : Vector ℕ 1881 :=
  Specs.Poseidon.ParameterGeneration.Generated.BLS12_381.t17.S

end Specs.PoseidonOptimized.BLS12_381
