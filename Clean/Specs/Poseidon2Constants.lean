/-
Official Plonky3 Poseidon2 Parameters and Reference Test Vectors

Width-16 instantiations for the 31-bit STARK prime fields BabyBear
(`p = 2^31 - 2^27 + 1`, `d = 7`, `R_F = 8`, `R_P = 13`) and KoalaBear
(`p = 2^31 - 2^24 + 1`, `d = 3`, `R_F = 8`, `R_P = 20`).

Round constants, internal diagonals, and test vectors match Plonky3
(`baby-bear/src/poseidon2.rs` and `koala-bear/src/poseidon2.rs`).
-/
module

public import Clean.Specs.Poseidon2
public import Clean.Utils.Primes

public meta import Clean.Specs.Poseidon2
public meta import Clean.Utils.Primes

@[expose] public section

namespace Specs.Poseidon2

namespace BabyBear16

/-- Initial external round constants (4 rounds × 16 elements) for BabyBear width-16 Poseidon2. -/
def externalInitConstants : Vector (Vector ℕ 16) 4 := #v[
  #v[
      0x69cbb6af, 0x46ad93f9, 0x60a00f4e, 0x6b1297cd, 0x23189afe, 0x732e7bef, 0x72c246de, 0x2c941900,
      0x0557eede, 0x1580496f, 0x3a3ea77b, 0x54f3f271, 0x0f49b029, 0x47872fe1, 0x221e2e36, 0x1ab7202e
    ],
  #v[
      0x487779a6, 0x3851c9d8, 0x38dc17c0, 0x209f8849, 0x268dcee8, 0x350c48da, 0x5b9ad32e, 0x0523272b,
      0x3f89055b, 0x01e894b2, 0x13ddedde, 0x1b2ef334, 0x7507d8b4, 0x6ceeb94e, 0x52eb6ba2, 0x50642905
    ],
  #v[
      0x05453f3f, 0x06349efc, 0x6922787c, 0x04bfff9c, 0x768c714a, 0x3e9ff21a, 0x15737c9c, 0x2229c807,
      0x0d47f88c, 0x097e0ecc, 0x27eadba0, 0x2d7d29e4, 0x3502aaa0, 0x0f475fd7, 0x29fbda49, 0x018afffd
    ],
  #v[
      0x0315b618, 0x6d4497d1, 0x1b171d9e, 0x52861abd, 0x2e5d0501, 0x3ec8646c, 0x6e5f250a, 0x148ae8e6,
      0x17f5fa4a, 0x3e66d284, 0x0051aa3b, 0x483f7913, 0x2cfe5f15, 0x023427ca, 0x2cc78315, 0x1e36ea47
    ]
]

/-- Final external round constants (4 rounds × 16 elements) for BabyBear width-16 Poseidon2. -/
def externalFinalConstants : Vector (Vector ℕ 16) 4 := #v[
  #v[
      0x7290a80d, 0x6f7e5329, 0x598ec8a8, 0x76a859a0, 0x6559e868, 0x657b83af, 0x13271d3f, 0x1f876063,
      0x0aeeae37, 0x706e9ca6, 0x46400cee, 0x72a05c26, 0x2c589c9e, 0x20bd37a7, 0x6a2d3d10, 0x20523767
    ],
  #v[
      0x5b8fe9c4, 0x2aa501d6, 0x1e01ac3e, 0x1448bc54, 0x5ce5ad1c, 0x4918a14d, 0x2c46a83f, 0x4fcf6876,
      0x61d8d5c8, 0x6ddf4ff9, 0x11fda4d3, 0x02933a8f, 0x170eaf81, 0x5a9c314f, 0x49a12590, 0x35ec52a1
    ],
  #v[
      0x58eb1611, 0x5e481e65, 0x367125c9, 0x0eba33ba, 0x1fc28ded, 0x066399ad, 0x0cbec0ea, 0x75fd1af0,
      0x50f5bf4e, 0x643d5f41, 0x6f4fe718, 0x5b3cbbde, 0x1e3afb3e, 0x296fb027, 0x45e1547b, 0x4a8db2ab
    ],
  #v[
      0x59986d19, 0x30bcdfa3, 0x1db63932, 0x1d7c2824, 0x53b33681, 0x0673b747, 0x038a98a3, 0x2c5bce60,
      0x351979cd, 0x5008fb73, 0x547bca78, 0x711af481, 0x3f93bf64, 0x644d987b, 0x3c8bcd87, 0x608758b8
    ]
]

/-- Internal round constants (13 scalar elements) for BabyBear width-16 Poseidon2. -/
def internalConstants : Vector ℕ 13 := #v[
    0x5a8053c0, 0x693be639, 0x3858867d, 0x19334f6b, 0x128f0fd8, 0x4e2b1ccb, 0x61210ce0, 0x3c318939,
    0x0b5b2f22, 0x2edb11d5, 0x213effdf, 0x0cac4606, 0x241af16d
  ]

/-- Internal diffusion diagonal `V` where `M_I = 1 + Diag(V)` for BabyBear width-16 Poseidon2:
`[-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/4, 1/8, 1/2^27, -1/2^8, -1/16, -1/2^27] (mod pBabybear)`. -/
def internalDiag : Vector ℕ 16 := #v[
    2013265919, 1, 2, 1006632961, 3, 4, 1006632960, 2013265918,
    2013265917, 2005401601, 1509949441, 1761607681, 2013265906, 7864320, 125829120, 15
  ]

/-- Plonky3 default width-16 Poseidon2 parameters over BabyBear (`d = 7`, `R_F = 8`, `R_P = 13`). -/
def params : Params pBabybear 4 where
  deg := .d7
  halfFullRounds := 4
  nPartial := 13
  blocks_pos := by decide
  halfFullRounds_pos := by decide
  nPartial_pos := by decide
  externalInitConstants := externalInitConstants
  internalConstants := internalConstants
  externalFinalConstants := externalFinalConstants
  internalDiag := internalDiag

/-- Reference input vector from Plonky3 `test_default_babybear_poseidon2_width_16`. -/
def testInput : Vector (ZMod pBabybear) 16 := #v[
  894848333, 1437655012, 1200606629, 1690012884, 71131202, 1749206695, 1717947831, 120589055,
  19776022, 42382981, 1831865506, 724844064, 171220207, 1299207443, 227047920, 1783754913
]

/-- Expected output vector from Plonky3 `test_default_babybear_poseidon2_width_16`. -/
def testExpected : Vector (ZMod pBabybear) 16 := #v[
  516096821, 90309867, 1101817252, 1660784290, 360715097, 1789519026, 1788910906, 563338433,
  319524748, 1741414159, 1650859320, 894311162, 1121347488, 1692793758, 1052633829, 1344246938
]

example : permutation params testInput = testExpected := by native_decide

end BabyBear16

namespace KoalaBear16

/-- Initial external round constants (4 rounds × 16 elements) for KoalaBear width-16 Poseidon2. -/
def externalInitConstants : Vector (Vector ℕ 16) 4 := #v[
  #v[
      0x7ee56a48, 0x11367045, 0x12e41941, 0x7ebbc12b, 0x1970b7d5, 0x662b60e8, 0x3e4990c6, 0x679f91f5,
      0x350813bb, 0x00874ad4, 0x28a0081a, 0x18fa5872, 0x5f25b071, 0x5e5d5998, 0x5e6fd3e7, 0x5b2e2660
    ],
  #v[
      0x6f1837bf, 0x3fe6182b, 0x1edd7ac5, 0x57470d00, 0x43d486d5, 0x1982c70f, 0x0ea53af9, 0x61d6165b,
      0x51639c00, 0x2dec352c, 0x2950e531, 0x2d2cb947, 0x08256cef, 0x1a0109f6, 0x1f51faf3, 0x5cef1c62
    ],
  #v[
      0x3d65e50e, 0x33d91626, 0x133d5a1e, 0x0ff49b0d, 0x38900cd1, 0x2c22cc3f, 0x28852bb2, 0x06c65a02,
      0x7b2cf7bc, 0x68016e1a, 0x15e16bc0, 0x5248149a, 0x6dd212a0, 0x18d6830a, 0x5001be82, 0x64dac34e
    ],
  #v[
      0x5902b287, 0x426583a0, 0x0c921632, 0x3fe028a5, 0x245f8e49, 0x43bb297e, 0x7873dbd9, 0x3cc987df,
      0x286bb4ce, 0x640a8dcd, 0x512a8e36, 0x03a4cf55, 0x481837a2, 0x03d6da84, 0x73726ac7, 0x760e7fdf
    ]
]

/-- Final external round constants (4 rounds × 16 elements) for KoalaBear width-16 Poseidon2. -/
def externalFinalConstants : Vector (Vector ℕ 16) 4 := #v[
  #v[
      0x43e7dc24, 0x259a5d61, 0x27e85a3b, 0x1b9133fa, 0x343e5628, 0x485cd4c2, 0x16e269f5, 0x165b60c6,
      0x25f683d9, 0x124f81f9, 0x174331f9, 0x77344dc5, 0x5a821dba, 0x5fc4177f, 0x54153bf5, 0x5e3f1194
    ],
  #v[
      0x3bdbf191, 0x088c84a3, 0x68256c9b, 0x3c90bbc6, 0x6846166a, 0x03f4238d, 0x463335fb, 0x5e3d3551,
      0x6e59ae6f, 0x32d06cc0, 0x596293f3, 0x6c87edb2, 0x08fc60b5, 0x34bcca80, 0x24f007f3, 0x62731c6f
    ],
  #v[
      0x1e1db6c6, 0x0ca409bb, 0x585c1e78, 0x56e94edc, 0x16d22734, 0x18e11467, 0x7b2c3730, 0x770075e4,
      0x35d1b18c, 0x22be3db5, 0x4fb1fbb7, 0x477cb3ed, 0x7d5311c6, 0x5b62ae7d, 0x559c5fa8, 0x77f15048
    ],
  #v[
      0x3211570b, 0x490fef6a, 0x77ec311f, 0x2247171b, 0x4e0ac711, 0x2edf69c9, 0x3b5a8850, 0x65809421,
      0x5619b4aa, 0x362019a7, 0x6bf9d4ed, 0x5b413dff, 0x617e181e, 0x5e7ab57b, 0x33ad7833, 0x3466c7ca
    ]
]

/-- Internal round constants (20 scalar elements) for KoalaBear width-16 Poseidon2. -/
def internalConstants : Vector ℕ 20 := #v[
    0x54dfeb5d, 0x7d40afd6, 0x722cb316, 0x106a4573, 0x45a7ccdb, 0x44061375, 0x154077a5, 0x45744faa,
    0x4eb5e5ee, 0x3794e83f, 0x47c7093c, 0x5694903c, 0x69cb6299, 0x373df84c, 0x46a0df58, 0x46b8758a,
    0x3241ebcb, 0x0b09d233, 0x1af42357, 0x1e66cec2
  ]

/-- Internal diffusion diagonal `V` where `M_I = 1 + Diag(V)` for KoalaBear width-16 Poseidon2:
`[-2, 1, 2, 1/2, 3, 4, -1/2, -3, -4, 1/2^8, 1/8, 1/2^24, -1/2^8, -1/8, -1/16, -1/2^24] (mod pKoalabear)`. -/
def internalDiag : Vector ℕ 16 := #v[
    2130706431, 1, 2, 1065353217, 3, 4, 1065353216, 2130706430,
    2130706429, 2122383361, 1864368129, 2130706306, 8323072, 266338304, 133169152, 127
  ]

/-- Plonky3 default width-16 Poseidon2 parameters over KoalaBear (`d = 3`, `R_F = 8`, `R_P = 20`). -/
def params : Params pKoalabear 4 where
  deg := .d3
  halfFullRounds := 4
  nPartial := 20
  blocks_pos := by decide
  halfFullRounds_pos := by decide
  nPartial_pos := by decide
  externalInitConstants := externalInitConstants
  internalConstants := internalConstants
  externalFinalConstants := externalFinalConstants
  internalDiag := internalDiag

/-- Reference input vector from Plonky3 `test_default_koalabear_poseidon2_width_16`. -/
def testInput : Vector (ZMod pKoalabear) 16 := #v[
  894848333, 1437655012, 1200606629, 1690012884, 71131202, 1749206695, 1717947831, 120589055,
  19776022, 42382981, 1831865506, 724844064, 171220207, 1299207443, 227047920, 1783754913
]

/-- Expected output vector from Plonky3 `test_default_koalabear_poseidon2_width_16`. -/
def testExpected : Vector (ZMod pKoalabear) 16 := #v[
  1934285469, 604889435, 133449501, 1026180808, 1830659359, 176667110, 1391183747, 351743874,
  1238264085, 1292768839, 2023573270, 1201586780, 1360691759, 1230682461, 748270449, 651545025
]

example : permutation params testInput = testExpected := by native_decide

end KoalaBear16

end Specs.Poseidon2
