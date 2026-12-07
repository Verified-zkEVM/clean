/-
Poseidon Hash Function Specification

This file contains the mathematical specification of the Poseidon hash function,
parameterized over an arbitrary prime field `ZMod p` and matching circomlib's
round structure:
https://github.com/iden3/circomlib/blob/master/circuits/poseidon.circom
-/
module

public import Clean.Utils.Vector
public import Clean.Utils.PairingPrimes
public import Clean.Specs.PoseidonConstants
public import Clean.Specs.PoseidonConstantsBLS12_381

public meta import Clean.Utils.Vector
public meta import Clean.Utils.PairingPrimes
public meta import Clean.Specs.PoseidonConstants
public meta import Clean.Specs.PoseidonConstantsBLS12_381

@[expose] public section

namespace Specs.Poseidon

-- BN254 scalar field prime (same as used in circomlib/snarkjs)
-- Definitionally equal to CompPoly's scalarFieldSize, which has a Pratt certificate proof.
abbrev BN254_PRIME := BN254.scalarFieldSize

-- BLS12-381 scalar field prime (255-bit prime from CompPoly, with Pratt certificate proof).
abbrev BLS12_381_PRIME := BLS12_381.scalarFieldSize

abbrev F := ZMod BN254_PRIME
abbrev F_BLS12_381 := ZMod BLS12_381_PRIME

-- Number of full rounds (split into 4 at start, 4 at end)
def nRoundsF : ℕ := 8

-- Number of partial rounds for each t value (t = nInputs + 1) on BN254 (circomlib).
-- Index by (t - 2), so t=2 -> index 0, t=3 -> index 1, etc.
def N_ROUNDS_P : Vector ℕ 16 := #v[56, 57, 56, 60, 60, 63, 64, 63, 60, 66, 60, 65, 70, 60, 64, 68]

def nRoundsP (t : ℕ) : ℕ :=
  if h : t ≥ 2 ∧ t ≤ 17 then N_ROUNDS_P[t - 2]'(by omega) else 0

-- Number of partial rounds for each t value (t = nInputs + 1) on BLS12-381
-- (HadesHash `generate_params_poseidon.sage`, 128-bit security, alpha = 5, R_F = 8).
def N_ROUNDS_P_BLS12_381 : Vector ℕ 16 :=
  #v[56, 56, 56, 56, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57, 57]

def nRoundsP_BLS12_381 (t : ℕ) : ℕ :=
  if h : t ≥ 2 ∧ t ≤ 17 then N_ROUNDS_P_BLS12_381[t - 2]'(by omega) else 0

/-
============================================================================
CORE FUNCTIONS (Field-generic over `ZMod p`)
============================================================================
-/

-- S-box: x^5 (the Poseidon S-box for fields with gcd(5, p - 1) = 1, including BN254 and BLS12-381)
def sigma {p : ℕ} (x : ZMod p) : ZMod p := x ^ 5

-- Add round constants to state
def ark {p : ℕ} {n t : ℕ} (C : Vector ℕ n) (offset : ℕ) (state : Vector (ZMod p) t) :
    Vector (ZMod p) t :=
  Vector.ofFn fun i =>
    if h : offset + i < n then
      state[i] + C[offset + i]
    else
      state[i]

-- Matrix-vector multiplication (Mix layer)
def mix {p : ℕ} {t : ℕ} (M : Vector (Vector ℕ t) t) (state : Vector (ZMod p) t) :
    Vector (ZMod p) t :=
  Vector.ofFn fun i =>
    (List.range t).foldl (fun acc j =>
      if hj : j < t then
        acc + M[j][i] * state[j]
      else acc
    ) 0

-- Apply S-box to all elements (full round)
def sboxFull {p : ℕ} {t : ℕ} (state : Vector (ZMod p) t) : Vector (ZMod p) t :=
  state.map sigma

-- Apply S-box to first element only (partial round)
def sboxPartial {p : ℕ} {t : ℕ} (state : Vector (ZMod p) t) (h : 0 < t) : Vector (ZMod p) t :=
  Vector.ofFn fun i =>
    if i.val = 0 then sigma state[0]
    else state[i]

/-
============================================================================
POSEIDON PERMUTATION (Circomlib round structure)
Round structure: ARK_initial → (SBOX → ARK → MIX)^(Rf/2) → (SBOX_partial → ARK_partial → MIX)^Rp → (SBOX → ARK → MIX)^(Rf/2-1) → SBOX → MIX
============================================================================
-/

-- One full round (circomlib style): sbox_full -> ark -> mix
def fullRoundCircom {p : ℕ} {n t : ℕ} (C : Vector ℕ n) (M : Vector (Vector ℕ t) t) (offset : ℕ)
    (state : Vector (ZMod p) t) : Vector (ZMod p) t :=
  state |> sboxFull |> ark C offset |> mix M

-- One partial round (circomlib style): sbox on first element, ark on first element, mix
-- Note: In circomlib partial rounds, only first element gets sbox and ark
def partialRoundCircom {p : ℕ} {n t : ℕ} (C : Vector ℕ n) (M : Vector (Vector ℕ t) t) (offset : ℕ)
    (state : Vector (ZMod p) t) (h : 0 < t) : Vector (ZMod p) t :=
  -- Apply sbox to first element, then add round constant to first element
  let state' : Vector (ZMod p) t := Vector.ofFn fun i =>
    if i.val = 0 then
      let sboxed := sigma state[0]
      if hoff : offset < n then
        sboxed + C[offset]
      else sboxed
    else state[i]
  mix M state'

-- Apply n full rounds (circomlib style) starting from given offset
def fullRoundsCircom {p : ℕ} {cLen t : ℕ} (C : Vector ℕ cLen) (M : Vector (Vector ℕ t) t)
    (nRounds : ℕ) (offset : ℕ) (state : Vector (ZMod p) t) : Vector (ZMod p) t :=
  match nRounds with
  | 0 => state
  | r + 1 =>
    let state' := fullRoundCircom C M offset state
    fullRoundsCircom C M r (offset + t) state'

-- Apply n partial rounds (circomlib style) starting from given offset
-- Each partial round uses only 1 constant (for the first element)
def partialRoundsCircom {p : ℕ} {cLen t : ℕ} (C : Vector ℕ cLen) (M : Vector (Vector ℕ t) t)
    (nRounds : ℕ) (offset : ℕ) (state : Vector (ZMod p) t) (h : 0 < t) : Vector (ZMod p) t :=
  match nRounds with
  | 0 => state
  | r + 1 =>
    let state' := partialRoundCircom C M offset state h
    partialRoundsCircom C M r (offset + 1) state' h  -- +1 not +t for partial rounds

/-- Unoptimized circomlib-schedule Poseidon hash for any prime field `ZMod p`, width `t ≥ 2`,
partial round count `nP`, compressed constants `C`, and transposed MDS matrix `M`. -/
def poseidonCircom {p : ℕ} {cLen t : ℕ} (C : Vector ℕ cLen) (M : Vector (Vector ℕ t) t)
    (nP : ℕ) (ht : 2 ≤ t) (inputs : Vector (ZMod p) (t - 1)) : ZMod p :=
  let state : Vector (ZMod p) t := Vector.ofFn fun i =>
    if hi : i.val = 0 then 0 else inputs[i.val - 1]'(by omega)
  let state := ark C 0 state
  let state := fullRoundsCircom C M 4 t state
  let state := partialRoundsCircom C M nP (t + 4 * t) state (by omega)
  let state := fullRoundsCircom C M 3 (t + 4 * t + nP) state
  let state := state |> sboxFull |> mix M
  state[0]'(by omega)

/-
============================================================================
POSEIDON HASH FUNCTIONS (BN254 Circomlib compatible)

Round structure for t=2, nRoundsF=8, nRoundsP=56:
1. Initial ARK: C[0..1]
2. First half full rounds (4): (SBOX → ARK → MIX), using C[2..9] (4 rounds × 2)
3. Partial rounds (56): (SBOX_first → ARK_first → MIX), using C[10..65] (56 × 1)
4. Second half full rounds (3): (SBOX → ARK → MIX), using C[66..71] (3 rounds × 2)
5. Final: SBOX → MIX (no ARK)
============================================================================
-/

-- Poseidon hash for 1 input (t=2)
def poseidon1 (input : F) : F :=
  let t := 2
  let nP := 56  -- N_ROUNDS_P[0]
  let state : Vector F 2 := #v[0, input]
  let state := ark C_t2 0 state
  let state := fullRoundsCircom C_t2 M_t2 4 t state
  let state := partialRoundsCircom C_t2 M_t2 nP (t + 4*t) state (by omega)
  let state := fullRoundsCircom C_t2 M_t2 3 (t + 4*t + nP) state
  let state := state |> sboxFull |> mix M_t2
  state[0]

-- Poseidon hash for 2 inputs (t=3)
def poseidon2 (inputs : Vector F 2) : F :=
  let t := 3
  let nP := 57  -- N_ROUNDS_P[1]
  let state : Vector F 3 := #v[(0 : F), inputs[0], inputs[1]]
  let state := ark C_t3 0 state
  let state := fullRoundsCircom C_t3 M_t3 4 t state
  let state := partialRoundsCircom C_t3 M_t3 nP (t + 4*t) state (by omega)
  let state := fullRoundsCircom C_t3 M_t3 3 (t + 4*t + nP) state
  let state := state |> sboxFull |> mix M_t3
  state[0]

-- Poseidon hash for 3 inputs (t=4)
def poseidon3 (inputs : Vector F 3) : F :=
  let t := 4
  let nP := 56  -- N_ROUNDS_P[2]
  let state : Vector F 4 := #v[(0 : F), inputs[0], inputs[1], inputs[2]]
  let state := ark C_t4 0 state
  let state := fullRoundsCircom C_t4 M_t4 4 t state
  let state := partialRoundsCircom C_t4 M_t4 nP (t + 4*t) state (by omega)
  let state := fullRoundsCircom C_t4 M_t4 3 (t + 4*t + nP) state
  let state := state |> sboxFull |> mix M_t4
  state[0]

-- Poseidon hash for 4 inputs (t=5)
def poseidon4 (inputs : Vector F 4) : F :=
  let t := 5
  let nP := 60  -- N_ROUNDS_P[3]
  let state : Vector F 5 := #v[(0 : F), inputs[0], inputs[1], inputs[2], inputs[3]]
  let state := ark C_t5 0 state
  let state := fullRoundsCircom C_t5 M_t5 4 t state
  let state := partialRoundsCircom C_t5 M_t5 nP (t + 4*t) state (by omega)
  let state := fullRoundsCircom C_t5 M_t5 3 (t + 4*t + nP) state
  let state := state |> sboxFull |> mix M_t5
  state[0]

/-
============================================================================
TEST VECTORS
BN254 test vectors from circomlibjs and BLS12-381 test vector from
poseidon-bls12381 / poseidon-bls12381-circom.
============================================================================
-/

-- Test poseidon1 (1 input)
-- poseidon([1]) = 18586133768512220936620570745912940619677854269274689475585506675881198879027
example : poseidon1 (1 : F) =
    (18586133768512220936620570745912940619677854269274689475585506675881198879027 : F) := by
  native_decide

example : poseidon1 (0 : F) =
    (19014214495641488759237505126948346942972912379615652741039992445865937985820 : F) := by
  native_decide

example : poseidon1 (123 : F) =
    (9904028930859697121695025471312564917337032846528014134060777877259199866166 : F) := by
  native_decide

-- Test vector 1: poseidon([1, 2]) = 0x115cc0f5e7d690413df64c6b9662e9cf2a3617f2743245519e19607a4417189a
-- In decimal: 7853200120776062878684798364095072458815029376092732009249414926327459813530
example : poseidon2 #v[(1 : F), 2] =
    (0x115cc0f5e7d690413df64c6b9662e9cf2a3617f2743245519e19607a4417189a : F) := by
  native_decide

-- Test vector 2: poseidon([1, 0, 0]) = 16319005924338521988144249782199320915969277491928916027259324394544057385749
example : poseidon3 #v[(1 : F), 0, 0] =
    (16319005924338521988144249782199320915969277491928916027259324394544057385749 : F) := by
  native_decide

-- Test vector 3: poseidon([0, 0, 0]) = 5317387130258456662214331362918410991734007599705406860481038345552731150762
example : poseidon3 #v[(0 : F), 0, 0] =
    (5317387130258456662214331362918410991734007599705406860481038345552731150762 : F) := by
  native_decide

-- Test vector 4: poseidon([1, 2, 3, 4]) = 0x299c867db6c1fdd79dcefa40e4510b9837e60ebb1ce0663dbaa525df65250465
-- In decimal: 18821383157269793795438455681495246036402687001665670618754263018637548127845
example : poseidon4 #v[(1 : F), 2, 3, 4] =
    (0x299c867db6c1fdd79dcefa40e4510b9837e60ebb1ce0663dbaa525df65250465 : F) := by
  native_decide

-- BLS12-381 test vector from poseidon-bls12381 and poseidon-bls12381-circom:
-- poseidon2([1, 2]) = 0x3fb8310b0e962b75bffec5f9cfcbf3f965a7b1d2dcac8d95ccb13d434e08e5fa
example : poseidonCircom BLS12_381.C_t3 BLS12_381.M_t3 56 (by decide) #v[(1 : F_BLS12_381), 2] =
    (0x3fb8310b0e962b75bffec5f9cfcbf3f965a7b1d2dcac8d95ccb13d434e08e5fa : F_BLS12_381) := by
  native_decide

end Specs.Poseidon
