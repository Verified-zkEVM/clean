/-
Poseidon2 Permutation Specification

Pure mathematical specification of the Poseidon2 permutation
(Grassi, Khovratovich, Schofnegger 2023, ePrint 2023/323) matching Plonky3's
31-bit STARK layout (widths `t = 4 * k` with `k ≥ 1`, S-box degree `d ∈ {3, 5, 7}`):

  1. Initial external linear layer `M_E`
  2. `R_F / 2` initial full (external) rounds: `(addRC → sbox_all → M_E)`
  3. `R_P` partial (internal) rounds: `(addRC_0 → sbox_0 → M_I)`
  4. `R_F / 2` terminal full (external) rounds: `(addRC → sbox_all → M_E)`

where `M_E` applies the 4×4 MDS matrix `M_4 = [[2,3,1,1],[1,2,3,1],[1,1,2,3],[3,1,1,2]]`
to each 4-element chunk followed by adding the per-lane chunk sums, and
`M_I = 1_{t×t} + Diag(internalDiag)` maps `state[i] ↦ internalDiag[i] * state[i] + ∑ state`.
-/
module

public import Batteries.Data.Fin.Fold
public import Clean.Utils.Vector
public import Mathlib.Data.ZMod.Basic

public meta import Batteries.Data.Fin.Fold
public meta import Clean.Utils.Vector
public meta import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Specs.Poseidon2

/-- Supported S-box monomial degrees for Poseidon2 (`x ↦ x ^ d` with `gcd(d, p - 1) = 1`).
Covers KoalaBear (`d = 3`), Mersenne31 / BN254 / BLS12-381 (`d = 5`), and BabyBear / Goldilocks (`d = 7`). -/
inductive SboxDegree where
  | d3
  | d5
  | d7
deriving DecidableEq, Repr

/-- Exponent `d` of an `SboxDegree`. -/
def SboxDegree.nat : SboxDegree → ℕ
  | .d3 => 3
  | .d5 => 5
  | .d7 => 7

/-- Number of quadratic witness cells required to compute `x ^ d`. -/
def SboxDegree.witnessCount : SboxDegree → ℕ
  | .d3 => 2
  | .d5 => 3
  | .d7 => 4

/-- Parameter bundle for a Poseidon2 permutation over `ZMod p` of width `4 * k`. -/
structure Params (p k : ℕ) where
  deg : SboxDegree
  halfFullRounds : ℕ
  nPartial : ℕ
  blocks_pos : 0 < k
  halfFullRounds_pos : 0 < halfFullRounds
  nPartial_pos : 0 < nPartial
  externalInitConstants : Vector (Vector ℕ (4 * k)) halfFullRounds
  internalConstants : Vector ℕ nPartial
  externalFinalConstants : Vector (Vector ℕ (4 * k)) halfFullRounds
  internalDiag : Vector ℕ (4 * k)

/-- Poseidon2 power-map S-box `x ↦ x ^ d`. -/
def sbox {p : ℕ} (deg : SboxDegree) (x : ZMod p) : ZMod p :=
  x ^ deg.nat

/-- One output lane `r ∈ Fin 4` of Plonky3's 4×4 MDS matrix `M_4`:
`[[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]`. -/
def mat4Lane {p : ℕ} (x0 x1 x2 x3 : ZMod p) (r : Fin 4) : ZMod p :=
  match r with
  | ⟨0, _⟩ => 2*x0 + 3*x1 + x2 + x3
  | ⟨1, _⟩ => x0 + 2*x1 + 3*x2 + x3
  | ⟨2, _⟩ => x0 + x1 + 2*x2 + 3*x3
  | ⟨3, _⟩ => 3*x0 + x1 + x2 + 2*x3

/-- Apply `M_4` independently to each consecutive 4-element chunk of the state. -/
def applyMat4 {p k : ℕ} (state : Vector (ZMod p) (4 * k)) : Vector (ZMod p) (4 * k) :=
  Vector.ofFn fun i =>
    let base := (i.val / 4) * 4
    mat4Lane
      (state[base]'(by omega))
      (state[base + 1]'(by omega))
      (state[base + 2]'(by omega))
      (state[base + 3]'(by omega))
      ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Sum of lane `r ∈ Fin 4` across all `k` 4-element chunks. -/
def laneSum {p k : ℕ} (state : Vector (ZMod p) (4 * k)) (r : Fin 4) : ZMod p :=
  Fin.foldl k (fun acc c => acc + state[4 * c.val + r.val]'(by omega)) 0

/-- Poseidon2 external linear layer `M_E` for width `4 * k`:
apply `M_4` to each 4-element chunk, then add the per-lane chunk sum to each lane. -/
def externalLinear {p k : ℕ} (state : Vector (ZMod p) (4 * k)) : Vector (ZMod p) (4 * k) :=
  let s := applyMat4 state
  let sums : Vector (ZMod p) 4 := Vector.ofFn (laneSum s)
  Vector.ofFn fun i => s[i.val] + sums[i.val % 4]'(Nat.mod_lt _ (by decide))

/-- Sum of all elements in a state vector. -/
def stateSum {p t : ℕ} (state : Vector (ZMod p) t) : ZMod p :=
  Fin.foldl t (fun acc j => acc + state[j.val]) 0

/-- Poseidon2 internal linear layer `M_I = 1_{t×t} + Diag(diag)`:
`out[i] = diag[i] * state[i] + ∑ state`. -/
def internalLinear {p t : ℕ} (diag : Vector ℕ t) (state : Vector (ZMod p) t) :
    Vector (ZMod p) t :=
  let s := stateSum state
  Vector.ofFn fun i => (diag[i.val] : ZMod p) * state[i.val] + s

/-- Add full-width round constants to a state vector. -/
def addRoundConstants {p t : ℕ} (rc : Vector ℕ t) (state : Vector (ZMod p) t) :
    Vector (ZMod p) t :=
  Vector.ofFn fun i => state[i.val] + (rc[i.val] : ZMod p)

/-- One external (full) round: add round constants, apply S-box to all lanes, apply `M_E`. -/
def externalRound {p k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k))
    (state : Vector (ZMod p) (4 * k)) : Vector (ZMod p) (4 * k) :=
  externalLinear ((addRoundConstants rc state).map (sbox deg))

/-- One internal (partial) round: add round constant and apply S-box to lane 0 only, then apply `M_I`. -/
def internalRound {p k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ)
    (hk : 0 < k) (state : Vector (ZMod p) (4 * k)) : Vector (ZMod p) (4 * k) :=
  let sboxed : Vector (ZMod p) (4 * k) := Vector.ofFn fun i =>
    if i.val = 0 then sbox deg (state[0]'(by omega) + (rc : ZMod p))
    else state[i.val]
  internalLinear diag sboxed

/-- Apply a sequence of external (full) rounds. -/
def externalRounds {p k nRounds : ℕ} (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds) (state : Vector (ZMod p) (4 * k)) :
    Vector (ZMod p) (4 * k) :=
  Fin.foldl nRounds (fun s r => externalRound deg rcs[r.val] s) state

/-- Apply a sequence of internal (partial) rounds. -/
def internalRounds {p k nRounds : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k))
    (rcs : Vector ℕ nRounds) (hk : 0 < k) (state : Vector (ZMod p) (4 * k)) :
    Vector (ZMod p) (4 * k) :=
  Fin.foldl nRounds (fun s r => internalRound deg diag rcs[r.val] hk s) state

/-- Full Poseidon2 permutation over `ZMod p` of width `4 * k`:
initial `M_E`, `halfFullRounds` external rounds, `nPartial` internal rounds,
and `halfFullRounds` terminal external rounds. -/
def permutation {p k : ℕ} (params : Params p k) (state : Vector (ZMod p) (4 * k)) :
    Vector (ZMod p) (4 * k) :=
  let state := externalLinear state
  let state := externalRounds params.deg params.externalInitConstants state
  let state := internalRounds params.deg params.internalDiag params.internalConstants
    params.blocks_pos state
  externalRounds params.deg params.externalFinalConstants state

end Specs.Poseidon2
