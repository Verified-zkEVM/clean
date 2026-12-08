module

public import Batteries.Data.Fin.Fold
public import Clean.Circuit
public import Clean.Specs.Poseidon2
public import Clean.Utils.Tactics.CircuitProofStart

open Clean

@[expose] public section

namespace Gadgets.Poseidon2

open Specs.Poseidon2 (mat4Lane applyMat4 laneSum externalLinear stateSum internalLinear)

variable {p : ℕ} [Fact p.Prime]

namespace ExternalLinear

/-- Circuit expression for one lane `r ∈ Fin 4` of Plonky3's 4×4 MDS matrix `M_4`. -/
def mat4LaneExpr (x0 x1 x2 x3 : Expression (F p)) (r : Fin 4) : Expression (F p) :=
  match r with
  | ⟨0, _⟩ => Expression.const (2 : F p) * x0 + Expression.const (3 : F p) * x1 + x2 + x3
  | ⟨1, _⟩ => x0 + Expression.const (2 : F p) * x1 + Expression.const (3 : F p) * x2 + x3
  | ⟨2, _⟩ => x0 + x1 + Expression.const (2 : F p) * x2 + Expression.const (3 : F p) * x3
  | ⟨3, _⟩ => Expression.const (3 : F p) * x0 + x1 + x2 + Expression.const (2 : F p) * x3

theorem eval_mat4LaneExpr (env : Environment (F p)) (x0 x1 x2 x3 : Expression (F p)) (r : Fin 4) :
    Expression.eval env (mat4LaneExpr x0 x1 x2 x3 r) =
      mat4Lane (Expression.eval env x0) (Expression.eval env x1)
        (Expression.eval env x2) (Expression.eval env x3) r := by
  fin_cases r <;> simp only [mat4LaneExpr, mat4Lane, circuit_norm]

/-- Circuit expression for the sum of lane `r ∈ Fin 4` across all `k` 4-element chunks. -/
def laneSumExpr {k : ℕ} (state : Vector (Expression (F p)) (4 * k)) (r : Fin 4) :
    Expression (F p) :=
  Fin.foldl k (fun acc c => acc + state[4 * c.val + r.val]'(by omega)) 0

theorem eval_laneSumExpr {k : ℕ} (env : Environment (F p))
    (state : Vector (Expression (F p)) (4 * k)) (r : Fin 4) :
    Expression.eval env (laneSumExpr state r) =
      laneSum (Vector.map (Expression.eval env) state) r := by
  unfold laneSumExpr laneSum
  rw [eval_foldl]
  · simp only [circuit_norm]
  · intro e c
    simp only [circuit_norm]

private theorem mat4Lane_zero (r : Fin 4) :
    mat4Lane (p := p) 0 0 0 0 r = 0 := by
  fin_cases r <;> simp only [mat4Lane, mul_zero, add_zero]

private theorem mat4Lane_add (a0 a1 a2 a3 b0 b1 b2 b3 : F p) (r : Fin 4) :
    mat4Lane (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) r =
      mat4Lane a0 a1 a2 a3 r + mat4Lane b0 b1 b2 b3 r := by
  fin_cases r <;> simp only [mat4Lane] <;> ring

private theorem laneSum_applyMat4_eq_mat4Lane {k : ℕ} (state : Vector (F p) (4 * k)) (r : Fin 4) :
    laneSum (applyMat4 state) r =
      mat4Lane (laneSum state 0) (laneSum state 1) (laneSum state 2) (laneSum state 3) r := by
  unfold laneSum
  suffices ∀ (m : ℕ) (hm : m ≤ k),
      Fin.foldl m (fun acc c => acc + (applyMat4 state)[4 * c.val + r.val]'(by omega)) 0 =
        mat4Lane
          (Fin.foldl m (fun acc c => acc + state[4 * c.val + 0]'(by omega)) 0)
          (Fin.foldl m (fun acc c => acc + state[4 * c.val + 1]'(by omega)) 0)
          (Fin.foldl m (fun acc c => acc + state[4 * c.val + 2]'(by omega)) 0)
          (Fin.foldl m (fun acc c => acc + state[4 * c.val + 3]'(by omega)) 0) r by
    exact this k (le_refl k)
  intro m hm
  induction m with
  | zero =>
    simp only [Fin.foldl_zero, mat4Lane_zero]
  | succ m ih =>
    simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega), mat4Lane_add]
    congr 1
    simp only [applyMat4, Vector.getElem_ofFn]
    have hmod : (4 * m + r.val) % 4 = r.val := by omega
    have hmul : (4 * m + r.val) / 4 * 4 = 4 * m := by omega
    simp only [hmul, hmod, Nat.add_zero, Fin.eta]

/-- Zero-witness circuit expressions for the Poseidon2 external linear layer `M_E`.
Uses linearity of `M_4` to factor the per-lane chunk sums before applying `M_4`, keeping
only two constant multiplications per output lane and zero extra witness cells. -/
def externalLinearExpr {k : ℕ} (state : Vector (Expression (F p)) (4 * k)) :
    Vector (Expression (F p)) (4 * k) :=
  let sums : Vector (Expression (F p)) 4 := Vector.ofFn (laneSumExpr state)
  Vector.ofFn fun i =>
    let base := (i.val / 4) * 4
    mat4LaneExpr
      (state[base]'(by omega) + sums[0])
      (state[base + 1]'(by omega) + sums[1])
      (state[base + 2]'(by omega) + sums[2])
      (state[base + 3]'(by omega) + sums[3])
      ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

@[circuit_norm, computable_witnesses]
theorem eval_externalLinearExpr {k : ℕ} (env : Environment (F p))
    (state : Var (fields (4 * k)) (F p)) :
    eval env (externalLinearExpr state) = externalLinear (eval env state) := by
  ext i hi
  simp only [externalLinearExpr, externalLinear, Vector.getElem_ofFn,
    eval_mat4LaneExpr, eval_laneSumExpr, circuit_norm]
  rw [mat4Lane_add, laneSum_applyMat4_eq_mat4Lane]
  simp only [applyMat4, Vector.getElem_ofFn]
  rfl

end ExternalLinear

namespace InternalLinear

/-- Circuit expression for the sum of all elements in a state vector. -/
def stateSumExpr {t : ℕ} (state : Vector (Expression (F p)) t) : Expression (F p) :=
  Fin.foldl t (fun acc j => acc + state[j.val]) 0

@[computable_witnesses]
theorem eval_stateSumExpr {t : ℕ} (env : Environment (F p))
    (state : Vector (Expression (F p)) t) :
    Expression.eval env (stateSumExpr state) =
      stateSum (Vector.map (Expression.eval env) state) := by
  unfold stateSumExpr stateSum
  rw [eval_foldl]
  · simp only [circuit_norm]
  · intro e j
    simp only [circuit_norm]

/-- Internal linear layer circuit `M_I = 1_{t×t} + Diag(diag)` witnessing only the
scalar state sum (1 witness cell and 1 linear constraint instead of `t`). -/
def main {t : ℕ} (diag : Vector ℕ t) (input : Vector (Expression (F p)) t) :
    Circuit (F p) (Vector (Expression (F p)) t) := do
  let sum <== stateSumExpr input
  return Vector.ofFn fun i =>
    Expression.const (diag[i.val] : F p) * input[i.val] + sum

def Spec {t : ℕ} (diag : Vector ℕ t) (input output : Vector (F p) t) : Prop :=
  output = internalLinear diag input

instance elaborated {t : ℕ} (diag : Vector ℕ t) :
    ElaboratedCircuit (F p) (fields t) (fields t) (main (p := p) diag) := by
  elaborate_circuit

theorem soundness {t : ℕ} (diag : Vector ℕ t) :
    Soundness (F p) (Input := fields t) (Output := fields t)
      (main diag) (fun _ => True) (Spec diag) := by
  circuit_proof_start
  ext i hi
  simp only [internalLinear, eval_stateSumExpr, h_holds, h_input, circuit_norm]

theorem completeness {t : ℕ} (diag : Vector ℕ t) :
    Completeness (F p) (Input := fields t) (Output := fields t)
      (main diag) (fun _ => True) := by
  circuit_proof_start
  exact h_env

def circuit {t : ℕ} (diag : Vector ℕ t) :
    FormalCircuit (F p) (fields t) (fields t) where
  main := main diag
  elaborated := elaborated diag
  Spec := Spec diag
  soundness := soundness diag
  completeness := completeness diag
  computableWitnesses := by computable_witnesses [eval_stateSumExpr]

end InternalLinear

end Gadgets.Poseidon2
