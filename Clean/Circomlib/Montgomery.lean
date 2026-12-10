module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Specs.TwistedEdwards
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Clean
open Specs.TwistedEdwards

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/montgomery.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## Edwards2Montgomery (`montgomery.circom`) -/

namespace Edwards2Montgomery

def main (input : Var fieldPair (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let u ← witness ((1 + .expr input.2) * (1 - .expr input.2)⁻¹)
  let v ← witness (.expr u * (.expr input.1)⁻¹)
  u * (1 - input.2) === 1 + input.2
  v * input.1 === u
  return (u, v)

def Assumptions (P : F p × F p) : Prop :=
  P.1 ≠ 0 ∧ 1 - P.2 ≠ 0

def Spec (P output : F p × F p) : Prop :=
  output = edwards2Montgomery P

instance elaborated : ElaboratedCircuit (F p) fieldPair fieldPair main := by
  elaborate_circuit

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [edwards2Montgomery]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  simp only [hx_in, hy_in] at h_holds
  obtain ⟨hx, hy⟩ := h_assumptions
  obtain ⟨hu, hv⟩ := h_holds
  have hu_eq : env.get i₀ = (1 + y) / (1 - y) := by
    rw [eq_div_iff hy]
    exact hu
  have hv_eq : env.get (i₀ + 1) = (1 + y) / (1 - y) / x := by
    rw [eq_div_iff hx, ← hu_eq]
    exact hv
  exact Prod.ext hu_eq hv_eq

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  simp only [hx_in, hy_in] at h_env ⊢
  obtain ⟨hx, hy⟩ := h_assumptions
  obtain ⟨hu, hv⟩ := h_env
  constructor
  · rw [hu]; field_simp [hy]
  · rw [hv]; field_simp [hx]

def circuit : FormalCircuit (F p) fieldPair fieldPair where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness

end Edwards2Montgomery

/-! ## Montgomery2Edwards (`montgomery.circom`) -/

namespace Montgomery2Edwards

def main (input : Var fieldPair (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let x ← witness (.expr input.1 * (.expr input.2)⁻¹)
  let y ← witness ((.expr input.1 - 1) * (.expr input.1 + 1)⁻¹)
  x * input.2 === input.1
  y * (input.1 + 1) === input.1 - 1
  return (x, y)

def Assumptions (P : F p × F p) : Prop :=
  P.2 ≠ 0 ∧ P.1 + 1 ≠ 0

def Spec (P output : F p × F p) : Prop :=
  output = montgomery2Edwards P

instance elaborated : ElaboratedCircuit (F p) fieldPair fieldPair main := by
  elaborate_circuit

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start [montgomery2Edwards]
  rcases input with ⟨u, v⟩
  obtain ⟨hu_in, hv_in⟩ := Prod.mk.inj h_input
  simp only [hu_in, hv_in] at h_holds
  obtain ⟨hv, hu⟩ := h_assumptions
  obtain ⟨hx, hy⟩ := h_holds
  exact Prod.ext ((eq_div_iff hv).mpr hx) ((eq_div_iff hu).mpr hy)

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start
  rcases input with ⟨u, v⟩
  obtain ⟨hu_in, hv_in⟩ := Prod.mk.inj h_input
  simp only [hu_in, hv_in] at h_env ⊢
  obtain ⟨hv, hu⟩ := h_assumptions
  obtain ⟨hx, hy⟩ := h_env
  constructor
  · rw [hx]; field_simp [hv]
  · rw [hy]; field_simp [hu]

def circuit : FormalCircuit (F p) fieldPair fieldPair where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness

end Montgomery2Edwards

/-! ## MontgomeryAdd (`montgomery.circom`) -/

namespace MontgomeryAdd

structure Inputs (F : Type) where
  x1 : F
  y1 : F
  x2 : F
  y2 : F
deriving ProvableStruct

def main (c : CurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var fieldPair (F p)) := do
  let A := Expression.const c.montA
  let B := Expression.const c.montB
  let lam ← witness ((.expr input.y2 - .expr input.y1) *
    (.expr input.x2 - .expr input.x1)⁻¹)
  lam * (input.x2 - input.x1) === input.y2 - input.y1
  let x3 <== B * lam * lam - A - input.x1 - input.x2
  let y3 <== lam * (input.x1 - x3) - input.y1
  return (x3, y3)

def Assumptions (input : Inputs (F p)) : Prop :=
  input.x2 - input.x1 ≠ 0

def Spec (c : CurveParams (F p)) (input : Inputs (F p)) (output : F p × F p) : Prop :=
  output = c.montAdd (input.x1, input.y1) (input.x2, input.y2)

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs fieldPair (main c) := by
  elaborate_circuit

theorem soundness (c : CurveParams (F p)) :
    Soundness (F p) (main c) Assumptions (Spec c) := by
  circuit_proof_start [CurveParams.montAdd]
  obtain ⟨hlam, hx3, hy3⟩ := h_holds
  have hlam_eq : env.get i₀ = (input_y2 - input_y1) / (input_x2 - input_x1) :=
    (eq_div_iff h_assumptions).mpr hlam
  have hx3_eq : env.get (i₀ + 1) =
      c.montB * ((input_y2 - input_y1) / (input_x2 - input_x1)) ^ 2 -
        c.montA - input_x1 - input_x2 := by
    rw [hx3, hlam_eq]; ring
  have hy3_eq : env.get (i₀ + 2) =
      ((input_y2 - input_y1) / (input_x2 - input_x1)) *
        (input_x1 - (c.montB * ((input_y2 - input_y1) / (input_x2 - input_x1)) ^ 2 -
          c.montA - input_x1 - input_x2)) - input_y1 := by
    rw [hy3, hlam_eq, hx3_eq]
  exact Prod.ext hx3_eq hy3_eq

theorem completeness (c : CurveParams (F p)) :
    Completeness (F p) (main c) Assumptions := by
  circuit_proof_start
  obtain ⟨hlam, hx3, hy3⟩ := h_env
  refine ⟨?_, hx3, hy3⟩
  rw [hlam]
  field_simp [h_assumptions]

def circuit (c : CurveParams (F p)) : FormalCircuit (F p) Inputs fieldPair where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c

/-- BN254 BabyJubjub Montgomery addition circuit. -/
def circuitBN254 : FormalCircuit (F pBN254) Inputs fieldPair :=
  circuit babyJubjub.toCurveParams

/-- BLS12-381 Jubjub Montgomery addition circuit. -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) Inputs fieldPair :=
  circuit jubjub.toCurveParams

end MontgomeryAdd

/-! ## MontgomeryDouble (`montgomery.circom`) -/

namespace MontgomeryDouble

def main (c : CurveParams (F p)) (input : Var fieldPair (F p)) :
    Circuit (F p) (Var fieldPair (F p)) := do
  let A := Expression.const c.montA
  let B := Expression.const c.montB
  let x1_2 <== input.1 * input.1
  let lam ← witness
    ((3 * .expr x1_2 + 2 * .const c.montA * .expr input.1 + 1) *
      (2 * .const c.montB * .expr input.2)⁻¹)
  lam * (2 * B * input.2) === 3 * x1_2 + 2 * A * input.1 + 1
  let x3 <== B * lam * lam - A - 2 * input.1
  let y3 <== lam * (input.1 - x3) - input.2
  return (x3, y3)

def Assumptions (c : CurveParams (F p)) (P : F p × F p) : Prop :=
  2 * c.montB * P.2 ≠ 0

def Spec (c : CurveParams (F p)) (P output : F p × F p) : Prop :=
  output = c.montDouble P

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) fieldPair fieldPair (main c) := by
  elaborate_circuit

theorem soundness (c : CurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [CurveParams.montDouble]
  rcases input with ⟨x1, y1⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  simp only [hx_in, hy_in] at h_holds
  obtain ⟨hx12, hlam, hx3, hy3⟩ := h_holds
  have hlam_eq : env.get (i₀ + 1) =
      (3 * x1 ^ 2 + 2 * c.montA * x1 + 1) / (2 * c.montB * y1) := by
    rw [eq_div_iff h_assumptions]
    rw [hx12] at hlam
    linear_combination hlam
  have hx3_eq : env.get (i₀ + 2) =
      c.montB * ((3 * x1 ^ 2 + 2 * c.montA * x1 + 1) / (2 * c.montB * y1)) ^ 2 -
        c.montA - 2 * x1 := by
    rw [hx3, hlam_eq]; ring
  have hy3_eq : env.get (i₀ + 3) =
      ((3 * x1 ^ 2 + 2 * c.montA * x1 + 1) / (2 * c.montB * y1)) *
        (x1 - (c.montB * ((3 * x1 ^ 2 + 2 * c.montA * x1 + 1) / (2 * c.montB * y1)) ^ 2 -
          c.montA - 2 * x1)) - y1 := by
    rw [hy3, hlam_eq, hx3_eq]
  exact Prod.ext hx3_eq hy3_eq

theorem completeness (c : CurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start
  rcases input with ⟨x1, y1⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  simp only [hx_in, hy_in] at h_env ⊢
  obtain ⟨hx12, hlam, hx3, hy3⟩ := h_env
  dsimp only at h_assumptions
  refine ⟨hx12, ?_, hx3, hy3⟩
  rw [hlam, mul_assoc, inv_mul_cancel₀ h_assumptions, mul_one]

def circuit (c : CurveParams (F p)) : FormalCircuit (F p) fieldPair fieldPair where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c

/-- BN254 BabyJubjub Montgomery doubling circuit. -/
def circuitBN254 : FormalCircuit (F pBN254) fieldPair fieldPair :=
  circuit babyJubjub.toCurveParams

/-- BLS12-381 Jubjub Montgomery doubling circuit. -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) fieldPair fieldPair :=
  circuit jubjub.toCurveParams

end MontgomeryDouble

end Circomlib
