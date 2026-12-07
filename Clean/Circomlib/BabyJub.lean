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
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/babyjub.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## BabyCheck (`babyjub.circom`) -/

namespace BabyCheck

def main (c : CurveParams (F p)) (input : Var fieldPair (F p)) : Circuit (F p) Unit := do
  let x2 <== input.1 * input.1
  let y2 <== input.2 * input.2
  Expression.const c.a * x2 + y2 === 1 + Expression.const c.d * x2 * y2

def Spec (c : CurveParams (F p)) (P : F p × F p) : Prop :=
  c.onCurve P

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) fieldPair unit (main c) := by
  elaborate_circuit

theorem soundness (c : CurveParams (F p)) :
    FormalAssertion.Soundness (F p) (main c) (fun _ => True) (Spec c) := by
  circuit_proof_start [CurveParams.onCurve]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  obtain ⟨hx2, hy2, heq⟩ := h_holds
  rw [hx_in] at hx2
  rw [hy_in] at hy2
  rw [hx2, hy2] at heq
  linear_combination heq

theorem completeness (c : CurveParams (F p)) :
    FormalAssertion.Completeness (F p) (main c) (fun _ => True) (Spec c) := by
  circuit_proof_start [CurveParams.onCurve]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  obtain ⟨hx2, hy2⟩ := h_env
  refine ⟨hx2, hy2, ?_⟩
  rw [hx2, hy2, hx_in, hy_in]
  linear_combination h_spec

def circuit (c : CurveParams (F p)) : FormalAssertion (F p) fieldPair where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c

/-- BN254 BabyJubjub curve membership assertion (`a = 168700`, `d = 168696`). -/
def circuitBN254 : FormalAssertion (F pBN254) fieldPair :=
  circuit babyJubjub.toCurveParams

/-- BLS12-381 Jubjub curve membership assertion (`a = -1`, `d = -10240/10241`). -/
def circuitBLS12_381 : FormalAssertion (F pBLS12_381) fieldPair :=
  circuit jubjub.toCurveParams

end BabyCheck

/-! ## BabyAdd (`babyjub.circom`) -/

namespace BabyAdd

structure Inputs (F : Type) where
  x1 : F
  y1 : F
  x2 : F
  y2 : F
deriving ProvableStruct

def main (c : CurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var fieldPair (F p)) := do
  let beta <== input.x1 * input.y2
  let gamma <== input.y1 * input.x2
  let delta <== (-(Expression.const c.a * input.x1) + input.y1) * (input.x2 + input.y2)
  let tau <== beta * gamma
  let xout ← witness ((.expr beta + .expr gamma) * (1 + .const c.d * .expr tau)⁻¹)
  (1 + Expression.const c.d * tau) * xout === beta + gamma
  let yout ← witness ((.expr delta + .const c.a * .expr beta - .expr gamma) *
    (1 - .const c.d * .expr tau)⁻¹)
  (1 - Expression.const c.d * tau) * yout === delta + Expression.const c.a * beta - gamma
  return (xout, yout)

def Assumptions (c : CurveParams (F p)) (input : Inputs (F p)) : Prop :=
  1 + c.d * input.x1 * input.x2 * input.y1 * input.y2 ≠ 0 ∧
  1 - c.d * input.x1 * input.x2 * input.y1 * input.y2 ≠ 0

def Spec (c : CurveParams (F p)) (input : Inputs (F p)) (output : F p × F p) : Prop :=
  output = c.edAdd (input.x1, input.y1) (input.x2, input.y2)

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs fieldPair (main c) := by
  elaborate_circuit

theorem soundness (c : CurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [CurveParams.edAdd]
  obtain ⟨hden_p, hden_m⟩ := h_assumptions
  obtain ⟨hbeta, hgamma, hdelta, htau, hxout, hyout⟩ := h_holds
  have htau_eq : env.get (i₀ + 3) = input_x1 * input_x2 * input_y1 * input_y2 := by
    rw [htau, hbeta, hgamma]; ring
  have h1p : 1 + c.d * env.get (i₀ + 3) = 1 + c.d * input_x1 * input_x2 * input_y1 * input_y2 := by
    rw [htau_eq]; ring
  have h1m : 1 - c.d * env.get (i₀ + 3) = 1 - c.d * input_x1 * input_x2 * input_y1 * input_y2 := by
    rw [htau_eq]; ring
  have hxnum : env.get i₀ + env.get (i₀ + 1) = input_x1 * input_y2 + input_y1 * input_x2 := by
    rw [hbeta, hgamma]
  have hynum : env.get (i₀ + 2) + c.a * env.get i₀ - env.get (i₀ + 1) =
      input_y1 * input_y2 - c.a * input_x1 * input_x2 := by
    rw [hdelta, hbeta, hgamma]; ring
  simp only [Prod.mk.injEq]
  constructor
  · rw [eq_div_iff hden_p]
    rw [h1p, hxnum] at hxout
    linear_combination hxout
  · rw [eq_div_iff hden_m]
    rw [h1m, hynum] at hyout
    linear_combination hyout

theorem completeness (c : CurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start
  obtain ⟨hden_p, hden_m⟩ := h_assumptions
  obtain ⟨hbeta, hgamma, hdelta, htau, hxout, hyout⟩ := h_env
  have htau_eq : env.get (i₀ + 3) = input_x1 * input_x2 * input_y1 * input_y2 := by
    rw [htau, hbeta, hgamma]; ring
  have h1p : 1 + c.d * env.get (i₀ + 3) ≠ 0 := by
    rw [htau_eq]; convert hden_p using 1; ring
  have h1m : 1 - c.d * env.get (i₀ + 3) ≠ 0 := by
    rw [htau_eq]; convert hden_m using 1; ring
  refine ⟨hbeta, hgamma, hdelta, htau, ?_, ?_⟩
  · rw [hxout]
    field_simp [h1p]
  · rw [hyout]
    field_simp [h1m]

def circuit (c : CurveParams (F p)) : FormalCircuit (F p) Inputs fieldPair where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c

/-- Complete-curve version of `BabyAdd`: assumes only curve membership of both inputs
(non-vanishing denominators follow automatically from completeness). -/
def circuitComplete (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Inputs fieldPair where
  main := main c.toCurveParams
  elaborated := elaborated c.toCurveParams
  Assumptions input := c.onCurve (input.x1, input.y1) ∧ c.onCurve (input.x2, input.y2)
  Spec input output :=
    output = c.edAdd (input.x1, input.y1) (input.x2, input.y2) ∧ c.onCurve output
  soundness := by
    intro i₀ env input_var input h_input h_assump h_holds
    have hden := c.edAdd_denoms_ne_zero h_assump.1 h_assump.2
    obtain ⟨hspec, hreq⟩ := soundness c.toCurveParams i₀ env input_var input h_input hden h_holds
    refine ⟨⟨hspec, ?_⟩, hreq⟩
    rw [hspec]
    exact c.edAdd_onCurve h_assump.1 h_assump.2
  completeness := by
    intro i₀ env input_var h_env input h_input h_assump
    have hden := c.edAdd_denoms_ne_zero h_assump.1 h_assump.2
    exact completeness c.toCurveParams i₀ env input_var h_env input h_input hden

/-- BN254 BabyJubjub addition circuit (`a = 168700`, `d = 168696`). -/
def circuitBN254 : FormalCircuit (F pBN254) Inputs fieldPair :=
  circuitComplete babyJubjub

/-- BLS12-381 Jubjub addition circuit (`a = -1`, `d = -10240/10241`). -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) Inputs fieldPair :=
  circuitComplete jubjub

end BabyAdd

/-! ## BabyDbl (`babyjub.circom`) -/

namespace BabyDbl

def main (c : CurveParams (F p)) (input : Var fieldPair (F p)) :
    Circuit (F p) (Var fieldPair (F p)) :=
  BabyAdd.circuit c { x1 := input.1, y1 := input.2, x2 := input.1, y2 := input.2 }

def Assumptions (c : CurveParams (F p)) (P : F p × F p) : Prop :=
  1 + c.d * P.1 * P.1 * P.2 * P.2 ≠ 0 ∧ 1 - c.d * P.1 * P.1 * P.2 * P.2 ≠ 0

def Spec (c : CurveParams (F p)) (P output : F p × F p) : Prop :=
  output = c.edDbl P

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) fieldPair fieldPair (main c) := by
  elaborate_circuit

theorem soundness (c : CurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec, CurveParams.edDbl]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  rw [hx_in, hy_in] at h_holds
  exact h_holds h_assumptions

theorem completeness (c : CurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [BabyAdd.circuit, BabyAdd.Assumptions]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  rw [hx_in, hy_in]
  exact h_assumptions

def circuit (c : CurveParams (F p)) : FormalCircuit (F p) fieldPair fieldPair where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by computable_witnesses [BabyAdd.circuit]

/-- Complete-curve version of `BabyDbl`: assumes only curve membership of the input point. -/
def circuitComplete (c : CompleteCurveParams (F p)) :
    FormalCircuit (F p) fieldPair fieldPair where
  main := main c.toCurveParams
  elaborated := elaborated c.toCurveParams
  Assumptions P := c.onCurve P
  Spec P output := output = c.edDbl P ∧ c.onCurve output
  soundness := by
    intro i₀ env input_var input h_input h_assump h_holds
    have hden := c.edAdd_denoms_ne_zero h_assump h_assump
    obtain ⟨hspec, hreq⟩ := soundness c.toCurveParams i₀ env input_var input h_input hden h_holds
    refine ⟨⟨hspec, ?_⟩, hreq⟩
    rw [hspec]
    exact c.edAdd_onCurve h_assump h_assump
  completeness := by
    intro i₀ env input_var h_env input h_input h_assump
    have hden := c.edAdd_denoms_ne_zero h_assump h_assump
    exact completeness c.toCurveParams i₀ env input_var h_env input h_input hden
  computableWitnesses := by computable_witnesses [BabyAdd.circuit]

/-- BN254 BabyJubjub doubling circuit (`a = 168700`, `d = 168696`). -/
def circuitBN254 : FormalCircuit (F pBN254) fieldPair fieldPair :=
  circuitComplete babyJubjub

/-- BLS12-381 Jubjub doubling circuit (`a = -1`, `d = -10240/10241`). -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) fieldPair fieldPair :=
  circuitComplete jubjub

end BabyDbl

end Circomlib
