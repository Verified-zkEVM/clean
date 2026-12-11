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

/-- Affine Twisted Edwards point `(x, y)` in a circuit. -/
abbrev Point := fieldPair

/-! ## BabyCheck (`babyjub.circom`) -/

namespace BabyCheck

def main (c : CurveParams (F p)) (input : Var Point (F p)) : Circuit (F p) Unit := do
  let x2 <== input.1 * input.1
  let y2 <== input.2 * input.2
  Expression.const c.a * x2 + y2 === 1 + Expression.const c.d * x2 * y2

def Spec (c : CurveParams (F p)) (P : Point (F p)) : Prop :=
  c.onCurve P

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) Point unit (main c) := by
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

def circuit (c : CurveParams (F p)) : FormalAssertion (F p) Point where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c

/-- BN254 BabyJubjub curve membership assertion (`a = 168700`, `d = 168696`). -/
def circuitBN254 : FormalAssertion (F pBN254) Point :=
  circuit babyJubjub.toCurveParams

/-- BLS12-381 Jubjub curve membership assertion (`a = -1`, `d = -10240/10241`). -/
def circuitBLS12_381 : FormalAssertion (F pBLS12_381) Point :=
  circuit jubjub.toCurveParams

end BabyCheck

/-! ## BabyAdd (`babyjub.circom`) -/

namespace BabyAdd

structure Inputs (F : Type) where
  p1 : Point F
  p2 : Point F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var Point (F p)) := do
  let (x1, y1) := input.p1
  let (x2, y2) := input.p2
  let beta <== x1 * y2
  let gamma <== y1 * x2
  let delta <== (-(Expression.const c.a * x1) + y1) * (x2 + y2)
  let tau <== beta * gamma
  let xout ← witness ((.expr beta + .expr gamma) * (1 + .const c.d * .expr tau)⁻¹)
  (1 + Expression.const c.d * tau) * xout === beta + gamma
  let yout ← witness ((.expr delta + .const c.a * .expr beta - .expr gamma) *
    (1 - .const c.d * .expr tau)⁻¹)
  (1 - Expression.const c.d * tau) * yout === delta + Expression.const c.a * beta - gamma
  return (xout, yout)

def Assumptions (c : CompleteCurveParams (F p)) (input : Inputs (F p)) : Prop :=
  c.onCurve input.p1 ∧ c.onCurve input.p2

def Spec (c : CompleteCurveParams (F p)) (input : Inputs (F p)) (output : Point (F p)) : Prop :=
  output = c.edAdd input.p1 input.p2 ∧ c.onCurve output

/-- Equivalence between `BabyAdd.Spec` and group addition on `TEPoint c`. -/
lemma Spec_iff_tePoint {c : CompleteCurveParams (F p)} {input : Inputs (F p)}
    (h1 : c.onCurve input.p1) (h2 : c.onCurve input.p2) {output : Point (F p)} :
    Spec c input output ↔
      ∃ hOut : c.onCurve output,
        (⟨output.1, output.2, hOut⟩ : TEPoint c) =
          ⟨input.p1.1, input.p1.2, h1⟩ + ⟨input.p2.1, input.p2.2, h2⟩ := by
  constructor
  · rintro ⟨heq, hOut⟩
    exact ⟨hOut, TEPoint.ext_pair heq⟩
  · rintro ⟨hOut, hte⟩
    exact ⟨congrArg TEPoint.toPair hte, hOut⟩

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs Point (main c) := by
  elaborate_circuit

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [CurveParams.edAdd]
  rcases input_p1 with ⟨x1, y1⟩
  rcases input_p2 with ⟨x2, y2⟩
  obtain ⟨hp1, hp2⟩ := h_input
  obtain ⟨hx1, hy1⟩ := Prod.mk.inj hp1
  obtain ⟨hx2, hy2⟩ := Prod.mk.inj hp2
  obtain ⟨h1, h2⟩ := h_assumptions
  obtain ⟨hden_p, hden_m⟩ := c.edAdd_denoms_ne_zero h1 h2
  obtain ⟨hbeta, hgamma, hdelta, htau, hxout, hyout⟩ := h_holds
  simp only [hx1, hy1, hx2, hy2] at hbeta hgamma hdelta ⊢
  have htau_eq : env.get (i₀ + 3) = x1 * x2 * y1 * y2 := by
    rw [htau, hbeta, hgamma]; ring
  have h1p : 1 + c.d * env.get (i₀ + 3) = 1 + c.d * x1 * x2 * y1 * y2 := by
    rw [htau_eq]; ring
  have h1m : 1 - c.d * env.get (i₀ + 3) = 1 - c.d * x1 * x2 * y1 * y2 := by
    rw [htau_eq]; ring
  have hxnum : env.get i₀ + env.get (i₀ + 1) = x1 * y2 + y1 * x2 := by
    rw [hbeta, hgamma]
  have hynum : env.get (i₀ + 2) + c.a * env.get i₀ - env.get (i₀ + 1) =
      y1 * y2 - c.a * x1 * x2 := by
    rw [hdelta, hbeta, hgamma]; ring
  have heq : (env.get (i₀ + 4), env.get (i₀ + 5)) = c.edAdd (x1, y1) (x2, y2) := by
    simp only [CurveParams.edAdd, Prod.mk.injEq]
    constructor
    · rw [eq_div_iff hden_p]
      rw [h1p, hxnum] at hxout
      linear_combination hxout
    · rw [eq_div_iff hden_m]
      rw [h1m, hynum] at hyout
      linear_combination hyout
  refine ⟨heq, ?_⟩
  rw [heq]
  exact c.edAdd_onCurve h1 h2

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start
  rcases input_p1 with ⟨x1, y1⟩
  rcases input_p2 with ⟨x2, y2⟩
  obtain ⟨hp1, hp2⟩ := h_input
  obtain ⟨hx1, hy1⟩ := Prod.mk.inj hp1
  obtain ⟨hx2, hy2⟩ := Prod.mk.inj hp2
  obtain ⟨h1, h2⟩ := h_assumptions
  obtain ⟨hden_p, hden_m⟩ := c.edAdd_denoms_ne_zero h1 h2
  obtain ⟨hbeta, hgamma, hdelta, htau, hxout, hyout⟩ := h_env
  simp only [hx1, hy1, hx2, hy2] at hbeta hgamma hdelta ⊢
  have htau_eq : env.get (i₀ + 3) = x1 * x2 * y1 * y2 := by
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

/-- Complete-curve Twisted Edwards point addition circuit (`babyjub.circom`). -/
def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Inputs Point where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c

/-- BN254 BabyJubjub addition circuit (`a = 168700`, `d = 168696`). -/
def circuitBN254 : FormalCircuit (F pBN254) Inputs Point :=
  circuit babyJubjub

/-- BLS12-381 Jubjub addition circuit (`a = -1`, `d = -10240/10241`). -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) Inputs Point :=
  circuit jubjub

end BabyAdd

/-! ## BabyDbl (`babyjub.circom`) -/

namespace BabyDbl

def main (c : CompleteCurveParams (F p)) (input : Var Point (F p)) :
    Circuit (F p) (Var Point (F p)) :=
  BabyAdd.circuit c { p1 := input, p2 := input }

def Assumptions (c : CompleteCurveParams (F p)) (P : Point (F p)) : Prop :=
  c.onCurve P

def Spec (c : CompleteCurveParams (F p)) (P output : Point (F p)) : Prop :=
  output = c.edDbl P ∧ c.onCurve output

/-- Equivalence between `BabyDbl.Spec` and doubling `2 • P` on `TEPoint c`. -/
lemma Spec_iff_tePoint {c : CompleteCurveParams (F p)} {P : Point (F p)}
    (hP : c.onCurve P) {output : Point (F p)} :
    Spec c P output ↔
      ∃ hOut : c.onCurve output,
        (⟨output.1, output.2, hOut⟩ : TEPoint c) = 2 • (⟨P.1, P.2, hP⟩ : TEPoint c) := by
  constructor
  · rintro ⟨heq, hOut⟩
    exact ⟨hOut, TEPoint.ext_pair (by rw [TEPoint.toPair_two_nsmul]; exact heq)⟩
  · rintro ⟨hOut, hte⟩
    have h := congrArg TEPoint.toPair hte
    rw [TEPoint.toPair_two_nsmul] at h
    exact ⟨h, hOut⟩

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) Point Point (main c) := by
  elaborate_circuit

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec, CurveParams.edDbl]
  exact h_holds h_assumptions

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [BabyAdd.circuit, BabyAdd.Assumptions]
  exact h_assumptions

/-- Complete-curve Twisted Edwards point doubling circuit (`babyjub.circom`). -/
def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Point Point where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by computable_witnesses [BabyAdd.circuit]

/-- BN254 BabyJubjub doubling circuit (`a = 168700`, `d = 168696`). -/
def circuitBN254 : FormalCircuit (F pBN254) Point Point :=
  circuit babyJubjub

/-- BLS12-381 Jubjub doubling circuit (`a = -1`, `d = -10240/10241`). -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) Point Point :=
  circuit jubjub

end BabyDbl

end Circomlib
