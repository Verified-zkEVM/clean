module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Specs.TwistedEdwardsOrder
public import Clean.Circomlib.BabyJub
public import Clean.Circomlib.Montgomery
public import Clean.Circomlib.Comparators

@[expose] public section

open Clean
open Utils.Bits
open Specs.TwistedEdwards

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/escalarmulany.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## Multiplexor2 (`escalarmulany.circom`) -/

namespace Multiplexor2

structure Inputs (F : Type) where
  sel : F
  in0X : F
  in0Y : F
  in1X : F
  in1Y : F
deriving ProvableStruct

def main (input : Var Inputs (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let out0 <== (input.in1X - input.in0X) * input.sel + input.in0X
  let out1 <== (input.in1Y - input.in0Y) * input.sel + input.in0Y
  return (out0, out1)

def Assumptions (input : Inputs (F p)) : Prop :=
  IsBool input.sel

def Spec (input : Inputs (F p)) (output : F p × F p) : Prop :=
  output = if input.sel = 0 then (input.in0X, input.in0Y) else (input.in1X, input.in1Y)

instance elaborated : ElaboratedCircuit (F p) Inputs fieldPair main := by
  elaborate_circuit

theorem soundness : Soundness (F p) main Assumptions Spec := by
  circuit_proof_start
  obtain ⟨h0, h1⟩ := h_holds
  rcases h_assumptions with hs | hs
  · simp [hs, h0, h1]
  · simp only [hs, one_ne_zero, ↓reduceIte]
    exact Prod.ext (by rw [h0, hs]; ring) (by rw [h1, hs]; ring)

theorem completeness : Completeness (F p) main Assumptions := by
  circuit_proof_start
  exact h_env

def circuit : FormalCircuit (F p) Inputs fieldPair where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness

end Multiplexor2

/-! ## BitElementMulAny (`escalarmulany.circom`) -/

namespace BitElementMulAny

structure Inputs (F : Type) where
  sel : F
  dblInX : F
  dblInY : F
  addInX : F
  addInY : F
deriving ProvableStruct

structure Outputs (F : Type) where
  dblOutX : F
  dblOutY : F
  addOutX : F
  addOutY : F
deriving ProvableStruct

def main (c : CurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let dblOut ← MontgomeryDouble.circuit c (input.dblInX, input.dblInY)
  let addOut ← MontgomeryAdd.circuit c ⟨dblOut.1, dblOut.2, input.addInX, input.addInY⟩
  let selOut ← Multiplexor2.circuit ⟨input.sel, input.addInX, input.addInY, addOut.1, addOut.2⟩
  return ⟨dblOut.1, dblOut.2, selOut.1, selOut.2⟩

def Assumptions (c : CurveParams (F p)) (input : Inputs (F p)) : Prop :=
  IsBool input.sel ∧
  2 * c.montB * input.dblInY ≠ 0 ∧
  input.addInX - (c.montDouble (input.dblInX, input.dblInY)).1 ≠ 0

def Spec (c : CurveParams (F p)) (input : Inputs (F p)) (output : Outputs (F p)) : Prop :=
  let d := c.montDouble (input.dblInX, input.dblInY)
  (output.dblOutX, output.dblOutY) = d ∧
  (output.addOutX, output.addOutY) =
    if input.sel = 0 then (input.addInX, input.addInY)
    else c.montAdd d (input.addInX, input.addInY)

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs Outputs (main c) := by
  elaborate_circuit_with {
    localLength _ := 9
    output _ i₀ :=
      ⟨var { index := i₀ + 2 }, var { index := i₀ + 3 },
       var { index := i₀ + 7 }, var { index := i₀ + 8 }⟩
  }

theorem soundness (c : CurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec,
    Multiplexor2.circuit, Multiplexor2.Assumptions, Multiplexor2.Spec]
  obtain ⟨hsel, hdbl, hadd⟩ := h_assumptions
  obtain ⟨hDbl, hAdd, hMux⟩ := h_holds
  have hDbl' := hDbl hdbl
  have hDblX : env.get (i₀ + 2) = (c.montDouble (input_dblInX, input_dblInY)).1 :=
    congrArg Prod.fst hDbl'
  have hDblY : env.get (i₀ + 3) = (c.montDouble (input_dblInX, input_dblInY)).2 :=
    congrArg Prod.snd hDbl'
  have hAdd' := hAdd (by rw [hDblX]; exact hadd)
  have hMux' := hMux hsel
  refine ⟨hDbl', ?_⟩
  rw [hMux']
  split_ifs with h0
  · rfl
  · rw [hAdd', hDblX, hDblY]

theorem completeness (c : CurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec,
    Multiplexor2.circuit, Multiplexor2.Assumptions, Multiplexor2.Spec]
  obtain ⟨hsel, hdbl, hadd⟩ := h_assumptions
  obtain ⟨hDbl, _, _⟩ := h_env
  have hDblX : env.get (i₀ + 2) = (c.montDouble (input_dblInX, input_dblInY)).1 :=
    congrArg Prod.fst (hDbl hdbl)
  exact ⟨hdbl, by rw [hDblX]; exact hadd, hsel⟩

def circuit (c : CurveParams (F p)) : FormalCircuit (F p) Inputs Outputs where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [MontgomeryDouble.circuit, MontgomeryAdd.circuit, Multiplexor2.circuit]

end BitElementMulAny

/-! ## SegmentMulAny (`escalarmulany.circom`) -/

namespace SegmentMulAny

structure Inputs (n : ℕ) (F : Type) where
  e : Vector F n
  pX : F
  pY : F
deriving ProvableStruct

structure Outputs (F : Type) where
  outX : F
  outY : F
  dblX : F
  dblY : F
deriving ProvableStruct

/-- Odd scalar accumulated after `k` steps of `SegmentMulAny`: `1 + ∑_{j=1}^{k} e[j] * 2^j`. -/
def accScalar (n : ℕ) (e : Vector (F p) n) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    accScalar n e k +
      if h : k + 1 < n then (if e[k + 1]'h = 0 then 0 else 2 ^ (k + 1)) else 0

private lemma accScalar_bounds (n : ℕ) (e : Vector (F p) n) (k : ℕ) :
    1 ≤ accScalar n e k ∧ accScalar n e k < 2 ^ (k + 1) ∧ accScalar n e k % 2 = 1 := by
  induction k with
  | zero =>
    simp [accScalar]
  | succ k ih =>
    obtain ⟨h1, hlt, hodd⟩ := ih
    simp only [accScalar]
    split_ifs with h1' h2'
    · exact ⟨by omega, by rw [pow_succ]; omega, by omega⟩
    · have heven : 2 ^ (k + 1) % 2 = 0 := by
        rw [pow_succ]; omega
      exact ⟨by omega, by rw [pow_succ]; omega, by omega⟩
    · exact ⟨by omega, by rw [pow_succ]; omega, by omega⟩

private lemma accScalar_eq_one_add_fromBits {n : ℕ} (hn : 2 ≤ n) (e : Vector (F p) n)
    (he : ∀ i (_ : i < n), IsBool e[i]) :
    accScalar n e (n - 1) =
      1 + fromBits (e.map ZMod.val) - (e[0]'(by omega)).val := by
  have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
      Fin.foldl m (fun acc (i : Fin m) => acc + f i.val) 0 = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have hstep : ∀ k (hk : k < n),
      accScalar n e k + (e[0]'(by omega)).val =
        1 + ∑ i ∈ Finset.range (k + 1), (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    intro k hk
    induction k with
    | zero =>
      simp [accScalar, show 0 < n by omega]
    | succ k ih =>
      have hk' : k < n := by omega
      have hih := ih hk'
      rw [Finset.sum_range_succ]
      simp only [accScalar, hk, ↓reduceDIte]
      rcases he (k + 1) hk with h0 | h1
      · simp only [h0, ↓reduceIte, ZMod.val_zero, zero_mul, add_zero]
        omega
      · simp only [h1, one_ne_zero, ↓reduceIte, ZMod.val_one, one_mul]
        omega
  have hfinal := hstep (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at hfinal
  have hfb : fromBits (e.map ZMod.val) =
      ∑ i ∈ Finset.range n, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold n]
    congr 1; funext acc i
    simp [i.isLt]
  rw [← hfb] at hfinal
  have h0_le : (e[0]'(by omega)).val ≤ fromBits (e.map ZMod.val) := by
    rw [hfb]
    have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => (if h : i < n then (e[i]'h).val else 0) * 2 ^ i)
      (fun _ _ => Nat.zero_le _) hmem
    simp only [show 0 < n by omega, ↓reduceDIte, pow_zero, mul_one] at hle
    exact hle
  omega

/- Internal `Circuit.foldlRange` loop of `n - 1` `BitElementMulAny` steps. -/
namespace BitElementLoop

structure Inputs (n : ℕ) (F : Type) where
  e : Vector F n
  initX : F
  initY : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var BitElementMulAny.Outputs (F p)) :=
  haveI : NeZero (n - 1) := ⟨by omega⟩
  Circuit.foldlRange (n - 1)
    (⟨input.initX, input.initY, input.initX, input.initY⟩ : Var BitElementMulAny.Outputs (F p))
    (fun s i => BitElementMulAny.circuit c.toCurveParams
      ⟨input.e[i.val + 1]'(by omega), s.dblOutX, s.dblOutY, s.addOutX, s.addOutY⟩)
    (by intro pair offset; simp only [circuit_norm, BitElementMulAny.circuit])
    ⟨9, by intro pair offset; simp only [circuit_norm, BitElementMulAny.circuit]⟩

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ) (input : Inputs n (F p)) : Prop :=
  (∀ i (_ : i < n), IsBool input.e[i]) ∧
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P (2 ^ (n + 1)) ∧
    (input.initX, input.initY) = edwards2Montgomery P

def Spec (c : CompleteCurveParams (F p)) (n : ℕ) (input : Inputs n (F p))
    (output : BitElementMulAny.Outputs (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P (2 ^ (n + 1)) →
    (input.initX, input.initY) = edwards2Montgomery P →
    (output.dblOutX, output.dblOutY) = edwards2Montgomery (c.edSMul P (2 ^ (n - 1))) ∧
    (output.addOutX, output.addOutY) = edwards2Montgomery (c.edSMul P (accScalar n input.e (n - 1)))

instance elaborated (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    ElaboratedCircuit (F p) (Inputs n) BitElementMulAny.Outputs (main c n hn) := by
  haveI : NeZero (n - 1) := ⟨by omega⟩
  elaborate_circuit_with {
    localLength _ := 9 * (n - 1)
    output _ i₀ :=
      ⟨var { index := i₀ + 9 * (n - 2) + 2 },
       var { index := i₀ + 9 * (n - 2) + 3 },
       var { index := i₀ + 9 * (n - 2) + 7 },
       var { index := i₀ + 9 * (n - 2) + 8 }⟩
  } using by
    simp only [circuit_norm, Nat.sub_sub, Nat.mul_comm]

private lemma bit_step_assumptions (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) {n k : ℕ} (hk : k < n - 1) (hord : c.HasOrderGt P (2 ^ (n + 1)))
    (e : Vector (F p) n) (he : ∀ i (_ : i < n), IsBool e[i]) :
    let d := edwards2Montgomery (c.edSMul P (2 ^ k))
    let a := edwards2Montgomery (c.edSMul P (accScalar n e k))
    BitElementMulAny.Assumptions c.toCurveParams
      ⟨e[k + 1]'(by omega), d.1, d.2, a.1, a.2⟩ ∧
    c.montDouble d = edwards2Montgomery (c.edSMul P (2 ^ (k + 1))) ∧
    (if e[k + 1]'(by omega) = 0 then a else c.montAdd (c.montDouble d) a) =
      edwards2Montgomery (c.edSMul P (accScalar n e (k + 1))) := by
  obtain ⟨ha1, halt, haodd⟩ := accScalar_bounds n e k
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h4_2k : 4 * 2 ^ k ≤ 2 ^ (n + 1) := by
    have hpow : 2 ^ (k + 2) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 4 * 2 ^ k = 2 ^ (k + 2) by rw [pow_add]; ring]
    exact hpow
  have hdbl_m2e := c.edZSMul_m2e_assumptions hP hord (z := (2 ^ k : ℕ)) (by omega) (by simp; omega)
  have hdbl_eq : c.montDouble (edwards2Montgomery (c.edSMul P (2 ^ k))) =
      edwards2Montgomery (c.edSMul P (2 ^ (k + 1))) := by
    have h := c.montDouble_edwards2Montgomery_edSMul hP hord h2k_pos h4_2k
    rwa [show 2 * 2 ^ k = 2 ^ (k + 1) by rw [pow_succ']] at h
  have h2k1_even : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
  have hne : 2 ^ (k + 1) ≠ accScalar n e k := by omega
  have hsum_le : 2 * (2 ^ (k + 1) + accScalar n e k) ≤ 2 ^ (n + 1) := by
    have hpow : 2 ^ (k + 3) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 2 * (2 ^ (k + 1) + accScalar n e k) ≤ 2 ^ (k + 3) := by
      rw [show 2 ^ (k + 3) = 4 * 2 ^ (k + 1) by rw [pow_add]; ring]; omega
    exact le_trans h1 hpow
  have hu_ne := c.edZSMul_mont_u_ne hP hord (a := ((2 ^ (k + 1) : ℕ) : ℤ))
    (b := ((accScalar n e k : ℕ) : ℤ)) (by omega) (by omega) (by omega) (by omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  have hadd_eq := c.montAdd_edwards2Montgomery_edSMul hP hord (Nat.two_pow_pos (k + 1))
    (by omega) hne hsum_le
  refine ⟨⟨he (k + 1) (by omega), hdbl_m2e.2.2, by rw [hdbl_eq]; exact hu_ne⟩, hdbl_eq, ?_⟩
  rw [hdbl_eq, hadd_eq]
  simp only [accScalar, show k + 1 < n by omega, ↓reduceDIte]
  split_ifs with h0
  · simp
  · rw [add_comm]

theorem soundness (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    Soundness (F p) (main c n hn) (Assumptions c n) (Spec c n) := by
  circuit_proof_start [BitElementMulAny.circuit, BitElementMulAny.Assumptions,
    BitElementMulAny.Spec]
  obtain ⟨hbool, _⟩ := h_assumptions
  obtain ⟨h0, hSucc⟩ := h_holds
  simp only [Nat.zero_mod] at h0
  intro P hcurve hord hinit
  let stDbl (k : ℕ) : F p × F p :=
    match k with
    | 0 => (input_initX, input_initY)
    | k + 1 => (env.get (i₀ + k * 9 + 2), env.get (i₀ + k * 9 + 3))
  let stAdd (k : ℕ) : F p × F p :=
    match k with
    | 0 => (input_initX, input_initY)
    | k + 1 => (env.get (i₀ + k * 9 + 7), env.get (i₀ + k * 9 + 8))
  have hinv : ∀ k (_ : k ≤ n - 1),
      stDbl k = edwards2Montgomery (c.edSMul P (2 ^ k)) ∧
      stAdd k = edwards2Montgomery (c.edSMul P (accScalar n input_e k)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [stDbl, stAdd, pow_zero, accScalar, c.edSMul_one]
      exact ⟨hinit, hinit⟩
    | succ k ih =>
      have hk_lt : k < n - 1 := by omega
      obtain ⟨hdbl_ih, hadd_ih⟩ := ih (by omega)
      obtain ⟨hstep_a, hstep_d, hstep_add⟩ := bit_step_assumptions c hcurve hk_lt hord input_e hbool
      cases k with
      | zero =>
        simp only [stDbl, stAdd] at hdbl_ih hadd_ih ⊢
        have hdX := congrArg Prod.fst hdbl_ih; dsimp only at hdX
        have hdY := congrArg Prod.snd hdbl_ih; dsimp only at hdY
        rw [hdX, hdY] at h0
        have hres := h0 hstep_a
        simp only [Nat.zero_mul, add_zero]
        rw [hres.1, hres.2, Prod.mk.eta]
        exact ⟨hstep_d, by
          simp only [accScalar, pow_zero, c.edSMul_one] at hstep_add ⊢
          exact hstep_add⟩
      | succ k' =>
        simp only [stDbl, stAdd] at hdbl_ih hadd_ih ⊢
        have hdX := congrArg Prod.fst hdbl_ih; dsimp only at hdX
        have hdY := congrArg Prod.snd hdbl_ih; dsimp only at hdY
        have haX := congrArg Prod.fst hadd_ih; dsimp only at haX
        have haY := congrArg Prod.snd hadd_ih; dsimp only at haY
        have hsk := hSucc k' hk_lt
        rw [hdX, hdY, haX, haY] at hsk
        have hres := hsk hstep_a
        rw [hres.1, hres.2, Prod.mk.eta, Prod.mk.eta]
        exact ⟨hstep_d, hstep_add⟩
  have hfinal := hinv (n - 1) (le_refl _)
  have hpred : n - 1 = (n - 2) + 1 := by omega
  rw [hpred] at hfinal
  dsimp only [stDbl, stAdd] at hfinal
  rw [← hpred, Nat.mul_comm (n - 2) 9] at hfinal
  exact hfinal

theorem completeness (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    Completeness (F p) (main c n hn) (Assumptions c n) := by
  circuit_proof_start [BitElementMulAny.circuit, BitElementMulAny.Assumptions,
    BitElementMulAny.Spec]
  obtain ⟨hbool, P, hcurve, hord, hinit⟩ := h_assumptions
  obtain ⟨h0, hSucc⟩ := h_env
  simp only [Nat.zero_mod] at h0 ⊢
  let stDbl (k : ℕ) : F p × F p :=
    match k with
    | 0 => (input_initX, input_initY)
    | k + 1 => (env.get (i₀ + k * 9 + 2), env.get (i₀ + k * 9 + 3))
  let stAdd (k : ℕ) : F p × F p :=
    match k with
    | 0 => (input_initX, input_initY)
    | k + 1 => (env.get (i₀ + k * 9 + 7), env.get (i₀ + k * 9 + 8))
  have hinv : ∀ k (_ : k ≤ n - 1),
      stDbl k = edwards2Montgomery (c.edSMul P (2 ^ k)) ∧
      stAdd k = edwards2Montgomery (c.edSMul P (accScalar n input_e k)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [stDbl, stAdd, pow_zero, accScalar, c.edSMul_one]
      exact ⟨hinit, hinit⟩
    | succ k ih =>
      have hk_lt : k < n - 1 := by omega
      obtain ⟨hdbl_ih, hadd_ih⟩ := ih (by omega)
      obtain ⟨hstep_a, hstep_d, hstep_add⟩ := bit_step_assumptions c hcurve hk_lt hord input_e hbool
      cases k with
      | zero =>
        simp only [stDbl, stAdd] at hdbl_ih hadd_ih ⊢
        have hdX := congrArg Prod.fst hdbl_ih; dsimp only at hdX
        have hdY := congrArg Prod.snd hdbl_ih; dsimp only at hdY
        rw [hdX, hdY] at h0
        have hres := h0 hstep_a
        simp only [Nat.zero_mul, add_zero]
        rw [hres.1, hres.2, Prod.mk.eta]
        exact ⟨hstep_d, by
          simp only [accScalar, pow_zero, c.edSMul_one] at hstep_add ⊢
          exact hstep_add⟩
      | succ k' =>
        simp only [stDbl, stAdd] at hdbl_ih hadd_ih ⊢
        have hdX := congrArg Prod.fst hdbl_ih; dsimp only at hdX
        have hdY := congrArg Prod.snd hdbl_ih; dsimp only at hdY
        have haX := congrArg Prod.fst hadd_ih; dsimp only at haX
        have haY := congrArg Prod.snd hadd_ih; dsimp only at haY
        have hsk := hSucc k' hk_lt
        rw [hdX, hdY, haX, haY] at hsk
        have hres := hsk hstep_a
        rw [hres.1, hres.2, Prod.mk.eta, Prod.mk.eta]
        exact ⟨hstep_d, hstep_add⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨hstep_a, _, _⟩ := bit_step_assumptions c hcurve (k := 0) (by omega) hord input_e hbool
    have hiX := congrArg Prod.fst hinit; dsimp only at hiX
    have hiY := congrArg Prod.snd hinit; dsimp only at hiY
    rw [hiX, hiY, Prod.mk.eta]
    simp only [BitElementMulAny.Assumptions, pow_zero, accScalar, c.edSMul_one] at hstep_a
    exact hstep_a
  · intro i hi
    have hi_lt : i + 1 < n - 1 := hi
    obtain ⟨hdbl_i, hadd_i⟩ := hinv (i + 1) (by omega)
    simp only [stDbl, stAdd] at hdbl_i hadd_i
    have hdX := congrArg Prod.fst hdbl_i; dsimp only at hdX
    have hdY := congrArg Prod.snd hdbl_i; dsimp only at hdY
    have haX := congrArg Prod.fst hadd_i; dsimp only at haX
    obtain ⟨hstep_a, _, _⟩ := bit_step_assumptions c hcurve hi_lt hord input_e hbool
    rw [hdX, hdY, haX, Prod.mk.eta]
    exact hstep_a

def circuit (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    FormalCircuit (F p) (Inputs n) BitElementMulAny.Outputs where
  main := main c n hn
  elaborated := elaborated c n hn
  Assumptions := Assumptions c n
  Spec := Spec c n
  soundness := soundness c n hn
  completeness := completeness c n hn
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 9 (show 0 < n - 1 by omega)
    computable_witnesses [BitElementMulAny.circuit, add_one_mul, Nat.sub_one_mul, Nat.mul_comm]

end BitElementLoop

def main (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let e2m ← Edwards2Montgomery.circuit (input.pX, input.pY)
  let state ← BitElementLoop.circuit c n hn ⟨input.e, e2m.1, e2m.2⟩
  let m2e ← Montgomery2Edwards.circuit (state.addOutX, state.addOutY)
  let eadder ← BabyAdd.circuit c ⟨m2e, (-input.pX, input.pY)⟩
  let lastSel ← Multiplexor2.circuit ⟨input.e[0]'(by omega), eadder.1, eadder.2, m2e.1, m2e.2⟩
  return ⟨lastSel.1, lastSel.2, state.dblOutX, state.dblOutY⟩

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ) (input : Inputs n (F p)) : Prop :=
  (∀ i (_ : i < n), IsBool input.e[i]) ∧
  c.onCurve (input.pX, input.pY) ∧
  c.HasOrderGt (input.pX, input.pY) (2 ^ (n + 1))

def Spec (c : CompleteCurveParams (F p)) (n : ℕ) (input : Inputs n (F p))
    (output : Outputs (F p)) : Prop :=
  (output.outX, output.outY) = c.edSMul (input.pX, input.pY) (fromBits (input.e.map ZMod.val)) ∧
  (output.dblX, output.dblY) = edwards2Montgomery (c.edSMul (input.pX, input.pY) (2 ^ (n - 1)))

instance elaborated (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    ElaboratedCircuit (F p) (Inputs n) Outputs (main c n hn) := by
  elaborate_circuit_with {
    localLength _ := 2 + 9 * (n - 1) + 10
    output _ i₀ :=
      ⟨var { index := i₀ + 2 + 9 * (n - 1) + 8 },
       var { index := i₀ + 2 + 9 * (n - 1) + 9 },
       var { index := i₀ + 2 + 9 * (n - 2) + 2 },
       var { index := i₀ + 2 + 9 * (n - 2) + 3 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    Soundness (F p) (main c n hn) (Assumptions c n) (Spec c n) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, BitElementLoop.circuit, BitElementLoop.Assumptions,
    BitElementLoop.Spec, Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions,
    Montgomery2Edwards.Spec, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec,
    Multiplexor2.circuit, Multiplexor2.Assumptions, Multiplexor2.Spec]
  obtain ⟨hbool, hcurve, hord⟩ := h_assumptions
  obtain ⟨he2m, hloop, hm2e, hadd, hmux⟩ := h_holds
  have h1_le : 2 * 1 ≤ 2 ^ (n + 1) := by
    have : 2 ^ 3 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨hPx, hPy1, hPy2⟩ := c.edZSMul_e2m_assumptions hcurve hord (z := (1 : ℕ)) (by omega)
    (by simp; omega)
  simp only [c.edZSMul_ofNat, c.edSMul_one] at hPx hPy1 hPy2
  have he2m_eq : (env.get i₀, env.get (i₀ + 1)) = edwards2Montgomery (input_pX, input_pY) :=
    he2m ⟨hPx, hPy1⟩
  have hloop' := hloop ⟨hbool, (input_pX, input_pY), hcurve, hord, he2m_eq⟩
    (input_pX, input_pY) hcurve hord he2m_eq
  obtain ⟨hdbl_fin, hadd_fin⟩ := hloop'
  obtain ⟨ha1, halt, _⟩ := accScalar_bounds n input_e (n - 1)
  have ha2_le : 2 * accScalar n input_e (n - 1) ≤ 2 ^ (n + 1) := by
    have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
    have : 2 ^ (n - 1 + 1) = 2 ^ n := by congr 1; omega
    omega
  obtain ⟨hax, hay1, hay2⟩ := c.edZSMul_e2m_assumptions hcurve hord
    (z := ((accScalar n input_e (n - 1) : ℕ) : ℤ)) (by omega) (by simp; omega)
  obtain ⟨hav, hau1, _⟩ := c.edZSMul_m2e_assumptions hcurve hord
    (z := ((accScalar n input_e (n - 1) : ℕ) : ℤ)) (by omega) (by simp; omega)
  simp only [c.edZSMul_ofNat] at hax hay1 hay2 hav hau1
  have haddX := congrArg Prod.fst hadd_fin; dsimp only at haddX
  have haddY := congrArg Prod.snd hadd_fin; dsimp only at haddY
  have hm2e_eq : (env.get (i₀ + 2 + 9 * (n - 1)), env.get (i₀ + 2 + 9 * (n - 1) + 1)) =
      c.edSMul (input_pX, input_pY) (accScalar n input_e (n - 1)) := by
    have h1 := hm2e (by rw [haddX, haddY]; exact ⟨hav, hau1⟩)
    rw [h1, haddX, haddY, Prod.mk.eta, montgomery2Edwards_edwards2Montgomery hax hay1 hay2 c.h2]
  have hadd_eq : (env.get (i₀ + 2 + 9 * (n - 1) + 2 + 4), env.get (i₀ + 2 + 9 * (n - 1) + 2 + 5)) =
      c.edAdd (c.edSMul (input_pX, input_pY) (accScalar n input_e (n - 1)))
        (edNeg (input_pX, input_pY)) := by
    have h1 := hadd ⟨by rw [hm2e_eq]; exact c.edSMul_onCurve hcurve _,
      by
        have hneg := c.edNeg_onCurve hcurve
        simp only [edNeg] at hneg
        exact hneg⟩
    rw [h1.1, hm2e_eq]
    rfl
  have hmux_eq := hmux (hbool 0 (by omega))
  have hacc_fb := accScalar_eq_one_add_fromBits hn input_e hbool
  refine ⟨?_, hdbl_fin⟩
  have hi1 : i₀ + 2 + 9 * (n - 1) + 2 + 6 = i₀ + 2 + 9 * (n - 1) + 8 := by omega
  have hi2 : i₀ + 2 + 9 * (n - 1) + 2 + 6 + 1 = i₀ + 2 + 9 * (n - 1) + 9 := by omega
  rw [hi1, hi2] at hmux_eq
  rw [hmux_eq]
  rcases hbool 0 (by omega) with hb0 | hb0
  · simp only [hb0, ↓reduceIte, ZMod.val_zero, Nat.sub_zero] at hacc_fb ⊢
    have hi3 : i₀ + 2 + 9 * (n - 1) + 2 + 1 + 1 + 1 + 1 = i₀ + 2 + 9 * (n - 1) + 2 + 4 := by omega
    rw [hi3, hadd_eq, hacc_fb, add_comm 1, c.edSMul_succ,
      c.edAdd_edNeg_cancel_right (c.edSMul_onCurve hcurve _) hcurve]
  · simp only [hb0, one_ne_zero, ↓reduceIte, ZMod.val_one] at hacc_fb ⊢
    rw [hm2e_eq, hacc_fb]
    congr 1; omega

theorem completeness (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    Completeness (F p) (main c n hn) (Assumptions c n) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, BitElementLoop.circuit, BitElementLoop.Assumptions,
    BitElementLoop.Spec, Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions,
    Montgomery2Edwards.Spec, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec,
    Multiplexor2.circuit, Multiplexor2.Assumptions, Multiplexor2.Spec]
  obtain ⟨hbool, hcurve, hord⟩ := h_assumptions
  obtain ⟨he2m, hloop, hm2e, _, _⟩ := h_env
  obtain ⟨hPx, hPy1, hPy2⟩ := c.edZSMul_e2m_assumptions hcurve hord (z := (1 : ℕ)) (by omega)
    (by have : 2 ^ 3 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega); simp; omega)
  simp only [c.edZSMul_ofNat, c.edSMul_one] at hPx hPy1 hPy2
  have he2m_eq : (env.get i₀, env.get (i₀ + 1)) = edwards2Montgomery (input_pX, input_pY) :=
    he2m ⟨hPx, hPy1⟩
  have hloop' := hloop ⟨hbool, (input_pX, input_pY), hcurve, hord, he2m_eq⟩
    (input_pX, input_pY) hcurve hord he2m_eq
  obtain ⟨_, hadd_fin⟩ := hloop'
  have haddX := congrArg Prod.fst hadd_fin; dsimp only at haddX
  have haddY := congrArg Prod.snd hadd_fin; dsimp only at haddY
  obtain ⟨ha1, halt, _⟩ := accScalar_bounds n input_e (n - 1)
  have ha2_le : 2 * accScalar n input_e (n - 1) ≤ 2 ^ (n + 1) := by
    have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ']
    have : 2 ^ (n - 1 + 1) = 2 ^ n := by congr 1; omega
    omega
  obtain ⟨hax, hay1, hay2⟩ := c.edZSMul_e2m_assumptions hcurve hord
    (z := ((accScalar n input_e (n - 1) : ℕ) : ℤ)) (by omega) (by simp; omega)
  obtain ⟨hav, hau1, _⟩ := c.edZSMul_m2e_assumptions hcurve hord
    (z := ((accScalar n input_e (n - 1) : ℕ) : ℤ)) (by omega) (by simp; omega)
  simp only [c.edZSMul_ofNat] at hax hay1 hay2 hav hau1
  have hm2e_eq : (env.get (i₀ + 2 + 9 * (n - 1)), env.get (i₀ + 2 + 9 * (n - 1) + 1)) =
      c.edSMul (input_pX, input_pY) (accScalar n input_e (n - 1)) := by
    have h1 := hm2e (by rw [haddX, haddY]; exact ⟨hav, hau1⟩)
    rw [h1, haddX, haddY, Prod.mk.eta, montgomery2Edwards_edwards2Montgomery hax hay1 hay2 c.h2]
  refine ⟨⟨hPx, hPy1⟩, ⟨hbool, (input_pX, input_pY), hcurve, hord, he2m_eq⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [haddX, haddY]
    exact ⟨hav, hau1⟩
  · rw [hm2e_eq]
    exact c.edSMul_onCurve hcurve _
  · have hneg := c.edNeg_onCurve hcurve
    simp only [edNeg] at hneg
    exact hneg
  · exact hbool 0 (by omega)

def circuit (c : CompleteCurveParams (F p)) (n : ℕ) (hn : 2 ≤ n) :
    FormalCircuit (F p) (Inputs n) Outputs where
  main := main c n hn
  elaborated := elaborated c n hn
  Assumptions := Assumptions c n
  Spec := Spec c n
  soundness := soundness c n hn
  completeness := completeness c n hn
  computableWitnesses := by
    have hmul : Nat.mul 9 (n - 1) + 0 = 9 * (n - 1) := by
      change 9 * (n - 1) + 0 = 9 * (n - 1); omega
    computable_witnesses [Edwards2Montgomery.circuit, BitElementLoop.circuit,
      Montgomery2Edwards.circuit, BabyAdd.circuit, Multiplexor2.circuit, hmul]

end SegmentMulAny

/-! ## EscalarMulAny (`escalarmulany.circom`) -/

namespace EscalarMulAny

/- One chained segment step (`MontgomeryDouble` -> `Montgomery2Edwards` -> `SegmentMulAny` ->
`BabyAdd`) used for segments `s ≥ 1` of `EscalarMulAny`. -/
namespace SegStep

structure Inputs (segLen : ℕ) (F : Type) where
  e : Vector F segLen
  accX : F
  accY : F
  prevDblX : F
  prevDblY : F
deriving ProvableStruct

structure Outputs (F : Type) where
  accX : F
  accY : F
  dblX : F
  dblY : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (segLen : ℕ) (hseg : 2 ≤ segLen)
    (input : Var (Inputs segLen) (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let dbl ← MontgomeryDouble.circuit c.toCurveParams (input.prevDblX, input.prevDblY)
  let pEd ← Montgomery2Edwards.circuit dbl
  let seg ← SegmentMulAny.circuit c segLen hseg ⟨input.e, pEd.1, pEd.2⟩
  let acc' ← BabyAdd.circuit c ⟨(input.accX, input.accY), (seg.outX, seg.outY)⟩
  return ⟨acc'.1, acc'.2, seg.dblX, seg.dblY⟩

def Assumptions (c : CompleteCurveParams (F p)) (segLen : ℕ) (input : Inputs segLen (F p)) : Prop :=
  (∀ i (_ : i < segLen), IsBool input.e[i]) ∧
  c.onCurve (input.accX, input.accY) ∧
  2 * c.montB * input.prevDblY ≠ 0 ∧
  let d := c.montDouble (input.prevDblX, input.prevDblY)
  d.2 ≠ 0 ∧ d.1 + 1 ≠ 0 ∧
  let pEd := montgomery2Edwards d
  c.onCurve pEd ∧ c.HasOrderGt pEd (2 ^ (segLen + 1))

def Spec (c : CompleteCurveParams (F p)) (segLen : ℕ) (input : Inputs segLen (F p))
    (output : Outputs (F p)) : Prop :=
  let pEd := montgomery2Edwards (c.montDouble (input.prevDblX, input.prevDblY))
  (output.accX, output.accY) =
    c.edAdd (input.accX, input.accY) (c.edSMul pEd (fromBits (input.e.map ZMod.val))) ∧
  (output.dblX, output.dblY) = edwards2Montgomery (c.edSMul pEd (2 ^ (segLen - 1)))

instance elaborated (c : CompleteCurveParams (F p)) (segLen : ℕ) (hseg : 2 ≤ segLen) :
    ElaboratedCircuit (F p) (Inputs segLen) Outputs (main c segLen hseg) := by
  elaborate_circuit_with {
    localLength _ := 4 + 2 + (2 + 9 * (segLen - 1) + 10) + 6
    output _ i₀ :=
      ⟨var { index := i₀ + 6 + (2 + 9 * (segLen - 1) + 10) + 4 },
       var { index := i₀ + 6 + (2 + 9 * (segLen - 1) + 10) + 5 },
       var { index := i₀ + 6 + 2 + 9 * (segLen - 2) + 2 },
       var { index := i₀ + 6 + 2 + 9 * (segLen - 2) + 3 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (segLen : ℕ) (hseg : 2 ≤ segLen) :
    Soundness (F p) (main c segLen hseg) (Assumptions c segLen) (Spec c segLen) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions,
    Montgomery2Edwards.Spec, SegmentMulAny.circuit, SegmentMulAny.Assumptions,
    SegmentMulAny.Spec, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  obtain ⟨hbool, hacc, hdbl_nz, hd_v, hd_u, hp_curve, hp_ord⟩ := h_assumptions
  obtain ⟨hDbl, hM2e, hSeg, hAdd⟩ := h_holds
  have hDbl' := hDbl hdbl_nz
  have hDblX := congrArg Prod.fst hDbl'; dsimp only at hDblX
  have hDblY := congrArg Prod.snd hDbl'; dsimp only at hDblY
  have hM2e' := hM2e (by rw [hDblX, hDblY]; exact ⟨hd_v, hd_u⟩)
  rw [hDblX, hDblY, Prod.mk.eta] at hM2e'
  have hM2eX := congrArg Prod.fst hM2e'; dsimp only at hM2eX
  have hM2eY := congrArg Prod.snd hM2e'; dsimp only at hM2eY
  have hSeg' := hSeg ⟨hbool, by rw [hM2eX, hM2eY, Prod.mk.eta]; exact hp_curve,
    by rw [hM2eX, hM2eY, Prod.mk.eta]; exact hp_ord⟩
  rw [hM2eX, hM2eY, Prod.mk.eta] at hSeg'
  have hAdd' := (hAdd ⟨hacc, by rw [hSeg'.1]; exact c.edSMul_onCurve hp_curve _⟩).1
  rw [hSeg'.1] at hAdd'
  have h1 : i₀ + 4 + 2 + (2 + 9 * (segLen - 1) + 10) + 1 + 1 + 1 + 1 =
      i₀ + 6 + (2 + 9 * (segLen - 1) + 10) + 4 := by omega
  have h2 : i₀ + 4 + 2 + (2 + 9 * (segLen - 1) + 10) + 5 =
      i₀ + 6 + (2 + 9 * (segLen - 1) + 10) + 5 := by omega
  have h3 : i₀ + 4 + 2 + 2 + 9 * (segLen - 2) + 2 =
      i₀ + 6 + 2 + 9 * (segLen - 2) + 2 := by omega
  have h4 : i₀ + 4 + 2 + 2 + 9 * (segLen - 2) + 3 =
      i₀ + 6 + 2 + 9 * (segLen - 2) + 3 := by omega
  rw [h1, h2] at hAdd'
  rw [h3, h4] at hSeg'
  exact ⟨hAdd', hSeg'.2⟩

theorem completeness (c : CompleteCurveParams (F p)) (segLen : ℕ) (hseg : 2 ≤ segLen) :
    Completeness (F p) (main c segLen hseg) (Assumptions c segLen) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions,
    Montgomery2Edwards.Spec, SegmentMulAny.circuit, SegmentMulAny.Assumptions,
    SegmentMulAny.Spec, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  obtain ⟨hbool, hacc, hdbl_nz, hd_v, hd_u, hp_curve, hp_ord⟩ := h_assumptions
  obtain ⟨hDbl, hM2e, hSeg, _⟩ := h_env
  have hDbl' := hDbl hdbl_nz
  have hDblX := congrArg Prod.fst hDbl'; dsimp only at hDblX
  have hDblY := congrArg Prod.snd hDbl'; dsimp only at hDblY
  have hM2e' := hM2e (by rw [hDblX, hDblY]; exact ⟨hd_v, hd_u⟩)
  rw [hDblX, hDblY, Prod.mk.eta] at hM2e'
  have hM2eX := congrArg Prod.fst hM2e'; dsimp only at hM2eX
  have hM2eY := congrArg Prod.snd hM2e'; dsimp only at hM2eY
  have hSeg' := hSeg ⟨hbool, by rw [hM2eX, hM2eY, Prod.mk.eta]; exact hp_curve,
    by rw [hM2eX, hM2eY, Prod.mk.eta]; exact hp_ord⟩
  rw [hM2eX, hM2eY, Prod.mk.eta] at hSeg'
  refine ⟨hdbl_nz, by rw [hDblX, hDblY]; exact ⟨hd_v, hd_u⟩,
    ⟨hbool, by rw [hM2eX, hM2eY, Prod.mk.eta]; exact hp_curve,
      by rw [hM2eX, hM2eY, Prod.mk.eta]; exact hp_ord⟩,
    ⟨hacc, by rw [hSeg'.1]; exact c.edSMul_onCurve hp_curve _⟩⟩

def circuit (c : CompleteCurveParams (F p)) (segLen : ℕ) (hseg : 2 ≤ segLen) :
    FormalCircuit (F p) (Inputs segLen) Outputs where
  main := main c segLen hseg
  elaborated := elaborated c segLen hseg
  Assumptions := Assumptions c segLen
  Spec := Spec c segLen
  soundness := soundness c segLen hseg
  completeness := completeness c segLen hseg
  computableWitnesses := by
    computable_witnesses [MontgomeryDouble.circuit, Montgomery2Edwards.circuit,
      SegmentMulAny.circuit, BabyAdd.circuit]

end SegStep

structure Inputs (n : ℕ) (F : Type) where
  e : Vector F n
  pX : F
  pY : F
deriving ProvableStruct

/-- Number of 148-bit segments in `EscalarMulAny(n)` (`(n - 1) / 148 + 1`). -/
def nSegments (n : ℕ) : ℕ := (n - 1) / 148 + 1

/-- Length of the final segment, padded to at least 2 bits if `(n - 1) % 148 = 0` and `n > 148`. -/
def lastSegLen (n : ℕ) : ℕ := max (n - ((n - 1) / 148) * 148) 2

/-- Slice bits `[start .. start + len)` of `e`, zero-padding past `n`. -/
def sliceBits (n start len : ℕ) (e : Vector (Expression (F p)) n) :
    Vector (Expression (F p)) len :=
  Vector.ofFn fun (j : Fin len) =>
    if h : start + j.val < n then e[start + j.val]'h else 0

def sliceBitsVal (n start len : ℕ) (e : Vector (F p) n) : Vector (F p) len :=
  Vector.ofFn fun (j : Fin len) =>
    if h : start + j.val < n then e[start + j.val]'h else 0

@[local computable_witnesses_law]
private lemma eval_sliceBits (n start len : ℕ) (e : Vector (Expression (F p)) n)
    (env : Environment (F p)) :
    eval env (sliceBits n start len e) = sliceBitsVal n start len (eval env e) := by
  apply Vector.ext
  intro j hj
  simp only [sliceBits, sliceBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · simp
  · simp [Expression.eval]

private lemma sliceBitsVal_isBool (n start len : ℕ) (e : Vector (F p) n)
    (he : ∀ i (_ : i < n), IsBool e[i]) :
    ∀ j (_ : j < len), IsBool (sliceBitsVal n start len e)[j] := by
  intro j hj
  simp only [sliceBitsVal, Vector.getElem_ofFn]
  split_ifs with h
  · exact he (start + j) h
  · exact Or.inl rfl

private lemma fromBits_split (n k : ℕ) (hk : k ≤ n) (e : Vector (F p) n)
    (len : ℕ) (hlen : n - k ≤ len) :
    fromBits ((sliceBitsVal n 0 k e).map ZMod.val) +
      fromBits ((sliceBitsVal n k len e).map ZMod.val) * 2 ^ k =
    fromBits (e.map ZMod.val) := by
  have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
      Fin.foldl m (fun acc (i : Fin m) => acc + f i.val) 0 = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have h1 : fromBits ((sliceBitsVal n 0 k e).map ZMod.val) =
      ∑ i ∈ Finset.range k, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold k]
    congr 1; funext acc i
    have hi : i.val < n := by omega
    simp [sliceBitsVal, hi]
  have h2 : fromBits ((sliceBitsVal n k len e).map ZMod.val) * 2 ^ k =
      ∑ i ∈ Finset.range len, (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ (k + i) := by
    have h2a : fromBits ((sliceBitsVal n k len e).map ZMod.val) =
        ∑ i ∈ Finset.range len, (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ i := by
      rw [fromBits, ← hfold len]
      congr 1; funext acc i
      dsimp only [sliceBitsVal]
      simp only [Vector.getElem_map, Vector.getElem_ofFn]
      split_ifs <;> simp
    rw [h2a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, mul_assoc, mul_comm (2 ^ i)]
  have h2' : ∑ i ∈ Finset.range len, (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ (k + i) =
      ∑ i ∈ Finset.range (n - k), (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ (k + i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hlen)
    intro i _ hni
    simp only [Finset.mem_range] at hni
    have : ¬(k + i < n) := by omega
    simp [this]
  have h3 : fromBits (e.map ZMod.val) =
      ∑ i ∈ Finset.range n, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold n]
    congr 1; funext acc i
    simp [i.isLt]
  rw [h1, h2, h2', h3]
  have hsplit := Finset.sum_range_add
    (fun i => (if h : i < n then (e[i]'h).val else 0) * 2 ^ i) k (n - k)
  rw [show k + (n - k) = n by omega] at hsplit
  exact hsplit.symm

attribute [irreducible] sliceBits sliceBitsVal

/-- Order condition for `EscalarMulAny`: `P` lies on `c`, and both `P` and `[2^148] P` have
order `> 2^149`. Holds for every non-identity point in the BabyJubjub or Jubjub prime-order
subgroup. -/
def ValidBase (c : CompleteCurveParams (F p)) (P : F p × F p) : Prop :=
  c.onCurve P ∧ c.HasOrderGt P (2 ^ 149) ∧ c.HasOrderGt (c.edSMul P (2 ^ 148)) (2 ^ 149)

lemma ValidBase.ofHasOddOrderGt {c : CompleteCurveParams (F p)} {P : F p × F p}
    (h : c.HasOddOrderGt P (2 ^ 149)) : ValidBase c P :=
  ⟨h.onCurve, h.hasOrderGt, (h.two_pow_mul 148).hasOrderGt⟩

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ)
    (input : Inputs n (F p)) : Prop :=
  (∀ i (_ : i < n), IsBool input.e[i]) ∧
  c.onCurve (input.pX, input.pY) ∧
  (input.pX = 0 → input.pY = 1) ∧
  (input.pX ≠ 0 → ValidBase c (input.pX, input.pY))

def Spec (c : CompleteCurveParams (F p)) (n : ℕ) (input : Inputs n (F p))
    (output : F p × F p) : Prop :=
  output = c.edSMul (input.pX, input.pY) (fromBits (input.e.map ZMod.val))

private lemma seg1_bridge (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) {k : ℕ} (hk : 2 ≤ k) (hord0 : c.HasOrderGt P (2 ^ (k + 1)))
    {segLen : ℕ} (hord1 : c.HasOrderGt (c.edSMul P (2 ^ k)) (2 ^ (segLen + 1))) :
    let d0 := edwards2Montgomery (c.edSMul P (2 ^ (k - 1)))
    2 * c.montB * d0.2 ≠ 0 ∧
    (c.montDouble d0).2 ≠ 0 ∧
    (c.montDouble d0).1 + 1 ≠ 0 ∧
    montgomery2Edwards (c.montDouble d0) = c.edSMul P (2 ^ k) ∧
    c.onCurve (montgomery2Edwards (c.montDouble d0)) ∧
    c.HasOrderGt (montgomery2Edwards (c.montDouble d0)) (2 ^ (segLen + 1)) := by
  have hk_eq : 2 * 2 ^ (k - 1) = 2 ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h4_le : 4 * 2 ^ (k - 1) ≤ 2 ^ (k + 1) := by
    rw [show 4 * 2 ^ (k - 1) = 2 * (2 * 2 ^ (k - 1)) by ring, hk_eq, pow_succ']
  have hd0_m2e := c.edZSMul_m2e_assumptions hP hord0 (z := ((2 ^ (k - 1) : ℕ) : ℤ))
    (by positivity) (by simp; omega)
  have hdbl := c.montDouble_edwards2Montgomery_edSMul hP hord0 (Nat.two_pow_pos (k - 1)) h4_le
  rw [hk_eq] at hdbl
  have hk_e2m := c.edZSMul_e2m_assumptions (c.edSMul_onCurve hP (2 ^ k)) hord1
    (z := (1 : ℕ)) (by decide) (by
      have : 2 ^ 1 ≤ 2 ^ (segLen + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp; omega)
  have hk_m2e := c.edZSMul_m2e_assumptions (c.edSMul_onCurve hP (2 ^ k)) hord1
    (z := (1 : ℕ)) (by decide) (by
      have : 2 ^ 1 ≤ 2 ^ (segLen + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simp; omega)
  simp only [c.edZSMul_ofNat, c.edSMul_one] at hk_e2m hk_m2e
  have hm2e : montgomery2Edwards (c.montDouble (edwards2Montgomery (c.edSMul P (2 ^ (k - 1))))) =
      c.edSMul P (2 ^ k) := by
    rw [hdbl]
    exact montgomery2Edwards_edwards2Montgomery hk_e2m.1 hk_e2m.2.1 hk_e2m.2.2 c.h2
  refine ⟨hd0_m2e.2.2, by rw [hdbl]; exact hk_m2e.1, by rw [hdbl]; exact hk_m2e.2.1,
    hm2e, by rw [hm2e]; exact c.edSMul_onCurve hP _, by rw [hm2e]; exact hord1⟩

namespace OneSeg

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n : ℕ) (hn : 2 ≤ n)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let zeropoint ← IsZero.circuit input.pX
  let p0X <== input.pX + (Expression.const base8.1 - input.pX) * zeropoint
  let p0Y <== input.pY + (Expression.const base8.2 - input.pY) * zeropoint
  let seg0 ← SegmentMulAny.circuit c n hn ⟨input.e, p0X, p0Y⟩
  let outX <== seg0.outX * (1 - zeropoint)
  let outY <== seg0.outY + (1 - seg0.outY) * zeropoint
  return (outX, outY)

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n : ℕ)
    (hn : 2 ≤ n) :
    ElaboratedCircuit (F p) (Inputs n) fieldPair (main c base8 n hn) := by
  elaborate_circuit_with {
    localLength _ := 2 + 2 + (2 + 9 * (n - 1) + 10) + 2
    output _ i₀ :=
      (var { index := i₀ + 4 + (2 + 9 * (n - 1) + 10) },
       var { index := i₀ + 4 + (2 + 9 * (n - 1) + 10) + 1 })
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n : ℕ) (hn : 2 ≤ n) (h148 : n ≤ 148) :
    Soundness (F p) (main c base8 n hn) (Assumptions c n) (Spec c n) := by
  circuit_proof_start [IsZero.circuit, SegmentMulAny.circuit, SegmentMulAny.Assumptions,
    SegmentMulAny.Spec]
  obtain ⟨hbool, hcurve, hzero_y, hnz_valid⟩ := h_assumptions
  obtain ⟨hiz, hp0x, hp0y, hseg0, houtx, houty⟩ := h_holds
  have hP0 : (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) =
      if input_pX = 0 then base8 else (input_pX, input_pY) := by
    rw [hiz] at hp0x hp0y
    split_ifs with hz
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
  have hP0_valid : ValidBase c (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) := by
    rw [hP0]
    split_ifs with hz
    · exact hbase8
    · exact hnz_valid hz
  have hP0_curve : c.onCurve (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) := hP0_valid.1
  have hP0_ord : c.HasOrderGt (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ (n + 1)) :=
    hP0_valid.2.1.mono (Nat.pow_le_pow_right (by decide) (by omega))
  have hseg0' := hseg0 ⟨hbool, hP0_curve, hP0_ord⟩
  have hidx1 : i₀ + 4 + (2 + 9 * (n - 1) + 10) =
      i₀ + 2 + 1 + 1 + (2 + 9 * (n - 1) + 10) := by omega
  have hidx2 : i₀ + 4 + (2 + 9 * (n - 1) + 10) + 1 =
      i₀ + 2 + 1 + 1 + (2 + 9 * (n - 1) + 10) + 1 := by omega
  rw [hidx1, hidx2, houtx, houty, hiz]
  split_ifs with hz
  · have hPid : (input_pX, input_pY) = edId := Prod.ext hz (hzero_y hz)
    rw [hPid, c.edSMul_edId]
    exact Prod.ext (by dsimp [edId]; ring) (by dsimp [edId]; ring)
  · have hseg_out : (env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 8),
        env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 9)) =
        c.edSMul (input_pX, input_pY) (fromBits (input_e.map ZMod.val)) := by
      rw [hseg0'.1, hP0]
      simp [hz]
    rw [show env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 8) * (1 - 0) =
          env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 8) by ring,
        show env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 9) +
          (1 - env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 9)) * 0 =
          env.get (i₀ + 2 + 1 + 1 + 2 + 9 * (n - 1) + 9) by ring]
    exact hseg_out

theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n : ℕ) (hn : 2 ≤ n) (h148 : n ≤ 148) :
    Completeness (F p) (main c base8 n hn) (Assumptions c n) := by
  circuit_proof_start [IsZero.circuit, SegmentMulAny.circuit, SegmentMulAny.Assumptions,
    SegmentMulAny.Spec]
  obtain ⟨hbool, _, _, hnz_valid⟩ := h_assumptions
  obtain ⟨hiz, hp0x, hp0y, _, houtx, houty⟩ := h_env
  have hP0 : (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) =
      if input_pX = 0 then base8 else (input_pX, input_pY) := by
    rw [hiz] at hp0x hp0y
    split_ifs with hz
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
  have hP0_valid : ValidBase c (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) := by
    rw [hP0]
    split_ifs with hz
    · exact hbase8
    · exact hnz_valid hz
  have hP0_ord : c.HasOrderGt (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ (n + 1)) :=
    hP0_valid.2.1.mono (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨hp0x, hp0y, ⟨hbool, hP0_valid.1, hP0_ord⟩, houtx, houty⟩

theorem computableWitnesses (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n : ℕ)
    (hn : 2 ≤ n) :
    FormalCircuitBase.ComputableWitnesses (main c base8 n hn) := by
  computable_witnesses [IsZero.circuit, SegmentMulAny.circuit]

end OneSeg

private lemma edAdd_edSMul_edSMul (c : CompleteCurveParams (F p)) {P : F p × F p} (hP : c.onCurve P)
    (m k0 k1 : ℕ) :
    c.edAdd (c.edSMul P k0) (c.edSMul (c.edSMul P m) k1) = c.edSMul P (k0 + k1 * m) := by
  rw [← c.edSMul_mul hP m k1, mul_comm m k1, ← c.edSMul_add hP k0 (k1 * m)]

namespace TwoSeg

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n seg0Len : ℕ)
    (hseg0 : 2 ≤ seg0Len)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let zeropoint ← IsZero.circuit input.pX
  let p0X <== input.pX + (Expression.const base8.1 - input.pX) * zeropoint
  let p0Y <== input.pY + (Expression.const base8.2 - input.pY) * zeropoint
  let seg0 ← SegmentMulAny.circuit c seg0Len hseg0 ⟨sliceBits n 0 seg0Len input.e, p0X, p0Y⟩
  let seg1 ← SegStep.circuit c (lastSegLen n) (le_max_right _ _)
    ⟨sliceBits n seg0Len (lastSegLen n) input.e, seg0.outX, seg0.outY, seg0.dblX, seg0.dblY⟩
  let outX <== seg1.accX * (1 - zeropoint)
  let outY <== seg1.accY + (1 - seg1.accY) * zeropoint
  return (outX, outY)

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n seg0Len : ℕ)
    (hseg0 : 2 ≤ seg0Len) :
    ElaboratedCircuit (F p) (Inputs n) fieldPair (main c base8 n seg0Len hseg0) := by
  elaborate_circuit_with {
    localLength _ := 2 + 2 + (2 + 9 * (seg0Len - 1) + 10) +
      (4 + 2 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) + 2
    output _ i₀ :=
      (var { index := i₀ + 4 + (2 + 9 * (seg0Len - 1) + 10) +
          (4 + 2 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) },
       var { index := i₀ + 4 + (2 + 9 * (seg0Len - 1) + 10) +
          (4 + 2 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) + 1 })
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n seg0Len : ℕ)
    (hseg0 : 2 ≤ seg0Len)
    (hk : seg0Len = 148) (h148 : ¬ n ≤ 148) (hn296 : n ≤ 296) :
    Soundness (F p) (main c base8 n seg0Len hseg0) (Assumptions c n) (Spec c n) := by
  circuit_proof_start [IsZero.circuit, SegmentMulAny.circuit, SegmentMulAny.Assumptions,
    SegmentMulAny.Spec, SegStep.circuit, SegStep.Assumptions, SegStep.Spec]
  obtain ⟨hbool, hcurve, hzero_y, hnz_valid⟩ := h_assumptions
  obtain ⟨hiz, hp0x, hp0y, hseg0_h, hseg1_h, houtx, houty⟩ := h_holds
  have hP0 : (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) =
      if input_pX = 0 then base8 else (input_pX, input_pY) := by
    rw [hiz] at hp0x hp0y
    split_ifs with hz
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
  have hP0_valid : ValidBase c (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) := by
    rw [hP0]
    split_ifs with hz
    · exact hbase8
    · exact hnz_valid hz
  have hP0_curve : c.onCurve (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) := hP0_valid.1
  have hlast_le : lastSegLen n ≤ 148 := by
    unfold lastSegLen
    have hdiv : (n - 1) / 148 = 1 := by omega
    rw [hdiv]; omega
  have hP0_ord : c.HasOrderGt (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ (seg0Len + 1)) ∧
      c.HasOrderGt (c.edSMul (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ seg0Len))
        (2 ^ (lastSegLen n + 1)) := by
    rw [hk]
    exact ⟨hP0_valid.2.1,
      hP0_valid.2.2.mono (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have he0_eval : eval env (sliceBits n 0 seg0Len input_var_e) = sliceBitsVal n 0 seg0Len input_e := by
    rw [eval_sliceBits, h_input.1]
  have he1_eval : eval env (sliceBits n seg0Len (lastSegLen n) input_var_e) =
      sliceBitsVal n seg0Len (lastSegLen n) input_e := by
    rw [eval_sliceBits, h_input.1]
  have he0_bool : ∀ j (_ : j < seg0Len),
      IsBool (eval env (sliceBits n 0 seg0Len input_var_e))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) he0_eval]
    exact sliceBitsVal_isBool n 0 seg0Len input_e hbool j hj
  have he1_bool : ∀ j (_ : j < lastSegLen n),
      IsBool (eval env (sliceBits n seg0Len (lastSegLen n) input_var_e))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) he1_eval]
    exact sliceBitsVal_isBool n seg0Len (lastSegLen n) input_e hbool j hj
  have hseg0' := hseg0_h ⟨he0_bool, hP0_curve, hP0_ord.1⟩
  obtain ⟨hd0_nz, hd1_v, hd1_u, hm2e_eq, hm2e_c, hm2e_o⟩ :=
    seg1_bridge c hP0_curve hseg0 hP0_ord.1 hP0_ord.2
  have hdbl0X := congrArg Prod.fst hseg0'.2; dsimp only at hdbl0X
  have hdbl0Y := congrArg Prod.snd hseg0'.2; dsimp only at hdbl0Y
  have hseg1' := hseg1_h ⟨he1_bool,
    by rw [hseg0'.1]; exact c.edSMul_onCurve hP0_curve _,
    by rw [hdbl0Y]; exact hd0_nz,
    by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hd1_v,
    by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hd1_u,
    by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hm2e_c,
    by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hm2e_o⟩
  have hidx1 : i₀ + 4 + (2 + 9 * (seg0Len - 1) + 10) +
      (4 + 2 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) =
      i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) +
        (6 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) := by omega
  have hidx2 : i₀ + 4 + (2 + 9 * (seg0Len - 1) + 10) +
      (4 + 2 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) + 1 =
      i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) +
        (6 + (2 + 9 * (lastSegLen n - 1) + 10) + 6) + 1 := by omega
  rw [hidx1, hidx2, houtx, houty, hiz]
  split_ifs with hz
  · have hPid : (input_pX, input_pY) = edId := Prod.ext hz (hzero_y hz)
    rw [hPid, c.edSMul_edId]
    exact Prod.ext (by dsimp [edId]; ring) (by dsimp [edId]; ring)
  · have hacc_eq : (env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
          (2 + 9 * (lastSegLen n - 1) + 10) + 4),
        env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
          (2 + 9 * (lastSegLen n - 1) + 10) + 5)) =
        c.edSMul (input_pX, input_pY) (fromBits (input_e.map ZMod.val)) := by
      have h1 : (env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 4),
          env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 5)) =
          c.edAdd (c.edSMul (env.get (i₀ + 2), env.get (i₀ + 2 + 1))
              (fromBits ((sliceBitsVal n 0 seg0Len input_e).map ZMod.val)))
            (c.edSMul (c.edSMul (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ seg0Len))
              (fromBits ((sliceBitsVal n seg0Len (lastSegLen n) input_e).map ZMod.val))) := by
        rw [hseg1'.1, hseg0'.1, hdbl0X, hdbl0Y, Prod.mk.eta, hm2e_eq, he0_eval, he1_eval]
      have h2 := edAdd_edSMul_edSMul c hP0_curve (2 ^ seg0Len)
        (fromBits ((sliceBitsVal n 0 seg0Len input_e).map ZMod.val))
        (fromBits ((sliceBitsVal n seg0Len (lastSegLen n) input_e).map ZMod.val))
      have hlen : n - seg0Len ≤ lastSegLen n := by
        simp only [lastSegLen]
        have hdiv : (n - 1) / 148 = 1 := by omega
        rw [hdiv]; omega
      have hfb := fromBits_split n seg0Len (by omega) input_e (lastSegLen n) hlen
      have hP0' : (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) = (input_pX, input_pY) := by
        rw [hP0]; simp [hz]
      exact h1.trans (h2.trans (by rw [hfb, hP0']))
    rw [show env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 4) * (1 - 0) =
          env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 4) by ring,
        show env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 5) +
          (1 - env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 5)) * 0 =
          env.get (i₀ + 2 + 1 + 1 + (2 + 9 * (seg0Len - 1) + 10) + 6 +
            (2 + 9 * (lastSegLen n - 1) + 10) + 5) by ring]
    exact hacc_eq

theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n seg0Len : ℕ)
    (hseg0 : 2 ≤ seg0Len)
    (hk : seg0Len = 148) (h148 : ¬ n ≤ 148) (hn296 : n ≤ 296) :
    Completeness (F p) (main c base8 n seg0Len hseg0) (Assumptions c n) := by
  circuit_proof_start [IsZero.circuit, SegmentMulAny.circuit, SegmentMulAny.Assumptions,
    SegmentMulAny.Spec, SegStep.circuit, SegStep.Assumptions, SegStep.Spec]
  obtain ⟨hbool, _, _, hnz_valid⟩ := h_assumptions
  obtain ⟨hiz, hp0x, hp0y, hseg0_h, _, houtx, houty⟩ := h_env
  have hP0 : (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) =
      if input_pX = 0 then base8 else (input_pX, input_pY) := by
    rw [hiz] at hp0x hp0y
    split_ifs with hz
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
    · simp only [hz, ↓reduceIte] at hp0x hp0y
      exact Prod.ext (by rw [hp0x]; ring) (by rw [hp0y]; ring)
  have hP0_valid : ValidBase c (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) := by
    rw [hP0]
    split_ifs with hz
    · exact hbase8
    · exact hnz_valid hz
  have hlast_le : lastSegLen n ≤ 148 := by
    unfold lastSegLen
    have hdiv : (n - 1) / 148 = 1 := by omega
    rw [hdiv]; omega
  have hP0_ord : c.HasOrderGt (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ (seg0Len + 1)) ∧
      c.HasOrderGt (c.edSMul (env.get (i₀ + 2), env.get (i₀ + 2 + 1)) (2 ^ seg0Len))
        (2 ^ (lastSegLen n + 1)) := by
    rw [hk]
    exact ⟨hP0_valid.2.1,
      hP0_valid.2.2.mono (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have he0_bool : ∀ j (_ : j < seg0Len),
      IsBool (eval env.toEnvironment (sliceBits n 0 seg0Len input_var_e))[j] := by
    intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_sliceBits n 0 seg0Len input_var_e env.toEnvironment).trans
        (congrArg (sliceBitsVal n 0 seg0Len) h_input.1))
    rw [hw]
    exact sliceBitsVal_isBool n 0 seg0Len input_e hbool j hj
  have he1_bool : ∀ j (_ : j < lastSegLen n),
      IsBool (eval env.toEnvironment (sliceBits n seg0Len (lastSegLen n) input_var_e))[j] := by
    intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_sliceBits n seg0Len (lastSegLen n) input_var_e env.toEnvironment).trans
        (congrArg (sliceBitsVal n seg0Len (lastSegLen n)) h_input.1))
    rw [hw]
    exact sliceBitsVal_isBool n seg0Len (lastSegLen n) input_e hbool j hj
  have hseg0' := hseg0_h ⟨he0_bool, hP0_valid.1, hP0_ord.1⟩
  obtain ⟨hd0_nz, hd1_v, hd1_u, _, hm2e_c, hm2e_o⟩ :=
    seg1_bridge c hP0_valid.1 hseg0 hP0_ord.1 hP0_ord.2
  have hdbl0X := congrArg Prod.fst hseg0'.2; dsimp only at hdbl0X
  have hdbl0Y := congrArg Prod.snd hseg0'.2; dsimp only at hdbl0Y
  exact ⟨hp0x, hp0y, ⟨he0_bool, hP0_valid.1, hP0_ord.1⟩,
    ⟨he1_bool, by rw [hseg0'.1]; exact c.edSMul_onCurve hP0_valid.1 _,
      by rw [hdbl0Y]; exact hd0_nz,
      by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hd1_v,
      by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hd1_u,
      by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hm2e_c,
      by rw [hdbl0X, hdbl0Y, Prod.mk.eta]; exact hm2e_o⟩,
    houtx, houty⟩

theorem computableWitnesses (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n seg0Len : ℕ)
    (hseg0 : 2 ≤ seg0Len) :
    FormalCircuitBase.ComputableWitnesses (main c base8 n seg0Len hseg0) := by
  computable_witnesses [IsZero.circuit, SegmentMulAny.circuit, SegStep.circuit]

end TwoSeg

/-- Output wire offset of `EscalarMulAny(n)` relative to the starting offset. -/
def totalOutBase (n : ℕ) : ℕ :=
  if n ≤ 148 then
    4 + (2 + 9 * (n - 1) + 10)
  else
    4 + (2 + 9 * (148 - 1) + 10) +
      (4 + 2 + (2 + 9 * (lastSegLen n - 1) + 10) + 6)

/-- Total witness count of `EscalarMulAny(n)`. -/
def totalLen (n : ℕ) : ℕ := totalOutBase n + 2

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n : ℕ) (hn : 2 ≤ n)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  if _h148 : n ≤ 148 then
    OneSeg.main c base8 n hn input
  else
    TwoSeg.main c base8 n 148 (by decide) input

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n : ℕ) (hn : 2 ≤ n) :
    ElaboratedCircuit (F p) (Inputs n) fieldPair (main c base8 n hn) where
  localLength _ := totalLen n
  output _ i₀ := (var { index := i₀ + totalOutBase n }, var { index := i₀ + totalOutBase n + 1 })
  localLength_eq input offset := by
    unfold main totalLen totalOutBase
    split_ifs with h148
    · have h := (OneSeg.elaborated c base8 n hn).localLength_eq input offset
      simp only [circuit_norm] at h
      rw [Circuit.localLength, h]
    · have h := (TwoSeg.elaborated c base8 n 148 (by decide)).localLength_eq input offset
      simp only [circuit_norm] at h
      rw [Circuit.localLength, h]
  output_eq input offset := by
    unfold main totalOutBase
    split_ifs with h148
    · have h := (OneSeg.elaborated c base8 n hn).output_eq input offset
      simp only [circuit_norm] at h
      rw [Circuit.output, h]
      exact Prod.ext (congrArg var (congrArg _ (by omega))) (congrArg var (congrArg _ (by omega)))
    · have h := (TwoSeg.elaborated c base8 n 148 (by decide)).output_eq input offset
      simp only [circuit_norm] at h
      rw [Circuit.output, h]
      exact Prod.ext (congrArg var (congrArg _ (by omega))) (congrArg var (congrArg _ (by omega)))
  subcircuitsConsistent input offset := by
    unfold main
    split_ifs with h148
    · exact (OneSeg.elaborated c base8 n hn).subcircuitsConsistent input offset
    · exact (TwoSeg.elaborated c base8 n 148 (by decide)).subcircuitsConsistent input offset
  channelsLawful input offset := by
    unfold main
    split_ifs with h148
    · exact (OneSeg.elaborated c base8 n hn).channelsLawful input offset
    · exact (TwoSeg.elaborated c base8 n 148 (by decide)).channelsLawful input offset

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n : ℕ) (hn : 2 ≤ n) (hn296 : n ≤ 296) :
    Soundness (F p) (main c base8 n hn) (Assumptions c n) (Spec c n) := by
  by_cases h148 : n ≤ 148
  · intro offset env input_var input h_input h_assumptions h_holds
    have h_holds' : ConstraintsHold.Soundness env
        ((OneSeg.main c base8 n hn input_var).operations offset) := by
      simp only [main, h148, ↓reduceDIte] at h_holds
      exact h_holds
    have hres := OneSeg.soundness c base8 hbase8 n hn h148 offset env input_var input
      h_input h_assumptions h_holds'
    have hout : eval env ((elaborated c base8 n hn).output input_var offset) =
        eval env ((OneSeg.elaborated c base8 n hn).output input_var offset) := by
      simp only [circuit_norm, totalOutBase, h148, ↓reduceIte]
      exact Prod.ext (congrArg env.get (by omega)) (congrArg env.get (by omega))
    simp only [hout, main, h148, ↓reduceDIte]
    exact hres
  · intro offset env input_var input h_input h_assumptions h_holds
    have h_holds' : ConstraintsHold.Soundness env
        ((TwoSeg.main c base8 n 148 (by decide) input_var).operations offset) := by
      simp only [main, h148, ↓reduceDIte] at h_holds
      exact h_holds
    have hres := TwoSeg.soundness c base8 hbase8 n 148 (by decide) rfl h148 hn296 offset env
      input_var input h_input h_assumptions h_holds'
    have hout : eval env ((elaborated c base8 n hn).output input_var offset) =
        eval env ((TwoSeg.elaborated c base8 n 148 (by decide)).output input_var offset) := by
      simp only [circuit_norm, totalOutBase, h148, ↓reduceIte]
      exact Prod.ext (congrArg env.get (by omega)) (congrArg env.get (by omega))
    simp only [hout, main, h148, ↓reduceDIte]
    exact hres

theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n : ℕ) (hn : 2 ≤ n) (hn296 : n ≤ 296) :
    Completeness (F p) (main c base8 n hn) (Assumptions c n) := by
  by_cases h148 : n ≤ 148
  · intro offset env input_var h_env input h_input h_assumptions
    have h_env' : env.UsesLocalWitnessesCompleteness offset
        ((OneSeg.main c base8 n hn input_var).operations offset) := by
      simp only [main, h148, ↓reduceDIte] at h_env
      exact h_env
    have hres := OneSeg.completeness c base8 hbase8 n hn h148 offset env input_var h_env'
      input h_input h_assumptions
    simp only [main, h148, ↓reduceDIte]
    exact hres
  · intro offset env input_var h_env input h_input h_assumptions
    have h_env' : env.UsesLocalWitnessesCompleteness offset
        ((TwoSeg.main c base8 n 148 (by decide) input_var).operations offset) := by
      simp only [main, h148, ↓reduceDIte] at h_env
      exact h_env
    have hres := TwoSeg.completeness c base8 hbase8 n 148 (by decide) rfl h148 hn296 offset env
      input_var h_env' input h_input h_assumptions
    simp only [main, h148, ↓reduceDIte]
    exact hres

/-- `EscalarMulAny(n)` for `2 ≤ n ≤ 296` (covers all 254-bit BN254, 255-bit BLS12-381, and
256-bit EdDSA scalars, with 1 segment for `n ≤ 148` and 2 segments for `148 < n ≤ 296`). -/
def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : ValidBase c base8) (n : ℕ) (hn : 2 ≤ n) (hn296 : n ≤ 296) :
    FormalCircuit (F p) (Inputs n) fieldPair where
  main := main c base8 n hn
  elaborated := elaborated c base8 n hn
  Assumptions := Assumptions c n
  Spec := Spec c n
  soundness := soundness c base8 hbase8 n hn hn296
  completeness := completeness c base8 hbase8 n hn hn296
  exposedChannels_eq := by
    intro input offset
    unfold main
    split_ifs <;> simp only [circuit_norm, seval, OneSeg.main, TwoSeg.main]
  requirementsChannelsLawful := by
    intro input offset
    unfold main
    split_ifs <;> simp only [circuit_norm, seval, OneSeg.main, TwoSeg.main] <;> trivial
  computableWitnesses := by
    by_cases h148 : n ≤ 148
    · have h : main c base8 n hn = OneSeg.main c base8 n hn := by
        funext input; simp only [main, h148, ↓reduceDIte]
      rw [h]
      exact OneSeg.computableWitnesses c base8 n hn
    · have h : main c base8 n hn = TwoSeg.main c base8 n 148 (by decide) := by
        funext input; simp only [main, h148, ↓reduceDIte]
      rw [h]
      exact TwoSeg.computableWitnesses c base8 n 148 (by decide)

/-- BN254 BabyJubjub variable-base scalar multiplication (`EscalarMulAny(n)`). -/
def circuitBN254 (n : ℕ) (hn : 2 ≤ n) (hn296 : n ≤ 296) :
    FormalCircuit (F pBN254) (Inputs n) fieldPair :=
  circuit babyJubjub babyJubjubBase8
    (ValidBase.ofHasOddOrderGt (babyJubjubBase8_hasOddOrderGt.mono (by norm_num))) n hn hn296

/-- BLS12-381 Jubjub variable-base scalar multiplication (`EscalarMulAny(n)`). -/
def circuitBLS12_381 (n : ℕ) (hn : 2 ≤ n) (hn296 : n ≤ 296) :
    FormalCircuit (F pBLS12_381) (Inputs n) fieldPair :=
  circuit jubjub jubjubBase8
    (ValidBase.ofHasOddOrderGt (jubjubBase8_hasOddOrderGt.mono (by norm_num))) n hn hn296

end EscalarMulAny

end Circomlib
