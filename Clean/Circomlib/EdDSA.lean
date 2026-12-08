module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Specs.TwistedEdwardsOrder
public import Clean.Circomlib.BabyJub
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.Bitify2
public import Clean.Circomlib.CompConstant
public import Clean.Circomlib.Comparators
public import Clean.Circomlib.PointBits
public import Clean.Circomlib.EscalarMulAny
public import Clean.Circomlib.EscalarMulFix
public import Clean.Circomlib.Pedersen
public import Clean.Circomlib.Poseidon
public import Clean.Circomlib.MiMC
public import Clean.Circomlib.MiMCSponge
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Clean
open Utils.Bits
open Specs.TwistedEdwards

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/eddsa.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/eddsamimc.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/eddsamimcsponge.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/eddsaposeidon.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## Shared EdDSA Curve & Bit Helpers -/

private lemma edDbl_eq_edSMul_two (c : CompleteCurveParams (F p)) (P : F p × F p) :
    c.edDbl P = c.edSMul P 2 := by
  simp [CurveParams.edDbl, CurveParams.edSMul, c.edAdd_id_left]

private lemma edDbl_two_eq_edSMul_four (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) :
    c.edDbl (c.edDbl P) = c.edSMul P 4 := by
  rw [edDbl_eq_edSMul_two c P, edDbl_eq_edSMul_two c _, ← c.edSMul_mul hP]

private lemma edDbl_three_eq_edSMul_eight (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) :
    c.edDbl (c.edDbl (c.edDbl P)) = c.edSMul P 8 := by
  rw [edDbl_two_eq_edSMul_four c hP, edDbl_eq_edSMul_two c _, ← c.edSMul_mul hP]

/-- On a complete Twisted Edwards curve, `([4] A).x ≠ 0` is equivalent to `[8] A ≠ edId`
(the exact cofactor-clearing non-identity check performed by circomlib's `EdDSA*Verifier`). -/
lemma edSMul_four_x_ne_zero_iff_eight_ne_edId (c : CompleteCurveParams (F p))
    {A : F p × F p} (hA : c.onCurve A) :
    (c.edSMul A 4).1 ≠ 0 ↔ c.edSMul A 8 ≠ edId := by
  set Q := c.edSMul A 4
  have hQ : c.onCurve Q := c.edSMul_onCurve hA 4
  have hQ8 : c.edSMul A 8 = c.edDbl Q := by
    rw [edDbl_eq_edSMul_two c Q, ← c.edSMul_mul hA]
  rw [hQ8]
  rcases Q with ⟨x, y⟩
  constructor
  · intro hx hEq
    have hden := c.edAdd_denoms_ne_zero hQ hQ
    have hEqX := congrArg Prod.fst hEq
    have hEqY := congrArg Prod.snd hEq
    simp only [CurveParams.edDbl, CurveParams.edAdd, edId] at hEqX hEqY
    have hnumX : x * y + y * x = 0 := (div_eq_zero_iff.mp hEqX).resolve_right hden.1
    have h2xy : (2 : F p) * x * y = 0 := by linear_combination hnumX
    have hy0 : y = 0 := by
      rcases mul_eq_zero.mp h2xy with h2x | hy
      · rcases mul_eq_zero.mp h2x with h2 | hx0
        · exact absurd h2 c.h2
        · exact absurd hx0 hx
      · exact hy
    have hax2 : c.a * x ^ 2 = 1 := by
      simp only [CurveParams.onCurve, hy0] at hQ
      linear_combination hQ
    rw [hy0] at hEqY
    have hneg1 : (-1 : F p) = 1 := by
      have h1 : (0 * 0 - c.a * x * x) / (1 - c.d * x * x * 0 * 0) = -1 := by
        have hnum : 0 * 0 - c.a * x * x = -1 := by linear_combination -hax2
        rw [hnum]
        ring
      rw [h1] at hEqY
      exact hEqY
    exact c.h2 (by linear_combination -hneg1)
  · intro hne hx0
    dsimp only at hx0
    apply hne
    have hy2 : y ^ 2 = 1 := by
      simp only [CurveParams.onCurve, hx0] at hQ
      linear_combination hQ
    simp only [CurveParams.edDbl, CurveParams.edAdd, hx0, edId, Prod.mk.injEq]
    constructor
    · simp
    · simp only [mul_zero, zero_mul, sub_zero, div_one]
      linear_combination hy2

private lemma fromBits_fieldToBits_val_lt {n : ℕ} {x : F p} (hx : x.val < 2 ^ n)
    (hp2 : 2 < p) :
    fromBits ((fieldToBits n x).map ZMod.val) = x.val := by
  have h1 : (fieldToBits n x).map ZMod.val = toBits n x.val := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map, getElem_fieldToBits, toBits, Vector.getElem_mapRange]
    have hlt : x.val / 2 ^ i % 2 < p := by omega
    rw [Nat.shiftRight_eq_div_pow, ZMod.val_natCast_of_lt hlt, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i) with h | h <;> simp [h]
  rw [h1, fromBits_toBits hx]

private lemma fieldToBits_isBool_aux {n : ℕ} (x : F p) :
    ∀ i (_ : i < n), IsBool (fieldToBits n x)[i] := by
  intro i hi
  rw [getElem_fieldToBits]
  rcases Nat.mod_two_eq_zero_or_one (x.val >>> i) with h | h <;> simp [IsBool, h]

private lemma fromBits_padZeroRight {n m : ℕ} (hnm : n ≤ m) (v : Vector (F p) n) :
    fromBits ((Vector.ofFn fun (i : Fin m) =>
      if h : i.val < n then v[i.val]'h else (0 : F p)).map ZMod.val) =
      fromBits (v.map ZMod.val) := by
  have hfold : ∀ (k : ℕ) (f : ℕ → ℕ),
      Fin.foldl k (fun acc (i : Fin k) => acc + f i.val) 0 = ∑ i ∈ Finset.range k, f i := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
  unfold fromBits
  have hL : Fin.foldl m (fun acc (i : Fin m) =>
      acc + ((Vector.ofFn fun (j : Fin m) =>
        if h : j.val < n then v[j.val]'h else (0 : F p)).map ZMod.val)[i.val] * 2 ^ i.val) 0 =
      ∑ i ∈ Finset.range m, (if h : i < n then (v[i]'h).val else 0) * 2 ^ i := by
    rw [← hfold m (fun i => (if h : i < n then (v[i]'h).val else 0) * 2 ^ i)]
    congr 1; funext acc i
    simp only [Vector.getElem_map, Vector.getElem_ofFn]
    split_ifs <;> simp
  have hR : Fin.foldl n (fun acc (i : Fin n) =>
      acc + (v.map ZMod.val)[i.val] * 2 ^ i.val) 0 =
      ∑ i ∈ Finset.range n, (if h : i < n then (v[i]'h).val else 0) * 2 ^ i := by
    rw [← hfold n (fun i => (if h : i < n then (v[i]'h).val else 0) * 2 ^ i)]
    congr 1; funext acc i
    simp [i.isLt]
  rw [hL, hR]
  symm
  apply Finset.sum_subset (Finset.range_mono hnm)
  intro i _ hni
  simp only [Finset.mem_range] at hni
  simp [hni]

private lemma fromBits_prefix_of_suffix_zero {n m : ℕ} (hnm : n ≤ m) (v : Vector (F p) m)
    (hsuf : ∀ i (hi : i < m), n ≤ i → v[i] = 0) :
    fromBits ((Vector.ofFn fun (i : Fin n) => v[i.val]'(by omega)).map ZMod.val) =
      fromBits (v.map ZMod.val) := by
  have heq : v = Vector.ofFn fun (i : Fin m) =>
      if h : i.val < n then (Vector.ofFn fun (j : Fin n) => v[j.val]'(by omega))[i.val]'h else 0 := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn]
    split_ifs with h
    · rfl
    · exact hsuf i hi (by omega)
  conv_rhs => rw [heq]
  exact (fromBits_padZeroRight hnm (Vector.ofFn fun (j : Fin n) => v[j.val]'(by omega))).symm

private lemma pointToBits_injective (c : CompleteCurveParams (F p)) {nBits : ℕ}
    (hn255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits) {P Q : F p × F p}
    (hP : c.onCurve P) (hQ : c.onCurve Q) (hEq : pointToBits nBits P = pointToBits nBits Q) :
    P = Q := by
  have hp2 : 2 < p := by
    have hp := (inferInstance : Fact p.Prime).elim
    by_contra hle
    have hp2' : p = 2 := by have := hp.two_le; omega
    exact c.h2 (by subst hp2'; rfl)
  have hy_eq : P.2 = Q.2 := by
    have hbits_y : fieldToBits nBits P.2 = fieldToBits nBits Q.2 := by
      apply Vector.ext; intro i hi
      have hi' := congrArg (fun v => v[i]'(by omega)) hEq
      simp only [pointToBits, Vector.getElem_ofFn, hi, ↓reduceDIte] at hi'
      exact hi'
    have h2 := congrArg (fun v => fromBits (v.map ZMod.val)) hbits_y
    rw [fromBits_fieldToBits_val_lt (lt_trans (ZMod.val_lt _) hp_lt) hp2,
      fromBits_fieldToBits_val_lt (lt_trans (ZMod.val_lt _) hp_lt) hp2] at h2
    exact ZMod.val_injective p h2
  have hx_sq : P.1 ^ 2 = Q.1 ^ 2 := by
    simp only [CurveParams.onCurve] at hP hQ
    rw [hy_eq] at hP
    have hcoef : c.a - c.d * Q.2 ^ 2 ≠ 0 := by
      intro hc
      have h1' : Q.2 ^ 2 = 1 := by linear_combination hQ - Q.1 ^ 2 * hc
      have hsq_d : IsSquare c.d := by
        rcases c.a_square with ⟨r, hr⟩
        have hd_eq : c.d = c.a := by linear_combination -hc - c.d * h1'
        exact ⟨r, by rw [hd_eq, hr]⟩
      exact c.d_nonsquare hsq_d
    have hmul : (c.a - c.d * Q.2 ^ 2) * (P.1 ^ 2 - Q.1 ^ 2) = 0 := by
      linear_combination hP - hQ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)
  have hx_eq : P.1 = Q.1 := by
    have hdiff : (P.1 - Q.1) * (P.1 + Q.1) = 0 := by linear_combination hx_sq
    rcases mul_eq_zero.mp hdiff with hpos | hneg
    · exact sub_eq_zero.mp hpos
    · have hsign := congrArg (fun v => v[255]'(by decide)) hEq
      have hge : ¬ (255 < nBits) := by omega
      simp only [pointToBits, Vector.getElem_ofFn, hge, ↓reduceDIte, lt_self_iff_false,
        ↓reduceIte] at hsign
      have hneg_eq : P.1 = -Q.1 := eq_neg_of_add_eq_zero_left hneg
      by_cases hz : Q.1 = 0
      · rw [hneg_eq, hz, neg_zero]
      · have hv_neg : (-Q.1).val = p - Q.1.val := by rw [ZMod.neg_val]; simp [hz]
        have hv_pos : 0 < Q.1.val := Nat.pos_of_ne_zero (fun h => hz ((ZMod.val_eq_zero _).mp h))
        have hv_lt : Q.1.val < p := ZMod.val_lt _
        have hp_odd : p % 2 = 1 := by
          have hp := (inferInstance : Fact p.Prime).elim
          have hne2 : p ≠ 2 := fun h => c.h2 (by subst h; rfl)
          obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne2
          omega
        rw [hneg_eq, hv_neg] at hsign
        by_cases hlt_half : (p - 1) / 2 < Q.1.val
        · have hng : ¬ ((p - 1) / 2 < p - Q.1.val) := by omega
          simp only [hlt_half, hng, ↓reduceIte] at hsign
          exact absurd hsign.symm one_ne_zero
        · have hgt : (p - 1) / 2 < p - Q.1.val := by omega
          simp only [hlt_half, hgt, ↓reduceIte] at hsign
          exact absurd hsign one_ne_zero
  exact Prod.ext hx_eq hy_eq

/-! ## 5-Input Hash Adapters for Field-Based EdDSA Verifiers -/

/-- Bundled 5-input field hash circuit with closed-form elaboration metadata,
unifying Poseidon(5), MultiMiMC7(5, 91), and MiMCSponge(5, 220, 1). -/
structure Hash5Circuit (p : ℕ) [Fact p.Prime] where
  fn : Vector (F p) 5 → F p
  circuit : FormalCircuit (F p) (fields 5) field
  assumptions_eq : circuit.Assumptions = fun _ => True
  spec_eq : circuit.Spec = fun xs out => out = fn xs
  channels_eq : circuit.channelsWithRequirements = []
  len : ℕ
  outIdx : ℕ
  outIdx_lt : outIdx < len
  localLength_eq : ∀ inp, circuit.elaborated.localLength inp = len
  output_eq : ∀ inp i₀, circuit.elaborated.output inp i₀ = var { index := i₀ + outIdx }

/-- Normalize any `Hash5Circuit` into a `FormalCircuit` with closed-form `localLength` and `output`. -/
def Hash5Circuit.toFormalCircuit (h : Hash5Circuit p) : FormalCircuit (F p) (fields 5) field :=
  let elab' : ElaboratedCircuit (F p) (fields 5) field h.circuit.main :=
    h.circuit.elaborated.withData {
      localLength := fun _ => h.len
      output := fun _ i₀ => var { index := i₀ + h.outIdx }
    } ⟨h.localLength_eq, h.output_eq, List.Subset.refl _⟩
  { h.circuit with
    elaborated := elab'
    Assumptions := fun _ => True
    Spec := fun xs out => out = h.fn xs
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have hl := h.circuit.requirementsChannelsLawful inp ofs
      rw [h.channels_eq] at hl
      exact hl
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : h.circuit.Assumptions inp := by rw [h.assumptions_eq]; exact ha
      have hs := h.circuit.soundness ofs env iv inp hin ha' hc
      rw [h.spec_eq] at hs
      have hout_eq : elab'.output iv ofs = h.circuit.elaborated.output iv ofs := by
        rw [← elab'.output_eq, h.circuit.elaborated.output_eq]
      rw [hout_eq]
      exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : h.circuit.Assumptions inp := by rw [h.assumptions_eq]; exact ha
      exact h.circuit.completeness ofs env iv henv inp hin ha' }

/-- Poseidon(5) hash adapter for any prime field `F p` and optimized width-6 parameters. -/
def hash5Poseidon (params : Specs.PoseidonOptimized.Params p 6) : Hash5Circuit p where
  fn := Specs.PoseidonOptimized.poseidon params
  circuit := Poseidon.circuit params
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  len := 193 + params.nPartial * 10
  outIdx := 192 + params.nPartial * 10
  outIdx_lt := by omega
  localLength_eq := fun _ => by
    change 6 + (3 * (6 * 3 + 6) + (6 * 3 + 6 + (params.nPartial * 10 + (3 * (6 * 3 + 6) + (6 * 3 + 1))))) =
      193 + params.nPartial * 10
    omega
  output_eq := fun _ i₀ => by
    change var { index := i₀ + 6 + 3 * (6 * 3 + 6) + (6 * 3 + 6) + params.nPartial * 10 +
      3 * (6 * 3 + 6) + 6 * 3 } = var { index := i₀ + (192 + params.nPartial * 10) }
    congr 2; omega

/- MultiMiMC7(5, 91) with `k = 0` wrapped as a 5-input field hash circuit. -/
namespace EdDSAMiMCHash

def main (xs : Var (fields 5) (F p)) : Circuit (F p) (Var field (F p)) :=
  MultiMiMC7.circuit91 5 { ins := xs, k := 0 }

def Spec (xs : Vector (F p) 5) (out : F p) : Prop :=
  out = Specs.MiMC.multiMiMC7 (Specs.MiMC.mimc7Constants p) xs 0

instance elaborated : ElaboratedCircuit (F p) (fields 5) field (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 1825
    output _ i₀ := var { index := i₀ + 1824 }
  } using by
    refine ⟨fun _ => rfl, fun _ i₀ => ?_, List.Subset.refl _⟩
    change var { index := i₀ + (5 - 1) * (91 * 4 + 1) + 91 * 4 } = var { index := i₀ + 1824 }
    congr 2

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start [MultiMiMC7.circuit91, MultiMiMC7.circuit, MultiMiMC7.Spec]
  have h1824 : i₀ + 1824 = i₀ + (5 - 1) * (91 * 4 + 1) + 91 * 4 := by omega
  rw [h1824]
  exact h_holds

theorem completeness : Completeness (F p) (main (p := p)) (fun _ => True) := by
  circuit_proof_start [MultiMiMC7.circuit91, MultiMiMC7.circuit]

def circuit : FormalCircuit (F p) (fields 5) field where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by
    computable_witnesses [MultiMiMC7.circuit91, MultiMiMC7.circuit]

end EdDSAMiMCHash

/-- MultiMiMC7(5, 91) (`k = 0`) hash adapter for `EdDSAMiMCVerifier`. -/
def hash5MiMC : Hash5Circuit p where
  fn xs := Specs.MiMC.multiMiMC7 (Specs.MiMC.mimc7Constants p) xs 0
  circuit := EdDSAMiMCHash.circuit
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  len := 1825
  outIdx := 1824
  outIdx_lt := by decide
  localLength_eq _ := rfl
  output_eq _ _ := rfl

/- MiMCSponge(5, 220, 1) with `k = 0` wrapped as a 5-input field hash circuit. -/
namespace EdDSAMiMCSpongeHash

def main (xs : Var (fields 5) (F p)) : Circuit (F p) (Var field (F p)) := do
  let outs ← MiMCSponge.circuit220 5 1 { ins := xs, k := 0 }
  return outs[0]

def Spec (xs : Vector (F p) 5) (out : F p) : Prop :=
  out = (Specs.MiMC.mimcSponge (Specs.MiMC.mimcSpongeConstants p) xs 0 : Vector (F p) 1)[0]

instance elaborated : ElaboratedCircuit (F p) (fields 5) field (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 4400
    output _ i₀ := var { index := i₀ + 4398 }
  } using by
    refine ⟨fun _ => ?_, fun _ i₀ => ?_, List.Subset.refl _⟩
    · change 5 * (220 * 4) + MiMCSponge.Squeeze.squeezeLen 220 1 = 4400
      simp [MiMCSponge.Squeeze.squeezeLen]
    · change (MiMCSponge.Squeeze.squeezeOut 220 1
        (var { index := i₀ + (5 - 1) * (220 * 4) + (220 - 1) * 4 + 2 })
        (i₀ + 5 * (220 * 4)))[0] = var { index := i₀ + 4398 }
      simp only [MiMCSponge.Squeeze.squeezeOut, Vector.getElem_mapFinRange, ↓reduceIte]

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start [MiMCSponge.circuit220, MiMCSponge.circuit, MiMCSponge.Spec,
    MiMCSponge.Squeeze.squeezeOut]
  have h0 := congrArg (fun v => v[0]'(by decide)) h_holds
  simp only [Vector.getElem_mapFinRange] at h0
  have h4398 : i₀ + 4398 = i₀ + (5 - 1) * (220 * 4) + (220 - 1) * 4 + 2 := by omega
  rw [h4398]
  exact h0

theorem completeness : Completeness (F p) (main (p := p)) (fun _ => True) := by
  circuit_proof_start [MiMCSponge.circuit220, MiMCSponge.circuit]

def circuit : FormalCircuit (F p) (fields 5) field where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by
    computable_witnesses [MiMCSponge.circuit220, MiMCSponge.circuit,
      MiMCSponge.Squeeze.squeezeLen, MiMCSponge.Squeeze.squeezeOut]

end EdDSAMiMCSpongeHash

/-- MiMCSponge(5, 220, 1) (`k = 0`) hash adapter for `EdDSAMiMCSpongeVerifier`. -/
def hash5MiMCSponge : Hash5Circuit p where
  fn xs := (Specs.MiMC.mimcSponge (Specs.MiMC.mimcSpongeConstants p) xs 0 : Vector (F p) 1)[0]
  circuit := EdDSAMiMCSpongeHash.circuit
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  len := 4400
  outIdx := 4398
  outIdx_lt := by decide
  localLength_eq _ := rfl
  output_eq _ _ := rfl

/-! ## Shared EdDSA Subcircuits -/

/- Cofactor-clearing `[8] A` multiplication and non-identity indicator (`isZ = 1 ↔ [8] A = edId`). -/
namespace EdDSAMul8

structure Outputs (F : Type) where
  a8X : F
  a8Y : F
  isZ : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p))
    (input : Var fieldPair (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let dbl1 ← BabyDbl.circuit c input
  let dbl2 ← BabyDbl.circuit c dbl1
  let dbl3 ← BabyDbl.circuit c dbl2
  let isZ ← IsZero.circuit dbl2.1
  return ⟨dbl3.1, dbl3.2, isZ⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : F p × F p) : Prop :=
  c.onCurve input

def Spec (c : CompleteCurveParams (F p)) (input : F p × F p) (output : Outputs (F p)) : Prop :=
  (output.a8X, output.a8Y) = c.edSMul input 8 ∧
  c.onCurve (output.a8X, output.a8Y) ∧
  output.isZ = if c.edSMul input 8 = edId then 1 else 0

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) fieldPair Outputs (main c) := by
  elaborate_circuit_with {
    localLength _ := 20
    output _ i₀ := ⟨var { index := i₀ + 16 }, var { index := i₀ + 17 }, var { index := i₀ + 19 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [BabyDbl.circuit, BabyDbl.Assumptions, BabyDbl.Spec, IsZero.circuit]
  obtain ⟨hd1, hd2, hd3, hIsZ⟩ := h_holds
  obtain ⟨h1, h1c⟩ := hd1 h_assumptions
  obtain ⟨h2, h2c⟩ := hd2 h1c
  obtain ⟨h3, _⟩ := hd3 h2c
  have h4 : (env.get (i₀ + 6 + 1 + 1 + 1 + 1), env.get (i₀ + 6 + 5)) =
      c.edSMul input 4 := by
    rw [h2, h1, edDbl_two_eq_edSMul_four c h_assumptions]
  have h8 : (env.get (i₀ + 16), env.get (i₀ + 17)) = c.edSMul input 8 := by
    have hi1 : i₀ + 16 = i₀ + 6 + 6 + 1 + 1 + 1 + 1 := by omega
    have hi2 : i₀ + 17 = i₀ + 6 + 6 + 5 := by omega
    rw [hi1, hi2, h3, h2, h1, edDbl_three_eq_edSMul_eight c h_assumptions]
  have h4x := congrArg Prod.fst h4; dsimp only at h4x
  have h19 : i₀ + 19 = i₀ + 6 + 6 + 6 + 1 := by omega
  have hiff : (c.edSMul input 4).1 = 0 ↔ c.edSMul input 8 = edId := by
    have h := edSMul_four_x_ne_zero_iff_eight_ne_edId c h_assumptions
    tauto
  refine ⟨h8, by rw [h8]; exact c.edSMul_onCurve h_assumptions 8, ?_⟩
  rw [h19, hIsZ, h4x]
  by_cases hzero : c.edSMul input 8 = edId
  · have hx0 : (c.edSMul input 4).1 = 0 := hiff.mpr hzero
    simp [hx0, hzero]
  · have hxne : (c.edSMul input 4).1 ≠ 0 := fun h => hzero (hiff.mp h)
    simp [hxne, hzero]

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [BabyDbl.circuit, BabyDbl.Assumptions, BabyDbl.Spec, IsZero.circuit]
  obtain ⟨hd1, hd2, _, _⟩ := h_env
  obtain ⟨h1, h1c⟩ := hd1 h_assumptions
  obtain ⟨h2, h2c⟩ := hd2 h1c
  exact ⟨h_assumptions, h1c, h2c⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) fieldPair Outputs where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [BabyDbl.circuit, IsZero.circuit]

end EdDSAMul8

/- Computes the EdDSA right-hand side `R8 + [h] A8` via `EscalarMulAny(nBits)` + `BabyAdd`. -/
namespace EdDSAVerifyRight

structure Inputs (nBits : ℕ) (F : Type) where
  hBits : Vector F nBits
  A8x : F
  A8y : F
  R8x : F
  R8y : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p) (nBits : ℕ)
    (h148 : ¬ nBits ≤ 148) (hn296 : nBits ≤ 296)
    (input : Var (Inputs nBits) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let mulAny ← EscalarMulAny.TwoSeg.circuit c base8 nBits 148 (by decide) rfl h148 hn296
    ⟨input.hBits, input.A8x, input.A8y⟩
  BabyAdd.circuit c ⟨(input.R8x, input.R8y), mulAny⟩

def Assumptions (c : CompleteCurveParams (F p)) (base8 : F p × F p) (nBits : ℕ)
    (input : Inputs nBits (F p)) : Prop :=
  (∀ i (_ : i < nBits), IsBool input.hBits[i]) ∧
  c.onCurve (input.A8x, input.A8y) ∧
  (input.A8x = 0 → input.A8y = 1) ∧
  (input.A8x ≠ 0 → EscalarMulAny.ValidBase c nBits (input.A8x, input.A8y)) ∧
  EscalarMulAny.ValidBase c nBits base8 ∧
  c.onCurve (input.R8x, input.R8y)

def Spec (c : CompleteCurveParams (F p)) (nBits : ℕ)
    (input : Inputs nBits (F p)) (output : F p × F p) : Prop :=
  output = c.edAdd (input.R8x, input.R8y)
    (c.edSMul (input.A8x, input.A8y) (fromBits (input.hBits.map ZMod.val)))

def outBase (nBits : ℕ) : ℕ :=
  1339 + (6 + (2 + 9 * (EscalarMulAny.lastSegLen nBits - 1) + 10) + 6) + 2 + 4

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p) (nBits : ℕ)
    (h148 : ¬ nBits ≤ 148) (hn296 : nBits ≤ 296) :
    ElaboratedCircuit (F p) (Inputs nBits) fieldPair (main c base8 nBits h148 hn296) := by
  elaborate_circuit_with {
    localLength _ := outBase nBits + 2
    output _ i₀ := (var { index := i₀ + outBase nBits }, var { index := i₀ + outBase nBits + 1 })
  } using by
    simp +arith only [circuit_norm, outBase]

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p) (nBits : ℕ)
    (h148 : ¬ nBits ≤ 148) (hn296 : nBits ≤ 296) :
    Soundness (F p) (main c base8 nBits h148 hn296)
      (Assumptions c base8 nBits) (Spec c nBits) := by
  circuit_proof_start [EscalarMulAny.TwoSeg.circuit, EscalarMulAny.Assumptions,
    EscalarMulAny.Spec, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  obtain ⟨hb, hA8c, hA8z, hA8v, hbv, hR8c⟩ := h_assumptions
  obtain ⟨hmul, hadd⟩ := h_holds
  have hm := hmul ⟨hb, hA8c, hA8z, hA8v, hbv⟩
  obtain ⟨ha, _⟩ := hadd ⟨hR8c, by rw [hm]; exact c.edSMul_onCurve hA8c _⟩
  rw [hm] at ha
  have h1 : i₀ + outBase nBits =
      i₀ + (4 + (2 + 9 * (148 - 1) + 10) + (6 + (2 + 9 * (EscalarMulAny.lastSegLen nBits - 1) + 10) + 6) + 2) +
        1 + 1 + 1 + 1 := by
    unfold outBase; omega
  have h2 : i₀ + outBase nBits + 1 =
      i₀ + (4 + (2 + 9 * (148 - 1) + 10) + (6 + (2 + 9 * (EscalarMulAny.lastSegLen nBits - 1) + 10) + 6) + 2) + 5 := by
    unfold outBase; omega
  rw [h2, h1]
  exact ha

theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p) (nBits : ℕ)
    (h148 : ¬ nBits ≤ 148) (hn296 : nBits ≤ 296) :
    Completeness (F p) (main c base8 nBits h148 hn296) (Assumptions c base8 nBits) := by
  circuit_proof_start [EscalarMulAny.TwoSeg.circuit, EscalarMulAny.Assumptions,
    EscalarMulAny.Spec, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  obtain ⟨hb, hA8c, hA8z, hA8v, hbv, hR8c⟩ := h_assumptions
  obtain ⟨hmul, _⟩ := h_env
  have hm := hmul ⟨hb, hA8c, hA8z, hA8v, hbv⟩
  exact ⟨⟨hb, hA8c, hA8z, hA8v, hbv⟩, ⟨hR8c, by rw [hm]; exact c.edSMul_onCurve hA8c _⟩⟩

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p) (nBits : ℕ)
    (h148 : ¬ nBits ≤ 148) (hn296 : nBits ≤ 296) :
    FormalCircuit (F p) (Inputs nBits) fieldPair where
  main := main c base8 nBits h148 hn296
  elaborated := elaborated c base8 nBits h148 hn296
  Assumptions := Assumptions c base8 nBits
  Spec := Spec c nBits
  soundness := soundness c base8 nBits h148 hn296
  completeness := completeness c base8 nBits h148 hn296
  computableWitnesses := by
    computable_witnesses [EscalarMulAny.TwoSeg.circuit, BabyAdd.circuit]

end EdDSAVerifyRight

/- Decomposes field scalar `S` to `nS` bits and computes `overOrder = (S ≥ subgroupOrder)`. -/
namespace EdDSASFieldBits

structure Outputs (nS : ℕ) (F : Type) where
  sBits : Vector F nS
  overOrder : F
deriving ProvableStruct

/-- Zero-pad an `nS`-bit vector up to `nBits` bits (e.g. `253 → 254` for BN254, `254 → 255` for BLS12-381). -/
def padBits (nS nBits : ℕ) (bits : Vector (Expression (F p)) nS) :
    Vector (Expression (F p)) nBits :=
  Vector.ofFn fun (i : Fin nBits) =>
    if h : i.val < nS then bits[i.val]'h else 0

@[local computable_witnesses_law]
private lemma eval_padBits (nS nBits : ℕ) (bits : Vector (Expression (F p)) nS)
    (env : Environment (F p)) :
    eval env (padBits nS nBits bits) =
      Vector.ofFn fun (i : Fin nBits) =>
        if h : i.val < nS then (eval env bits)[i.val]'h else 0 := by
  apply Vector.ext; intro i hi
  simp only [padBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · simp [Expression.eval]

def main (nS nBits subgroupOrder : ℕ)
    (hnS_lt_p : 2 ^ nS < p) (hnBits_pos : 0 < nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (S : Var field (F p)) : Circuit (F p) (Var (Outputs nS) (F p)) := do
  let sBits ← Num2Bits.circuit nS hnS_lt_p S
  let compOut ← CompConstant.circuitN nBits hnBits_pos hp_sum (subgroupOrder - 1) hsub_lt
    (padBits nS nBits sBits)
  return ⟨sBits, compOut⟩

def ProverAssumptions (nS : ℕ) (S : F p) : Prop :=
  S.val < 2 ^ nS

def Spec (nS subgroupOrder : ℕ) (S : F p) (output : Outputs nS (F p)) : Prop :=
  S.val < 2 ^ nS ∧
  output.sBits = fieldToBits nS S ∧
  output.overOrder = if S.val < subgroupOrder then 0 else 1

def compOutIdx (nBits : ℕ) : ℕ :=
  CompConstant.numPairs nBits + 1 + CompConstant.sumBits (CompConstant.numPairs nBits)

instance elaborated (nS nBits subgroupOrder : ℕ)
    (hnS_lt_p : 2 ^ nS < p) (hnBits_pos : 0 < nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    ElaboratedCircuit (F p) field (Outputs nS)
      (main nS nBits subgroupOrder hnS_lt_p hnBits_pos hp_sum hsub_lt) := by
  elaborate_circuit_with {
    localLength _ := nS + compOutIdx nBits + 1
    output _ i₀ := ⟨Vector.mapRange nS fun i => var { index := i₀ + i },
      var { index := i₀ + nS + compOutIdx nBits }⟩
  } using by
    simp +arith only [circuit_norm, compOutIdx]

theorem soundness (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnBits_pos : 0 < nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit.Soundness (F p)
      (main nS nBits subgroupOrder hnS_lt_p hnBits_pos hp_sum hsub_lt)
      (fun _ _ => True) (fun S output _ => Spec nS subgroupOrder S output) := by
  circuit_proof_start [Num2Bits.circuit, CompConstant.circuitN]
  have hp2 : 2 < p := by
    have : 2 ≤ 2 ^ nS := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ nS := Nat.pow_le_pow_right (by decide) hnS_pos
    omega
  obtain ⟨hS_bits, hComp⟩ := h_holds
  have hS_lt : input.val < 2 ^ nS := hS_bits.1
  have hS_eq : (Vector.mapRange nS fun i => env.get (i₀ + i)) = fieldToBits nS input := hS_bits.2
  have hPad_eval : eval env (padBits (p := p) nS nBits (Vector.mapRange nS fun i => var { index := i₀ + i })) =
      Vector.ofFn fun (i : Fin nBits) =>
        if h : i.val < nS then (fieldToBits nS input)[i.val]'h else 0 := by
    rw [eval_padBits]
    apply Vector.ext; intro i hi
    simp only [Vector.getElem_ofFn]
    split_ifs with h
    · have hbi := congrArg (fun v => v[i]'h) hS_eq
      simp only [eval_fields, Vector.getElem_map, Vector.getElem_mapRange, Expression.eval] at hbi ⊢
      exact hbi
    · rfl
  have hPad_bool : ∀ i (_ : i < nBits),
      (eval env (padBits (p := p) nS nBits (Vector.mapRange nS fun i => var { index := i₀ + i })))[i] = 0 ∨
      (eval env (padBits (p := p) nS nBits (Vector.mapRange nS fun i => var { index := i₀ + i })))[i] = 1 := by
    rw [hPad_eval]; intro i hi
    simp only [Vector.getElem_ofFn]
    split_ifs with h
    · exact fieldToBits_isBool_aux input i h
    · exact Or.inl rfl
  have hComp' := hComp hPad_bool
  rw [hPad_eval, fromBits_padZeroRight hnS_le, fromBits_fieldToBits_val_lt hS_lt hp2] at hComp'
  refine ⟨hS_lt, hS_eq, ?_⟩
  have hidx : i₀ + nS + compOutIdx nBits =
      i₀ + nS + CompConstant.numPairs nBits + 1 + CompConstant.sumBits (CompConstant.numPairs nBits) := by
    unfold compOutIdx; omega
  rw [hidx, hComp']
  by_cases hlt : input.val < subgroupOrder
  · have hng : ¬ (input.val > subgroupOrder - 1) := by omega
    simp [hlt, hng]
  · have hgt : input.val > subgroupOrder - 1 := by omega
    simp [hlt, hgt]

theorem completeness (nS nBits subgroupOrder : ℕ)
    (hnS_lt_p : 2 ^ nS < p) (hnBits_pos : 0 < nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit.Completeness (F p)
      (main nS nBits subgroupOrder hnS_lt_p hnBits_pos hp_sum hsub_lt)
      (fun S _ _ => ProverAssumptions nS S) (fun _ _ _ => True) := by
  circuit_proof_start [Num2Bits.circuit, CompConstant.circuitN]
  obtain ⟨hS_bits, _⟩ := h_env
  have hS_eq : (Vector.mapRange nS fun i => env.get (i₀ + i)) = fieldToBits nS input :=
    (hS_bits h_assumptions).2
  refine ⟨h_assumptions, ?_⟩
  intro i hi
  simp only [eval_padBits, Vector.getElem_ofFn]
  split_ifs with h
  · have hbi := congrArg (fun v => v[i]'h) hS_eq
    simp only [eval_fields, Vector.getElem_map, Vector.getElem_mapRange, Expression.eval] at hbi ⊢
    rw [hbi]
    exact fieldToBits_isBool_aux input i h
  · exact Or.inl rfl

def circuit (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnBits_pos : 0 < nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit (F p) field (Outputs nS) where
  main := main nS nBits subgroupOrder hnS_lt_p hnBits_pos hp_sum hsub_lt
  elaborated := elaborated nS nBits subgroupOrder hnS_lt_p hnBits_pos hp_sum hsub_lt
  ProverAssumptions S _ _ := ProverAssumptions nS S
  Spec S output _ := Spec nS subgroupOrder S output
  soundness := soundness nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnBits_pos hp_sum hsub_pos hsub_lt
  completeness := completeness nS nBits subgroupOrder hnS_lt_p hnBits_pos hp_sum hsub_lt
  computableWitnesses := by
    computable_witnesses [Num2Bits.circuit, CompConstant.circuitN, padBits]

end EdDSASFieldBits

/- Computes challenge bits `Num2Bits_strict(hash5(R8x, R8y, Ax, Ay, M))`. -/
namespace EdDSAFieldChallenge

def main (nBits : ℕ) (hnBits_pos : 0 < nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hash5 : Hash5Circuit p) (xs : Var (fields 5) (F p)) :
    Circuit (F p) (Var (fields nBits) (F p)) := do
  let h ← hash5.toFormalCircuit xs
  Num2Bits_strict.circuitN nBits hnBits_pos hp_lt hp_sum h

def Spec (nBits : ℕ) (H : Vector (F p) 5 → F p)
    (xs : Vector (F p) 5) (output : Vector (F p) nBits) : Prop :=
  output = fieldToBits nBits (H xs)

instance elaborated (nBits : ℕ) (hnBits_pos : 0 < nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hash5 : Hash5Circuit p) :
    ElaboratedCircuit (F p) (fields 5) (fields nBits)
      (main nBits hnBits_pos hp_lt hp_sum hash5) := by
  elaborate_circuit_with {
    localLength _ := hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1
    output _ i₀ := Vector.mapRange nBits fun i => var { index := i₀ + hash5.len + i }
  } using by
    simp +arith only [circuit_norm, EdDSASFieldBits.compOutIdx]

theorem soundness (nBits : ℕ) (hnBits_pos : 0 < nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hash5 : Hash5Circuit p) :
    Soundness (F p) (main nBits hnBits_pos hp_lt hp_sum hash5)
      (fun _ => True) (Spec nBits hash5.fn) := by
  circuit_proof_start [Hash5Circuit.toFormalCircuit, Num2Bits_strict.circuitN]
  obtain ⟨hh, hbits⟩ := h_holds
  rw [hbits, hh]

theorem completeness (nBits : ℕ) (hnBits_pos : 0 < nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hash5 : Hash5Circuit p) :
    Completeness (F p) (main nBits hnBits_pos hp_lt hp_sum hash5) (fun _ => True) := by
  circuit_proof_start [Hash5Circuit.toFormalCircuit, Num2Bits_strict.circuitN]

def circuit (nBits : ℕ) (hnBits_pos : 0 < nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hash5 : Hash5Circuit p) :
    FormalCircuit (F p) (fields 5) (fields nBits) where
  main := main nBits hnBits_pos hp_lt hp_sum hash5
  elaborated := elaborated nBits hnBits_pos hp_lt hp_sum hash5
  Spec := Spec nBits hash5.fn
  soundness := soundness nBits hnBits_pos hp_lt hp_sum hash5
  completeness := completeness nBits hnBits_pos hp_lt hp_sum hash5
  computableWitnesses := by
    have hltH : hash5.outIdx < hash5.len := hash5.outIdx_lt
    computable_witnesses [Hash5Circuit.toFormalCircuit, Num2Bits_strict.circuitN]

end EdDSAFieldChallenge

/-! ## Generic Field-Hash EdDSA Verifier (`EdDSAPoseidonVerifier`, `EdDSAMiMCVerifier`, `EdDSAMiMCSpongeVerifier`) -/

namespace EdDSAFieldVerifier

variable [Fact (p > 2)]

structure Inputs (F : Type) where
  enabled : F
  Ax : F
  Ay : F
  S : F
  R8x : F
  R8y : F
  M : F
deriving ProvableStruct

/-- Optionally multiply a check expression `x` by `enabled` when `gateChecks = true`. -/
def gateExpr (gateChecks : Bool) (x enabled : Expression (F p)) : Expression (F p) :=
  if gateChecks then x * enabled else x

omit [Fact (p > 2)] in
@[local computable_witnesses_law]
private lemma eval_gateExpr (gateChecks : Bool) (x enabled : Expression (F p))
    (env : Environment (F p)) :
    (gateExpr gateChecks x enabled).eval env =
      if gateChecks then x.eval env * enabled.eval env else x.eval env := by
  cases gateChecks <;> simp [gateExpr, Expression.eval]

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (hash5 : Hash5Circuit p) (gateChecks : Bool)
    (input : Var Inputs (F p)) : Circuit (F p) Unit := do
  let sRes ← EdDSASFieldBits.circuit nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnBits_pos
    hp_sum hsub_pos hsub_lt input.S
  gateExpr gateChecks sRes.overOrder input.enabled === 0
  let hBits ← EdDSAFieldChallenge.circuit nBits hnBits_pos hp_lt hp_sum hash5
    #v[input.R8x, input.R8y, input.Ax, input.Ay, input.M]
  let a8Res ← EdDSAMul8.circuit c (input.Ax, input.Ay)
  gateExpr gateChecks a8Res.isZ input.enabled === 0
  let right ← EdDSAVerifyRight.circuit c base8 nBits hnBits_gt148 hnBits_296
    ⟨hBits, a8Res.a8X, a8Res.a8Y, input.R8x, input.R8y⟩
  let left ← EscalarMulFix.circuit c base8 nS hnS_pos hnS_492 sRes.sBits
  ForceEqualIfEnabled.circuit ⟨input.enabled, (left.1, right.1)⟩
  ForceEqualIfEnabled.circuit ⟨input.enabled, (left.2, right.2)⟩

def Assumptions (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits : ℕ) (input : Inputs (F p)) : Prop :=
  let A := (input.Ax, input.Ay)
  let A8 := c.edSMul A 8
  IsBool input.enabled ∧
  c.onCurve A ∧
  c.onCurve (input.R8x, input.R8y) ∧
  EscalarMulFix.ValidBase c nS base8 ∧
  EscalarMulAny.ValidBase c nBits base8 ∧
  (A8.1 = 0 → A8.2 = 1) ∧
  (A8.1 ≠ 0 → EscalarMulAny.ValidBase c nBits A8)

def Spec (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS subgroupOrder : ℕ) (H : Vector (F p) 5 → F p) (gateChecks : Bool)
    (input : Inputs (F p)) : Prop :=
  let A := (input.Ax, input.Ay)
  let R8 := (input.R8x, input.R8y)
  let h := H #v[R8.1, R8.2, A.1, A.2, input.M]
  input.S.val < 2 ^ nS ∧
  if gateChecks then
    input.enabled = 1 →
      input.S.val < subgroupOrder ∧
      c.edSMul A 8 ≠ edId ∧
      c.edSMul base8 input.S.val = c.edAdd R8 (c.edSMul (c.edSMul A 8) h.val)
  else
    input.S.val < subgroupOrder ∧
    c.edSMul A 8 ≠ edId ∧
    (input.enabled = 1 →
      c.edSMul base8 input.S.val = c.edAdd R8 (c.edSMul (c.edSMul A 8) h.val))

def ProverAssumptions (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ) (H : Vector (F p) 5 → F p) (gateChecks : Bool)
    (input : Inputs (F p)) : Prop :=
  Assumptions c base8 nS nBits input ∧
  Spec c base8 nS subgroupOrder H gateChecks input

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (hash5 : Hash5Circuit p) (gateChecks : Bool) :
    ElaboratedCircuit (F p) Inputs unit
      (main c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
        hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks) := by
  elaborate_circuit

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (hash5 : Hash5Circuit p) (gateChecks : Bool) :
    GeneralFormalCircuit.Soundness (F p) (Output := unit)
      (main c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
        hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks)
      (fun input _ => Assumptions c base8 nS nBits input)
      (fun input _ _ => Spec c base8 nS subgroupOrder hash5.fn gateChecks input) := by
  cases gateChecks
  · circuit_proof_start [gateExpr, EdDSASFieldBits.circuit, EdDSASFieldBits.Spec,
      EdDSAFieldChallenge.circuit, EdDSAFieldChallenge.Spec,
      EdDSAMul8.circuit, EdDSAMul8.Assumptions, EdDSAMul8.Spec,
      EdDSAVerifyRight.circuit, EdDSAVerifyRight.Assumptions, EdDSAVerifyRight.Spec,
      EscalarMulFix.circuit, EscalarMulFix.Assumptions, EscalarMulFix.Spec,
      ForceEqualIfEnabled.circuit]
    have hp2 : 2 < p := (inferInstance : Fact (p > 2)).elim
    obtain ⟨_, hA_c, hR8_c, hFix_b, hAny_b, hA8_zero, hA8_valid⟩ := h_assumptions
    obtain ⟨⟨hS_lt, hS_bits, hS_over⟩, hS0, hChal, hMul8, hZ0, hRight, hLeft, hEqX, hEqY⟩ := h_holds
    have hS_sub : input_S.val < subgroupOrder := by
      rw [hS_over] at hS0
      by_contra hge
      simp only [hge, ↓reduceIte] at hS0
      exact one_ne_zero hS0
    obtain ⟨hA8_eq, hA8_c, hA8_z⟩ := hMul8 hA_c
    have hA8_ne : c.edSMul (input_Ax, input_Ay) 8 ≠ edId := by
      rw [hA8_z] at hZ0
      intro heq
      simp only [heq, ↓reduceIte] at hZ0
      exact one_ne_zero hZ0
    refine ⟨hS_lt, hS_sub, hA8_ne, fun hen1 => ?_⟩
    have hH_bool : ∀ i (_ : i < nBits),
        IsBool (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) + hash5.len + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hChal
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux _ i hi
    have hA8_x := congrArg Prod.fst hA8_eq
    have hA8_y := congrArg Prod.snd hA8_eq
    dsimp only at hA8_x hA8_y
    have hRight_eq := hRight ⟨hH_bool, hA8_c,
      by rw [hA8_x, hA8_y]; exact hA8_zero,
      by rw [hA8_x, hA8_y]; exact hA8_valid, hAny_b, hR8_c⟩
    rw [hChal, hA8_x, hA8_y,
      fromBits_fieldToBits_val_lt (lt_trans (ZMod.val_lt _) hp_lt) hp2] at hRight_eq
    have hS_bool : ∀ i (_ : i < nS), IsBool (env.get (i₀ + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hS_bits
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux input_S i hi
    have hLeft_eq := hLeft ⟨hS_bool, hFix_b⟩
    rw [hS_bits, fromBits_fieldToBits_val_lt hS_lt hp2] at hLeft_eq
    have hEqX' := hEqX (Or.inr hen1) hen1
    have hEqY' := hEqY (Or.inr hen1) hen1
    rw [← hLeft_eq, ← hRight_eq]
    exact Prod.ext hEqX' hEqY'
  · circuit_proof_start [gateExpr, EdDSASFieldBits.circuit, EdDSASFieldBits.Spec,
      EdDSAFieldChallenge.circuit, EdDSAFieldChallenge.Spec,
      EdDSAMul8.circuit, EdDSAMul8.Assumptions, EdDSAMul8.Spec,
      EdDSAVerifyRight.circuit, EdDSAVerifyRight.Assumptions, EdDSAVerifyRight.Spec,
      EscalarMulFix.circuit, EscalarMulFix.Assumptions, EscalarMulFix.Spec,
      ForceEqualIfEnabled.circuit]
    have hp2 : 2 < p := (inferInstance : Fact (p > 2)).elim
    obtain ⟨_, hA_c, hR8_c, hFix_b, hAny_b, hA8_zero, hA8_valid⟩ := h_assumptions
    obtain ⟨⟨hS_lt, hS_bits, hS_over⟩, hS0, hChal, hMul8, hZ0, hRight, hLeft, hEqX, hEqY⟩ := h_holds
    refine ⟨hS_lt, fun hen1 => ?_⟩
    have hS_sub : input_S.val < subgroupOrder := by
      rw [hS_over, hen1, mul_one] at hS0
      by_contra hge
      simp only [hge, ↓reduceIte] at hS0
      exact one_ne_zero hS0
    obtain ⟨hA8_eq, hA8_c, hA8_z⟩ := hMul8 hA_c
    have hA8_ne : c.edSMul (input_Ax, input_Ay) 8 ≠ edId := by
      rw [hA8_z, hen1, mul_one] at hZ0
      intro heq
      simp only [heq, ↓reduceIte] at hZ0
      exact one_ne_zero hZ0
    refine ⟨hS_sub, hA8_ne, ?_⟩
    have hH_bool : ∀ i (_ : i < nBits),
        IsBool (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) + hash5.len + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hChal
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux _ i hi
    have hA8_x := congrArg Prod.fst hA8_eq
    have hA8_y := congrArg Prod.snd hA8_eq
    dsimp only at hA8_x hA8_y
    have hRight_eq := hRight ⟨hH_bool, hA8_c,
      by rw [hA8_x, hA8_y]; exact hA8_zero,
      by rw [hA8_x, hA8_y]; exact hA8_valid, hAny_b, hR8_c⟩
    rw [hChal, hA8_x, hA8_y,
      fromBits_fieldToBits_val_lt (lt_trans (ZMod.val_lt _) hp_lt) hp2] at hRight_eq
    have hS_bool : ∀ i (_ : i < nS), IsBool (env.get (i₀ + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hS_bits
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux input_S i hi
    have hLeft_eq := hLeft ⟨hS_bool, hFix_b⟩
    rw [hS_bits, fromBits_fieldToBits_val_lt hS_lt hp2] at hLeft_eq
    have hEqX' := hEqX (Or.inr hen1) hen1
    have hEqY' := hEqY (Or.inr hen1) hen1
    rw [← hLeft_eq, ← hRight_eq]
    exact Prod.ext hEqX' hEqY'

theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (hash5 : Hash5Circuit p) (gateChecks : Bool) :
    GeneralFormalCircuit.Completeness (F p) (Output := unit)
      (main c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
        hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks)
      (fun input _ _ => ProverAssumptions c base8 nS nBits subgroupOrder hash5.fn gateChecks input)
      (fun _ _ _ => True) := by
  cases gateChecks
  · circuit_proof_start [gateExpr, EdDSASFieldBits.circuit, EdDSASFieldBits.ProverAssumptions, EdDSASFieldBits.Spec,
      EdDSAFieldChallenge.circuit, EdDSAFieldChallenge.Spec,
      EdDSAMul8.circuit, EdDSAMul8.Assumptions, EdDSAMul8.Spec,
      EdDSAVerifyRight.circuit, EdDSAVerifyRight.Assumptions, EdDSAVerifyRight.Spec,
      EscalarMulFix.circuit, EscalarMulFix.Assumptions, EscalarMulFix.Spec,
      ForceEqualIfEnabled.circuit]
    have hp2 : 2 < p := (inferInstance : Fact (p > 2)).elim
    simp only [Assumptions, Spec, Bool.false_eq_true, ↓reduceIte] at h_assumptions
    obtain ⟨⟨hen_b, hA_c, hR8_c, hFix_b, hAny_b, hA8_zero, hA8_valid⟩,
      ⟨hS_lt, hS_sub, hA8_ne, hEq_spec⟩⟩ := h_assumptions
    obtain ⟨hS_res, hChal, hMul8, hRight, hLeft⟩ := h_env
    obtain ⟨_, hS_bits, hS_over⟩ := hS_res hS_lt
    obtain ⟨hA8_eq, hA8_c, hA8_z⟩ := hMul8 hA_c
    have hH_bool : ∀ i (_ : i < nBits),
        IsBool (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) + hash5.len + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hChal
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux _ i hi
    have hA8_x := congrArg Prod.fst hA8_eq
    have hA8_y := congrArg Prod.snd hA8_eq
    dsimp only at hA8_x hA8_y
    have hA8_z0 : (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
        (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 16) = 0 →
        env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
          (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 17) = 1) := by
      rw [hA8_x, hA8_y]; exact hA8_zero
    have hA8_nz : (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
        (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 16) ≠ 0 →
        EscalarMulAny.ValidBase c nBits
          (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
            (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 16),
          env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
            (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 17))) := by
      rw [hA8_x, hA8_y]; exact hA8_valid
    have hRight_assump := And.intro hH_bool (And.intro hA8_c (And.intro hA8_z0
      (And.intro hA8_nz (And.intro hAny_b hR8_c))))
    have hRight_eq := hRight hRight_assump
    rw [hChal, hA8_x, hA8_y,
      fromBits_fieldToBits_val_lt (lt_trans (ZMod.val_lt _) hp_lt) hp2] at hRight_eq
    have hS_bool : ∀ i (_ : i < nS), IsBool (env.get (i₀ + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hS_bits
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux input_S i hi
    have hLeft_eq := hLeft ⟨hS_bool, hFix_b⟩
    rw [hS_bits, fromBits_fieldToBits_val_lt hS_lt hp2] at hLeft_eq
    refine ⟨hS_lt, ?_, hA_c, ?_, hRight_assump, ⟨hS_bool, hFix_b⟩,
      ⟨hen_b, fun hen1 => ?_⟩, ⟨hen_b, fun hen1 => ?_⟩⟩
    · rw [hS_over]; simp [hS_sub]
    · rw [hA8_z]; simp [hA8_ne]
    · exact congrArg Prod.fst (hLeft_eq.trans ((hEq_spec hen1).trans hRight_eq.symm))
    · exact congrArg Prod.snd (hLeft_eq.trans ((hEq_spec hen1).trans hRight_eq.symm))
  · circuit_proof_start [gateExpr, EdDSASFieldBits.circuit, EdDSASFieldBits.ProverAssumptions, EdDSASFieldBits.Spec,
      EdDSAFieldChallenge.circuit, EdDSAFieldChallenge.Spec,
      EdDSAMul8.circuit, EdDSAMul8.Assumptions, EdDSAMul8.Spec,
      EdDSAVerifyRight.circuit, EdDSAVerifyRight.Assumptions, EdDSAVerifyRight.Spec,
      EscalarMulFix.circuit, EscalarMulFix.Assumptions, EscalarMulFix.Spec,
      ForceEqualIfEnabled.circuit]
    have hp2 : 2 < p := (inferInstance : Fact (p > 2)).elim
    simp only [Assumptions, Spec, ↓reduceIte] at h_assumptions
    obtain ⟨⟨hen_b, hA_c, hR8_c, hFix_b, hAny_b, hA8_zero, hA8_valid⟩,
      ⟨hS_lt, h_spec⟩⟩ := h_assumptions
    obtain ⟨hS_res, hChal, hMul8, hRight, hLeft⟩ := h_env
    obtain ⟨_, hS_bits, hS_over⟩ := hS_res hS_lt
    obtain ⟨hA8_eq, hA8_c, hA8_z⟩ := hMul8 hA_c
    have hH_bool : ∀ i (_ : i < nBits),
        IsBool (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) + hash5.len + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hChal
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux _ i hi
    have hA8_x := congrArg Prod.fst hA8_eq
    have hA8_y := congrArg Prod.snd hA8_eq
    dsimp only at hA8_x hA8_y
    have hA8_z0 : (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
        (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 16) = 0 →
        env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
          (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 17) = 1) := by
      rw [hA8_x, hA8_y]; exact hA8_zero
    have hA8_nz : (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
        (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 16) ≠ 0 →
        EscalarMulAny.ValidBase c nBits
          (env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
            (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 16),
          env.get (i₀ + (nS + EdDSASFieldBits.compOutIdx nBits + 1) +
            (hash5.len + nBits + EdDSASFieldBits.compOutIdx nBits + 1) + 17))) := by
      rw [hA8_x, hA8_y]; exact hA8_valid
    have hRight_assump := And.intro hH_bool (And.intro hA8_c (And.intro hA8_z0
      (And.intro hA8_nz (And.intro hAny_b hR8_c))))
    have hRight_eq := hRight hRight_assump
    rw [hChal, hA8_x, hA8_y,
      fromBits_fieldToBits_val_lt (lt_trans (ZMod.val_lt _) hp_lt) hp2] at hRight_eq
    have hS_bool : ∀ i (_ : i < nS), IsBool (env.get (i₀ + i)) := by
      intro i hi
      have hbi := congrArg (fun v => v[i]'hi) hS_bits
      simp only [Vector.getElem_mapRange] at hbi
      rw [hbi]
      exact fieldToBits_isBool_aux input_S i hi
    have hLeft_eq := hLeft ⟨hS_bool, hFix_b⟩
    rw [hS_bits, fromBits_fieldToBits_val_lt hS_lt hp2] at hLeft_eq
    refine ⟨hS_lt, ?_, hA_c, ?_, hRight_assump, ⟨hS_bool, hFix_b⟩,
      ⟨hen_b, fun hen1 => ?_⟩, ⟨hen_b, fun hen1 => ?_⟩⟩
    · rcases hen_b with h0 | h1e
      · rw [h0, mul_zero]
      · rw [hS_over, h1e, mul_one]; simp [(h_spec h1e).1]
    · rcases hen_b with h0 | h1e
      · rw [h0, mul_zero]
      · rw [hA8_z, h1e, mul_one]; simp [(h_spec h1e).2.1]
    · exact congrArg Prod.fst (hLeft_eq.trans ((h_spec hen1).2.2.trans hRight_eq.symm))
    · exact congrArg Prod.snd (hLeft_eq.trans ((h_spec hen1).2.2.trans hRight_eq.symm))

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (hash5 : Hash5Circuit p) (gateChecks : Bool) :
    GeneralFormalCircuit (F p) Inputs unit where
  main := main c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks
  elaborated := elaborated c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks
  Assumptions input _ := Assumptions c base8 nS nBits input
  ProverAssumptions input _ _ :=
    ProverAssumptions c base8 nS nBits subgroupOrder hash5.fn gateChecks input
  Spec input _ _ := Spec c base8 nS subgroupOrder hash5.fn gateChecks input
  soundness := soundness c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks
  completeness := completeness c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5 gateChecks
  computableWitnesses := by
    by_cases hn246 : nS ≤ 246
    · have hlenFix : EscalarMulFix.totalLen nS = 31 * ((nS - 1) / 3) + 47 := by
        unfold EscalarMulFix.totalLen EscalarMulFix.segLen
        simp only [hn246, ↓reduceIte]
      have houtFix : EscalarMulFix.totalOutBase nS = 31 * ((nS - 1) / 3) + 45 := by
        unfold EscalarMulFix.totalOutBase EscalarMulFix.segLen
        simp only [hn246, ↓reduceIte]
      computable_witnesses [EdDSASFieldBits.circuit, EdDSAFieldChallenge.circuit,
        EdDSAMul8.circuit, EdDSAVerifyRight.circuit, EscalarMulFix.circuit,
        ForceEqualIfEnabled.circuit, hlenFix, houtFix]
    · have hlenFix : EscalarMulFix.totalLen nS =
          2558 + 2 + (31 * EscalarMulFix.lastSegK nS + 47) + 6 := by
        unfold EscalarMulFix.totalLen EscalarMulFix.segLen
        simp only [hn246, ↓reduceIte]
      have houtFix : EscalarMulFix.totalOutBase nS =
          2558 + 2 + (31 * EscalarMulFix.lastSegK nS + 47) + 4 := by
        unfold EscalarMulFix.totalOutBase EscalarMulFix.segLen
        simp only [hn246, ↓reduceIte]
      computable_witnesses [EdDSASFieldBits.circuit, EdDSAFieldChallenge.circuit,
        EdDSAMul8.circuit, EdDSAVerifyRight.circuit, EscalarMulFix.circuit,
        ForceEqualIfEnabled.circuit, hlenFix, houtFix]

end EdDSAFieldVerifier

/-! ## Concrete Field-Hash EdDSA Verifiers -/

/- `EdDSAPoseidonVerifier` (`eddsaposeidon.circom`): EdDSA signature verification using Poseidon(5)
with `enabled`-gated subgroup-order and non-identity checks. -/
namespace EdDSAPoseidonVerifier

variable [Fact (p > 2)]

abbrev Inputs := EdDSAFieldVerifier.Inputs

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (params : Specs.PoseidonOptimized.Params p 6) :
    GeneralFormalCircuit (F p) Inputs unit :=
  EdDSAFieldVerifier.circuit c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt (hash5Poseidon params) true

/-- BN254 BabyJubjub `EdDSAPoseidonVerifier` (`eddsaposeidon.circom`). -/
def circuitBN254 : GeneralFormalCircuit (F pBN254) Inputs unit :=
  circuit babyJubjub babyJubjubBase8 253 254 babyJubjubSubgroupOrder
    (by decide) (by decide) (inferInstance : Fact (pBN254 > 2 ^ 253)).elim (by decide)
    (by decide) (by decide) (by decide)
    (inferInstance : Fact (pBN254 < 2 ^ 254)).elim CompConstant.hp_sumBits_254
    (by decide) (by decide) Specs.PoseidonOptimized.params_t6

/-- BLS12-381 Jubjub `EdDSAPoseidonVerifier`. -/
def circuitBLS12_381 : GeneralFormalCircuit (F pBLS12_381) Inputs unit :=
  circuit jubjub jubjubBase8 254 255 jubjubSubgroupOrder
    (by decide) (by decide) (inferInstance : Fact (pBLS12_381 > 2 ^ 254)).elim (by decide)
    (by decide) (by decide) (by decide)
    (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim CompConstant.hp_sumBits_255
    (by decide) (by decide) Specs.PoseidonOptimized.BLS12_381.params_t6

end EdDSAPoseidonVerifier

/- `EdDSAMiMCVerifier` (`eddsamimc.circom`): EdDSA signature verification using MultiMiMC7(5, 91). -/
namespace EdDSAMiMCVerifier

variable [Fact (p > 2)]

abbrev Inputs := EdDSAFieldVerifier.Inputs

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit (F p) Inputs unit :=
  EdDSAFieldVerifier.circuit c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5MiMC false

/-- BN254 BabyJubjub `EdDSAMiMCVerifier` (`eddsamimc.circom`). -/
def circuitBN254 : GeneralFormalCircuit (F pBN254) Inputs unit :=
  circuit babyJubjub babyJubjubBase8 253 254 babyJubjubSubgroupOrder
    (by decide) (by decide) (inferInstance : Fact (pBN254 > 2 ^ 253)).elim (by decide)
    (by decide) (by decide) (by decide)
    (inferInstance : Fact (pBN254 < 2 ^ 254)).elim CompConstant.hp_sumBits_254
    (by decide) (by decide)

/-- BLS12-381 Jubjub `EdDSAMiMCVerifier`. -/
def circuitBLS12_381 : GeneralFormalCircuit (F pBLS12_381) Inputs unit :=
  circuit jubjub jubjubBase8 254 255 jubjubSubgroupOrder
    (by decide) (by decide) (inferInstance : Fact (pBLS12_381 > 2 ^ 254)).elim (by decide)
    (by decide) (by decide) (by decide)
    (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim CompConstant.hp_sumBits_255
    (by decide) (by decide)

end EdDSAMiMCVerifier

/- `EdDSAMiMCSpongeVerifier` (`eddsamimcsponge.circom`): EdDSA signature verification using
MiMCSponge(5, 220, 1). -/
namespace EdDSAMiMCSpongeVerifier

variable [Fact (p > 2)]

abbrev Inputs := EdDSAFieldVerifier.Inputs

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (nS nBits subgroupOrder : ℕ)
    (hnS_pos : 1 ≤ nS) (hnS_le : nS ≤ nBits) (hnS_lt_p : 2 ^ nS < p) (hnS_492 : nS ≤ 492)
    (hnBits_pos : 0 < nBits) (hnBits_gt148 : ¬ nBits ≤ 148) (hnBits_296 : nBits ≤ 296)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit (F p) Inputs unit :=
  EdDSAFieldVerifier.circuit c base8 nS nBits subgroupOrder hnS_pos hnS_le hnS_lt_p hnS_492
    hnBits_pos hnBits_gt148 hnBits_296 hp_lt hp_sum hsub_pos hsub_lt hash5MiMCSponge false

/-- BN254 BabyJubjub `EdDSAMiMCSpongeVerifier` (`eddsamimcsponge.circom`). -/
def circuitBN254 : GeneralFormalCircuit (F pBN254) Inputs unit :=
  circuit babyJubjub babyJubjubBase8 253 254 babyJubjubSubgroupOrder
    (by decide) (by decide) (inferInstance : Fact (pBN254 > 2 ^ 253)).elim (by decide)
    (by decide) (by decide) (by decide)
    (inferInstance : Fact (pBN254 < 2 ^ 254)).elim CompConstant.hp_sumBits_254
    (by decide) (by decide)

/-- BLS12-381 Jubjub `EdDSAMiMCSpongeVerifier`. -/
def circuitBLS12_381 : GeneralFormalCircuit (F pBLS12_381) Inputs unit :=
  circuit jubjub jubjubBase8 254 255 jubjubSubgroupOrder
    (by decide) (by decide) (inferInstance : Fact (pBLS12_381 > 2 ^ 254)).elim (by decide)
    (by decide) (by decide) (by decide)
    (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim CompConstant.hp_sumBits_255
    (by decide) (by decide)

end EdDSAMiMCSpongeVerifier

/-! ## Bit-Encoded Pedersen EdDSA Verifier (`EdDSAVerifier`, `eddsa.circom`) -/

/- Checks that a 256-bit boolean vector `S` encodes a natural number `< subgroupOrder`,
by checking `S[0..nBits-1] ≤ subgroupOrder - 1` via `CompConstant` and `S[nBits..255] = 0`. -/
namespace EdDSASBitsCheck

def slicePrefix (nBits : ℕ) (hn256 : nBits ≤ 256)
    (bits : Vector (Expression (F p)) 256) : Vector (Expression (F p)) nBits :=
  Vector.ofFn fun (i : Fin nBits) => bits[i.val]'(by omega)

def sliceSuffix (nBits : ℕ) (hn256 : nBits ≤ 256)
    (bits : Vector (Expression (F p)) 256) : Vector (Expression (F p)) (256 - nBits) :=
  Vector.ofFn fun (i : Fin (256 - nBits)) => bits[nBits + i.val]'(by omega)

@[local computable_witnesses_law]
private lemma eval_slicePrefix (nBits : ℕ) (hn256 : nBits ≤ 256)
    (bits : Vector (Expression (F p)) 256) (env : Environment (F p)) :
    eval env (slicePrefix nBits hn256 bits) =
      Vector.ofFn fun (i : Fin nBits) => (eval env bits)[i.val]'(by omega) := by
  apply Vector.ext; intro i hi
  simp only [slicePrefix, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

@[local computable_witnesses_law]
private lemma eval_sliceSuffix (nBits : ℕ) (hn256 : nBits ≤ 256)
    (bits : Vector (Expression (F p)) 256) (env : Environment (F p)) :
    eval env (sliceSuffix nBits hn256 bits) =
      Vector.ofFn fun (i : Fin (256 - nBits)) => (eval env bits)[nBits + i.val]'(by omega) := by
  apply Vector.ext; intro i hi
  simp only [sliceSuffix, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

def main (nBits subgroupOrder : ℕ) (hnBits_pos : 0 < nBits) (hnBits_256 : nBits ≤ 256)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (S : Var (fields 256) (F p)) : Circuit (F p) Unit := do
  let compOut ← CompConstant.circuitN nBits hnBits_pos hp_sum (subgroupOrder - 1) hsub_lt
    (slicePrefix nBits hnBits_256 S)
  compOut === 0
  Circuit.forEach (sliceSuffix nBits hnBits_256 S) fun b => b === 0

def Assumptions (S : Vector (F p) 256) : Prop :=
  ∀ i (_ : i < 256), IsBool S[i]

def Spec (subgroupOrder : ℕ) (S : Vector (F p) 256) : Prop :=
  fromBits (S.map ZMod.val) < subgroupOrder

instance elaborated (nBits subgroupOrder : ℕ) (hnBits_pos : 0 < nBits) (hnBits_256 : nBits ≤ 256)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    ElaboratedCircuit (F p) (fields 256) unit
      (main nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_lt) := by
  elaborate_circuit

theorem soundness (nBits subgroupOrder : ℕ) (hnBits_pos : 0 < nBits) (hnBits_256 : nBits ≤ 256)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    FormalAssertion.Soundness (F p)
      (main nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_lt)
      Assumptions (Spec subgroupOrder) := by
  circuit_proof_start [CompConstant.circuitN]
  obtain ⟨hComp, hComp0, hSuf⟩ := h_holds
  have hPref_eval : eval env (slicePrefix nBits hnBits_256 input_var) =
      Vector.ofFn fun (i : Fin nBits) => input[i.val]'(by omega) := by
    rw [eval_slicePrefix, h_input]
  have hPref_bool : ∀ i (_ : i < nBits),
      (eval env (slicePrefix nBits hnBits_256 input_var))[i] = 0 ∨
      (eval env (slicePrefix nBits hnBits_256 input_var))[i] = 1 := by
    rw [hPref_eval]; intro i hi
    simp only [Vector.getElem_ofFn]
    exact h_assumptions i (by omega)
  have hComp' := hComp hPref_bool
  rw [hPref_eval] at hComp'
  have hsuf0 : ∀ i (hi : i < 256), nBits ≤ i → input[i] = 0 := by
    intro i hi hge
    have hj := hSuf ⟨i - nBits, by omega⟩
    have hidx : nBits + (i - nBits) = i := by omega
    have hb := congrArg (fun v => v[i]'hi) h_input
    simp only [eval_fields, Vector.getElem_map] at hb
    simp only [sliceSuffix, Vector.getElem_ofFn, hidx] at hj
    rw [← hb, hj]
  rw [fromBits_prefix_of_suffix_zero hnBits_256 input hsuf0] at hComp'
  rw [hComp'] at hComp0
  by_contra hge
  have hgt : fromBits (input.map ZMod.val) > subgroupOrder - 1 := by omega
  simp only [hgt, ↓reduceIte] at hComp0
  exact one_ne_zero hComp0

private lemma pow_le_fromBits_of_one {k : ℕ} (v : Vector (F p) k) {i : ℕ} (hi : i < k)
    (h1 : v[i] = 1) : 2 ^ i ≤ fromBits (v.map ZMod.val) := by
  have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
      Fin.foldl m (fun acc (j : Fin m) => acc + f j.val) 0 = ∑ j ∈ Finset.range m, f j := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
  unfold fromBits
  have hsum : Fin.foldl k (fun acc (j : Fin k) =>
      acc + (v.map ZMod.val)[j.val] * 2 ^ j.val) 0 =
      ∑ j ∈ Finset.range k, (if hj : j < k then (v[j]'hj).val * 2 ^ j else 0) := by
    rw [← hfold k (fun j => if hj : j < k then (v[j]'hj).val * 2 ^ j else 0)]
    congr 1; funext acc j
    simp [j.isLt]
  rw [hsum]
  have hmem : i ∈ Finset.range k := Finset.mem_range.mpr hi
  have hle := Finset.single_le_sum (f := fun j =>
      if hj : j < k then (v[j]'hj).val * 2 ^ j else 0)
    (fun _ _ => Nat.zero_le _) hmem
  simp only [hi, ↓reduceDIte, h1, ZMod.val_one, one_mul] at hle
  exact hle

theorem completeness (nBits subgroupOrder : ℕ) (hnBits_pos : 0 < nBits) (hnBits_256 : nBits ≤ 256)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    FormalAssertion.Completeness (F p)
      (main nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_lt)
      Assumptions (Spec subgroupOrder) := by
  circuit_proof_start [CompConstant.circuitN]
  have hComp := h_env
  have hPref_eval : eval env.toEnvironment (slicePrefix nBits hnBits_256 input_var) =
      Vector.ofFn fun (i : Fin nBits) => input[i.val]'(by omega) := by
    rw [eval_slicePrefix, h_input]
  have hPref_bool : ∀ i (_ : i < nBits),
      (eval env.toEnvironment (slicePrefix nBits hnBits_256 input_var))[i] = 0 ∨
      (eval env.toEnvironment (slicePrefix nBits hnBits_256 input_var))[i] = 1 := by
    rw [hPref_eval]; intro i hi
    simp only [Vector.getElem_ofFn]
    exact h_assumptions i (by omega)
  have hsuf0 : ∀ i (hi : i < 256), nBits ≤ i → input[i] = 0 := by
    intro i hi hge
    rcases h_assumptions i hi with h0 | h1
    · exact h0
    · exfalso
      have hterm : 2 ^ i ≤ fromBits (input.map ZMod.val) := pow_le_fromBits_of_one input hi h1
      have hpow : 2 ^ nBits ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
      omega
  have hComp' := hComp hPref_bool
  rw [hPref_eval, fromBits_prefix_of_suffix_zero hnBits_256 input hsuf0] at hComp'
  refine ⟨hPref_bool, ?_, ?_⟩
  · rw [hComp']
    have hng : ¬ (fromBits (input.map ZMod.val) > subgroupOrder - 1) := by omega
    simp [hng]
  · intro j
    have hb := congrArg (fun v => v[nBits + j.val]'(by omega)) h_input
    simp only [eval_fields, Vector.getElem_map] at hb
    simp only [sliceSuffix, Vector.getElem_ofFn]
    rw [hb]
    exact hsuf0 (nBits + j.val) (by omega) (by omega)

def circuit (nBits subgroupOrder : ℕ) (hnBits_pos : 0 < nBits) (hnBits_256 : nBits ≤ 256)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    FormalAssertion (F p) (fields 256) where
  main := main nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_lt
  elaborated := elaborated nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_lt
  Assumptions := Assumptions
  Spec := Spec subgroupOrder
  soundness := soundness nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_pos hsub_lt
  completeness := completeness nBits subgroupOrder hnBits_pos hnBits_256 hp_sum hsub_pos hsub_lt
  computableWitnesses := by
    computable_witnesses [CompConstant.circuitN, slicePrefix, sliceSuffix]

end EdDSASBitsCheck

/- Computes the 256-bit EdDSA Pedersen challenge `Point2Bits_Strict(Pedersen(R8 ++ A ++ msg))`. -/
namespace EdDSAPedersenChallenge

structure Inputs (n : ℕ) (F : Type) where
  R8 : Vector F 256
  A : Vector F 256
  msg : Vector F n
deriving ProvableStruct

/-- Concatenate `R8 (256 bits) ++ A (256 bits) ++ msg (n bits)` into a `(512 + n)`-bit vector. -/
def concatHashInput (n : ℕ) {α : Type} (R8 A : Vector α 256) (msg : Vector α n) :
    Vector α (512 + n) :=
  Vector.ofFn fun (i : Fin (512 + n)) =>
    if h1 : i.val < 256 then R8[i.val]'h1
    else if h2 : i.val < 512 then A[i.val - 256]'(by omega)
    else msg[i.val - 512]'(by omega)

@[local computable_witnesses_law]
private lemma eval_concatHashInput (n : ℕ) (R8 A : Vector (Expression (F p)) 256)
    (msg : Vector (Expression (F p)) n) (env : Environment (F p)) :
    eval env (concatHashInput n R8 A msg) =
      concatHashInput n (eval env R8) (eval env A) (eval env msg) := by
  apply Vector.ext; intro i hi
  simp only [concatHashInput, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs <;> rfl

def main (c : CompleteCurveParams (F p)) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var (fields 256) (F p)) := do
  let hashPt ← Pedersen.circuit c (512 + n) (by omega) bases (concatHashInput n input.R8 input.A input.msg)
  Point2Bits_Strict.circuitN nBits hnBits_pos hnBits_255 hp_lt hp_sum hashPt

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (input : Inputs n (F p)) : Prop :=
  (∀ i (_ : i < 256), IsBool input.R8[i]) ∧
  (∀ i (_ : i < 256), IsBool input.A[i]) ∧
  (∀ i (_ : i < n), IsBool input.msg[i]) ∧
  Pedersen.ValidBases c (512 + n) bases

def Spec (c : CompleteCurveParams (F p)) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (input : Inputs n (F p)) (output : Vector (F p) 256) : Prop :=
  output = pointToBits nBits
    (pedersenHash c.toCurveParams bases (concatHashInput n input.R8 input.A input.msg))

instance elaborated (c : CompleteCurveParams (F p)) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    ElaboratedCircuit (F p) (Inputs n) (fields 256)
      (main c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum) := by
  elaborate_circuit

private lemma concatHashInput_isBool (n : ℕ) {R8 A : Vector (F p) 256} {msg : Vector (F p) n}
    (hR8 : ∀ i (_ : i < 256), IsBool R8[i])
    (hA : ∀ i (_ : i < 256), IsBool A[i])
    (hM : ∀ i (_ : i < n), IsBool msg[i]) :
    ∀ i (_ : i < 512 + n), IsBool (concatHashInput n R8 A msg)[i] := by
  intro i hi
  simp only [concatHashInput, Vector.getElem_ofFn]
  split_ifs with h1 h2
  · exact hR8 i h1
  · exact hA (i - 256) (by omega)
  · exact hM (i - 512) (by omega)

theorem soundness (c : CompleteCurveParams (F p)) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    Soundness (F p) (main c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum)
      (Assumptions c n bases) (Spec c n nBits bases) := by
  circuit_proof_start [Pedersen.circuit, Pedersen.Assumptions, Pedersen.Spec,
    Point2Bits_Strict.circuitN, Point2Bits_Strict.Spec]
  obtain ⟨hR8_b, hA_b, hM_b, hbases⟩ := h_assumptions
  obtain ⟨hPed, hP2B⟩ := h_holds
  have hCat : eval env (concatHashInput n input_var_R8 input_var_A input_var_msg) =
      concatHashInput n input_R8 input_A input_msg := by
    rw [eval_concatHashInput, h_input.1, h_input.2.1, h_input.2.2]
  have hPed' := hPed ⟨by rw [hCat]; exact concatHashInput_isBool n hR8_b hA_b hM_b, hbases⟩
  rw [hCat] at hPed'
  rw [hP2B, hPed']

theorem completeness (c : CompleteCurveParams (F p)) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    Completeness (F p) (main c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum)
      (Assumptions c n bases) := by
  circuit_proof_start [Pedersen.circuit, Pedersen.Assumptions, Pedersen.Spec,
    Point2Bits_Strict.circuitN]
  obtain ⟨hR8_b, hA_b, hM_b, hbases⟩ := h_assumptions
  refine ⟨fun i hi => ?_, hbases⟩
  simp only [eval_concatHashInput, h_input]
  exact concatHashInput_isBool n hR8_b hA_b hM_b i hi

def circuit (c : CompleteCurveParams (F p)) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalCircuit (F p) (Inputs n) (fields 256) where
  main := main c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum
  elaborated := elaborated c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum
  Assumptions := Assumptions c n bases
  Spec := Spec c n nBits bases
  soundness := soundness c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum
  completeness := completeness c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum
  computableWitnesses := by
    have hpedLen : Pedersen.totalLen (512 + n) = Pedersen.totalOutBase (512 + n) + 2 := by
      unfold Pedersen.totalLen Pedersen.totalOutBase
        PedersenSegment.segLocalLength PedersenSegment.segOutBase
      split_ifs <;> omega
    computable_witnesses [Pedersen.circuit, Point2Bits_Strict.circuitN, concatHashInput,
      Point2Bits_Strict.packBits, hpedLen]

end EdDSAPedersenChallenge

/- `EdDSAVerifier(n)` (`eddsa.circom`): Bit-encoded EdDSA signature verification using
Pedersen hash, `Bits2Point_Strict`, `Point2Bits_Strict`, `EscalarMulAny(256)`, and `EscalarMulFix(256)`. -/
namespace EdDSAVerifier

structure Inputs (n : ℕ) (F : Type) where
  msg : Vector F n
  A : Vector F 256
  R8 : Vector F 256
  S : Vector F 256
  AxHint : Unconstrained field F
  R8xHint : Unconstrained field F
deriving CircuitType

instance (n : ℕ) : Inhabited (Var (Inputs n) (F p)) :=
  ⟨⟨Vector.replicate n 0, Vector.replicate 256 0, Vector.replicate 256 0,
    Vector.replicate 256 0, default, default⟩⟩

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (n nBits subgroupOrder : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits)
    (input : Var (Inputs n) (F p)) : Circuit (F p) Unit := do
  EdDSASBitsCheck.circuit nBits subgroupOrder hnBits_pos (by omega) hp_sum hsub_pos hsub_lt input.S
  let ptA ← Bits2Point_Strict.circuitN c.toCurveParams nBits hnBits_pos hnBits_255 hp_lt hp_sum
    ⟨input.A, input.AxHint⟩
  let ptR8 ← Bits2Point_Strict.circuitN c.toCurveParams nBits hnBits_pos hnBits_255 hp_lt hp_sum
    ⟨input.R8, input.R8xHint⟩
  let hBits ← EdDSAPedersenChallenge.circuit c n nBits bases hnBits_pos hnBits_255 hp_lt hp_sum
    ⟨input.R8, input.A, input.msg⟩
  let a8Res ← EdDSAMul8.circuit c ptA
  a8Res.isZ === 0
  let right ← EdDSAVerifyRight.circuit c base8 256 (by decide) (by decide)
    ⟨hBits, a8Res.a8X, a8Res.a8Y, ptR8.1, ptR8.2⟩
  let left ← EscalarMulFix.circuit c base8 256 (by decide) (by decide) input.S
  left.1 === right.1
  left.2 === right.2

/-- Public soundness assumptions on the bit-encoded signature `(msg, A, R8, S)` and base points. -/
def Assumptions (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n nBits : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (input : Inputs.Value n (F p)) : Prop :=
  let msg : Vector (F p) n := input.msg
  let A : Vector (F p) 256 := input.A
  let R8 : Vector (F p) 256 := input.R8
  let S : Vector (F p) 256 := input.S
  (∀ i (_ : i < n), IsBool msg[i]) ∧
  (∀ i (_ : i < 256), IsBool A[i]) ∧
  (∀ i (_ : i < 256), IsBool R8[i]) ∧
  (∀ i (_ : i < 256), IsBool S[i]) ∧
  Pedersen.ValidBases c (512 + n) bases ∧
  EscalarMulFix.ValidBase c 256 base8 ∧
  EscalarMulAny.ValidBase c 256 base8 ∧
  (∀ P : F p × F p, c.onCurve P → A = pointToBits nBits P →
    let A8 := c.edSMul P 8
    (A8.1 = 0 → A8.2 = 1) ∧ (A8.1 ≠ 0 → EscalarMulAny.ValidBase c 256 A8))

/-- Semantic EdDSA verification postcondition: `S < subgroupOrder`, `A` and `R8` decode to
valid curve points with `[8] A ≠ edId`, and `[S] base8 = R8 + [h] ([8] A)` where `h` is the
256-bit encoded Pedersen hash of `R8 ++ A ++ msg`. -/
def Spec (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n nBits subgroupOrder : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (input : Inputs.Value n (F p)) : Prop :=
  let msg : Vector (F p) n := input.msg
  let A : Vector (F p) 256 := input.A
  let R8 : Vector (F p) 256 := input.R8
  let S : Vector (F p) 256 := input.S
  let sVal := fromBits (S.map ZMod.val)
  let hBits := pointToBits nBits
    (pedersenHash c.toCurveParams bases (EdDSAPedersenChallenge.concatHashInput n R8 A msg))
  let hVal := fromBits (hBits.map ZMod.val)
  sVal < subgroupOrder ∧
  ∃ ptA ptR8 : F p × F p,
    c.onCurve ptA ∧ A = pointToBits nBits ptA ∧
    c.onCurve ptR8 ∧ R8 = pointToBits nBits ptR8 ∧
    c.edSMul ptA 8 ≠ edId ∧
    c.edSMul base8 sVal = c.edAdd ptR8 (c.edSMul (c.edSMul ptA 8) hVal)

/-- Prover completeness assumptions: public assumptions, valid EdDSA signature `Spec`,
and x-coordinate hints matching the decoded points `ptA` and `ptR8`. -/
def ProverAssumptions (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (n nBits subgroupOrder : ℕ) (hnBits_255 : nBits ≤ 255)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (input : Inputs.ProverValue n (F p)) : Prop :=
  let A : Vector (F p) 256 := input.A
  let R8 : Vector (F p) 256 := input.R8
  let val : Inputs.Value n (F p) := ⟨input.msg, input.A, input.R8, input.S, (), ()⟩
  Assumptions c base8 n nBits bases val ∧
  Spec c base8 n nBits subgroupOrder bases val ∧
  let yA := fieldFromBits (Vector.ofFn fun (i : Fin nBits) => A[i.val]'(by omega))
  let yR8 := fieldFromBits (Vector.ofFn fun (i : Fin nBits) => R8[i.val]'(by omega))
  c.onCurve (input.AxHint, yA) ∧ A = pointToBits nBits (input.AxHint, yA) ∧
  c.onCurve (input.R8xHint, yR8) ∧ R8 = pointToBits nBits (input.R8xHint, yR8)

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (n nBits subgroupOrder : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    ElaboratedCircuit (F p) (Inputs n) unit
      (main c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum hsub_pos hsub_lt) := by
  elaborate_circuit

private lemma pointToBits_isBool_aux {nBits : ℕ} (P : F p × F p) :
    ∀ i (_ : i < 256), IsBool (pointToBits nBits P)[i] := by
  intro i hi
  simp only [pointToBits, Vector.getElem_ofFn]
  by_cases h1 : i < nBits
  · simp only [h1, ↓reduceDIte]
    exact fieldToBits_isBool_aux P.2 i h1
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < 255
    · simp [h2, IsBool]
    · simp only [h2, ↓reduceIte]
      split_ifs <;> simp [IsBool]

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (n nBits subgroupOrder : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit.WithHint.Soundness (F p) (Input := Inputs n) (Output := unit)
      (main c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum hsub_pos hsub_lt)
      (fun input _ => Assumptions c base8 n nBits bases input)
      (fun input _ _ => Spec c base8 n nBits subgroupOrder bases input) := by
  circuit_proof_start [EdDSASBitsCheck.circuit, EdDSASBitsCheck.Assumptions, EdDSASBitsCheck.Spec,
    Bits2Point_Strict.circuitN, Bits2Point_Strict.Assumptions, Bits2Point_Strict.Spec,
    EdDSAPedersenChallenge.circuit, EdDSAPedersenChallenge.Assumptions, EdDSAPedersenChallenge.Spec,
    EdDSAMul8.circuit, EdDSAMul8.Assumptions, EdDSAMul8.Spec,
    EdDSAVerifyRight.circuit, EdDSAVerifyRight.Assumptions, EdDSAVerifyRight.Spec,
    EscalarMulFix.circuit, EscalarMulFix.Assumptions, EscalarMulFix.Spec]
  obtain ⟨hM_b, hA_b, hR8_b, hS_b, hbases, hFix_b, hAny_b, hA8_prop⟩ := h_assumptions
  obtain ⟨hS_chk, hPtA, hPtR8, hChal, hMul8, hZ0, hRight, hLeft, hEqX, hEqY⟩ := h_holds
  have hS_sub : fromBits (input_S.map ZMod.val) < subgroupOrder := hS_chk hS_b
  obtain ⟨hA_c, hA_enc⟩ := hPtA hA_b
  obtain ⟨hR8_c, hR8_enc⟩ := hPtR8 hR8_b
  have hChal_eq := hChal ⟨hR8_b, hA_b, hM_b, hbases⟩
  obtain ⟨hA8_eq, hA8_c, hA8_z⟩ := hMul8 hA_c
  rw [hA8_z] at hZ0
  split_ifs at hZ0 with hA8_id
  · exact absurd hZ0 one_ne_zero
  · obtain ⟨hA8_zero, hA8_valid⟩ := hA8_prop _ hA_c hA_enc
    have hA8_x := congrArg Prod.fst hA8_eq
    have hA8_y := congrArg Prod.snd hA8_eq
    dsimp only at hA8_x hA8_y
    have hRight_eq := hRight ⟨fun i hi => by
        have hbi := congrArg (fun v => v[i]'hi) hChal_eq
        rw [hbi]; exact pointToBits_isBool_aux _ i hi,
      hA8_c,
      by rw [hA8_x, hA8_y]; exact hA8_zero,
      by rw [hA8_x, hA8_y]; exact hA8_valid, hAny_b, hR8_c⟩
    rw [hChal_eq, hA8_x, hA8_y] at hRight_eq
    have hLeft_eq := hLeft ⟨hS_b, hFix_b⟩
    refine ⟨hS_sub, _, _, hA_c, hA_enc, hR8_c, hR8_enc, hA8_id, ?_⟩
    rw [← hLeft_eq, ← hRight_eq]
    exact Prod.ext hEqX hEqY

theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (n nBits subgroupOrder : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit.WithHint.Completeness (F p) (Input := Inputs n) (Output := unit)
      (main c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum hsub_pos hsub_lt)
      (fun input _ _ => ProverAssumptions c base8 n nBits subgroupOrder hnBits_255 bases input)
      (fun _ _ _ => True) := by
  circuit_proof_start [EdDSASBitsCheck.circuit, EdDSASBitsCheck.Assumptions, EdDSASBitsCheck.Spec,
    Bits2Point_Strict.circuitN, Bits2Point_Strict.Assumptions, Bits2Point_Strict.ProverAssumptions,
    Bits2Point_Strict.Spec,
    EdDSAPedersenChallenge.circuit, EdDSAPedersenChallenge.Assumptions, EdDSAPedersenChallenge.Spec,
    EdDSAMul8.circuit, EdDSAMul8.Assumptions, EdDSAMul8.Spec,
    EdDSAVerifyRight.circuit, EdDSAVerifyRight.Assumptions, EdDSAVerifyRight.Spec,
    EscalarMulFix.circuit, EscalarMulFix.Assumptions, EscalarMulFix.Spec]
  obtain ⟨⟨hM_b, hA_b, hR8_b, hS_b, hbases, hFix_b, hAny_b, hA8_prop⟩,
    ⟨hS_sub, ptA, ptR8, hptA_c, hptA_enc, hptR8_c, hptR8_enc, hptA8_ne, hEq_spec⟩,
    hHintA_c, hHintA_enc, hHintR8_c, hHintR8_enc⟩ := h_assumptions
  obtain ⟨hPtA, hPtR8, hChal, hMul8, hRight, hLeft⟩ := h_env
  obtain ⟨hA_c, hA_enc⟩ := hPtA ⟨hA_b, hHintA_c, hHintA_enc⟩ hA_b
  obtain ⟨hR8_c, hR8_enc⟩ := hPtR8 ⟨hR8_b, hHintR8_c, hHintR8_enc⟩ hR8_b
  have hEqA := pointToBits_injective c hnBits_255 hp_lt hA_c hptA_c (hA_enc.symm.trans hptA_enc)
  have hEqR8 := pointToBits_injective c hnBits_255 hp_lt hR8_c hptR8_c (hR8_enc.symm.trans hptR8_enc)
  have hChal_eq := hChal ⟨hR8_b, hA_b, hM_b, hbases⟩
  obtain ⟨hA8_eq, hA8_c, hA8_z⟩ := hMul8 hA_c
  rw [hEqA] at hA8_eq hA8_z
  obtain ⟨hA8_zero, hA8_valid⟩ := hA8_prop ptA hptA_c hptA_enc
  have hA8_x := congrArg Prod.fst hA8_eq
  have hA8_y := congrArg Prod.snd hA8_eq
  dsimp only at hA8_x hA8_y
  have hR8_x := congrArg Prod.fst hEqR8
  have hR8_y := congrArg Prod.snd hEqR8
  dsimp only at hR8_x hR8_y
  have hRight_eq := hRight ⟨fun i hi => by
      have hbi := congrArg (fun v => v[i]'hi) hChal_eq
      rw [hbi]; exact pointToBits_isBool_aux _ i hi,
    hA8_c,
    by rw [hA8_x, hA8_y]; exact hA8_zero,
    by rw [hA8_x, hA8_y]; exact hA8_valid, hAny_b, hR8_c⟩
  rw [hChal_eq, hA8_x, hA8_y, hR8_x, hR8_y] at hRight_eq
  have hLeft_eq := hLeft ⟨hS_b, hFix_b⟩
  refine ⟨⟨hS_b, hS_sub⟩, ⟨hA_b, hHintA_c, hHintA_enc⟩, ⟨hR8_b, hHintR8_c, hHintR8_enc⟩,
    ⟨hR8_b, hA_b, hM_b, hbases⟩, hA_c, ?_,
    ⟨fun i hi => by
      have hbi := congrArg (fun v => v[i]'hi) hChal_eq
      rw [hbi]; exact pointToBits_isBool_aux _ i hi,
      hA8_c,
      by rw [hA8_x, hA8_y]; exact hA8_zero,
      by rw [hA8_x, hA8_y]; exact hA8_valid, hAny_b, hR8_c⟩,
    ⟨hS_b, hFix_b⟩, ?_, ?_⟩
  · rw [hA8_z]; simp [hptA8_ne]
  · exact congrArg Prod.fst (hLeft_eq.trans (hEq_spec.trans hRight_eq.symm))
  · exact congrArg Prod.snd (hLeft_eq.trans (hEq_spec.trans hRight_eq.symm))

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (n nBits subgroupOrder : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments (512 + n)))
    (hnBits_pos : 0 < nBits) (hnBits_255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (hsub_pos : 1 ≤ subgroupOrder) (hsub_lt : subgroupOrder - 1 < 2 ^ nBits) :
    GeneralFormalCircuit.WithHint (F p) (Inputs n) unit where
  main := main c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum hsub_pos hsub_lt
  elaborated := elaborated c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum
    hsub_pos hsub_lt
  Assumptions input _ := Assumptions c base8 n nBits bases input
  ProverAssumptions input _ _ := ProverAssumptions c base8 n nBits subgroupOrder hnBits_255 bases input
  Spec input _ _ := Spec c base8 n nBits subgroupOrder bases input
  soundness := soundness c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum
    hsub_pos hsub_lt
  completeness := completeness c base8 n nBits subgroupOrder bases hnBits_pos hnBits_255 hp_lt hp_sum
    hsub_pos hsub_lt
  computableWitnesses := by
    have hlenFix : EscalarMulFix.totalLen 256 = 2706 := by decide
    have houtFix : EscalarMulFix.totalOutBase 256 = 2704 := by decide
    have houtRight : EdDSAVerifyRight.outBase 256 = 2332 := by decide
    have hpedLen : Pedersen.totalLen (512 + n) = Pedersen.totalOutBase (512 + n) + 2 := by
      unfold Pedersen.totalLen Pedersen.totalOutBase
        PedersenSegment.segLocalLength PedersenSegment.segOutBase
      split_ifs <;> omega
    have hb2pLen : ∀ m inp,
        ((Bits2Point_Strict.circuitN c.toCurveParams nBits hnBits_pos hnBits_255 hp_lt hp_sum).toSubcircuit
          m inp).localLength =
        3 * (CompConstant.numPairs nBits + 1 + CompConstant.sumBits (CompConstant.numPairs nBits) + 1) +
          nBits + 4 := by
      intro m inp
      simp only [GeneralFormalCircuit.WithHint.toSubcircuit_localLength,
        Bits2Point_Strict.circuitN, circuit_norm]
      omega
    have hb2pOut : ∀ m inp,
        (Bits2Point_Strict.circuitN c.toCurveParams nBits hnBits_pos hnBits_255 hp_lt hp_sum).output
          inp m =
        (var { index := m + (CompConstant.numPairs nBits + 1 + CompConstant.sumBits (CompConstant.numPairs nBits) + 1) + 1 },
         var { index := m + (CompConstant.numPairs nBits + 1 + CompConstant.sumBits (CompConstant.numPairs nBits) + 1) }) := by
      intro m inp
      simp only [Bits2Point_Strict.circuitN, circuit_norm]
      exact Prod.ext (congrArg var (congrArg _ (by omega))) (congrArg var (congrArg _ (by omega)))
    computable_witnesses [EdDSASBitsCheck.circuit, EdDSAPedersenChallenge.circuit,
      EdDSAMul8.circuit, EdDSAVerifyRight.circuit, EscalarMulFix.circuit,
      Point2Bits_Strict.packBits, hlenFix, houtFix, houtRight, hpedLen, hb2pLen, hb2pOut]

/-- BN254 BabyJubjub `EdDSAVerifier(n)` (`eddsa.circom`, for messages up to `1488` bits using
circomlib's 10 standard Pedersen generators). -/
def circuitBN254 (n : ℕ) (hn : n ≤ 1488) :
    GeneralFormalCircuit.WithHint (F pBN254) (Inputs n) unit :=
  have hseg : pedersenNSegments (512 + n) ≤ 10 := by unfold pedersenNSegments; omega
  circuit babyJubjub babyJubjubBase8 n 254 babyJubjubSubgroupOrder
    (Vector.ofFn fun (i : Fin (pedersenNSegments (512 + n))) => Pedersen.basesBN254[i.val]'(by omega))
    (by decide) (by decide) (inferInstance : Fact (pBN254 < 2 ^ 254)).elim
    CompConstant.hp_sumBits_254 (by decide) (by decide)

/-- BLS12-381 Jubjub `EdDSAVerifier(n)` (for any Jubjub Pedersen generator table `bases`). -/
def circuitBLS12_381 (n : ℕ)
    (bases : Vector (F pBLS12_381 × F pBLS12_381) (pedersenNSegments (512 + n))) :
    GeneralFormalCircuit.WithHint (F pBLS12_381) (Inputs n) unit :=
  circuit jubjub jubjubBase8 n 255 jubjubSubgroupOrder bases
    (by decide) (by decide) (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim
    CompConstant.hp_sumBits_255 (by decide) (by decide)

end EdDSAVerifier

end Circomlib
