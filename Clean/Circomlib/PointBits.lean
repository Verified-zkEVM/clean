module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.Bitify2
public import Clean.Circomlib.AliasCheck
public import Clean.Circomlib.CompConstant
public import Clean.Circomlib.BabyJub

@[expose] public section

open Clean
open Utils.Bits
open Specs.TwistedEdwards

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/pointbits.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-- Canonical 256-bit compressed encoding of a Twisted Edwards point `(x, y)` over `F p`
with field bit-width `nBits ≤ 255`:
- bits `0 .. nBits - 1`: little-endian binary representation of `y.val`
- bits `nBits .. 254`: zero padding (bit `254` for 254-bit BN254; empty for 255-bit BLS12-381)
- bit `255`: sign bit `1` iff `x.val > (p - 1) / 2`, else `0`. -/
def pointToBits (nBits : ℕ) (P : F p × F p) : Vector (F p) 256 :=
  let yBits := fieldToBits nBits P.2
  let sign : F p := if (p - 1) / 2 < P.1.val then 1 else 0
  Vector.ofFn fun (i : Fin 256) =>
    if h : i.val < nBits then yBits[i.val]'h
    else if i.val < 255 then 0
    else sign

private lemma fieldToBits_isBool (n : ℕ) (x : F p) (i : ℕ) (hi : i < n) :
    (fieldToBits n x)[i] = 0 ∨ (fieldToBits n x)[i] = 1 := by
  simp only [fieldToBits, toBits, Vector.getElem_map, Vector.getElem_mapRange]
  rcases Nat.testBit x.val i with _ | _ <;> simp

private lemma fromBits_fieldToBits_val {n : ℕ} (hp_lt : p < 2 ^ n) (x : F p) :
    fromBits ((fieldToBits n x).map ZMod.val) = x.val := by
  have hx : x.val < 2 ^ n := lt_trans (ZMod.val_lt x) hp_lt
  have h1 : (fieldToBits n x).map ZMod.val = toBits n x.val := by
    apply Vector.ext
    intro i hi
    simp only [fieldToBits, toBits, Vector.getElem_map, Vector.getElem_mapRange]
    rcases Nat.testBit x.val i with _ | _ <;> simp [ZMod.val_one]
  rw [h1, fromBits_toBits hx]

/-! ## Point2Bits_Strict (`pointbits.circom`) -/

namespace Point2Bits_Strict

def packBits (nBits : ℕ) (yBits : Vector (Expression (F p)) nBits)
    (sign : Expression (F p)) : Vector (Expression (F p)) 256 :=
  Vector.ofFn fun (i : Fin 256) =>
    if h : i.val < nBits then yBits[i.val]'h
    else if i.val < 255 then 0
    else sign

@[local computable_witnesses_law]
private lemma eval_packBits (nBits : ℕ) (env : Environment (F p))
    (yBits : Vector (Expression (F p)) nBits) (sign : Expression (F p)) :
    eval env (packBits nBits yBits sign) =
      Vector.ofFn fun (i : Fin 256) =>
        if h : i.val < nBits then (yBits[i.val]'h).eval env
        else if i.val < 255 then 0
        else sign.eval env := by
  apply Vector.ext
  intro i hi
  simp only [packBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs <;> simp [Expression.eval]

def main (nBits : ℕ) (hn : 0 < nBits) (_hn255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (input : Var fieldPair (F p)) : Circuit (F p) (Var (fields 256) (F p)) := do
  let xBits ← Num2Bits_strict.circuitN nBits hn hp_lt hp_sum input.1
  let yBits ← Num2Bits_strict.circuitN nBits hn hp_lt hp_sum input.2
  let sign ← CompConstant.circuitN nBits hn hp_sum ((p - 1) / 2) (by omega) xBits
  return packBits nBits yBits sign

def Spec (nBits : ℕ) (P : F p × F p) (output : Vector (F p) 256) : Prop :=
  output = pointToBits nBits P

instance elaborated (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    ElaboratedCircuit (F p) fieldPair (fields 256) (main nBits hn hn255 hp_lt hp_sum) := by
  elaborate_circuit

theorem soundness (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    Soundness (F p) (main nBits hn hn255 hp_lt hp_sum) (fun _ => True) (Spec nBits) := by
  circuit_proof_start [Num2Bits_strict.circuitN, CompConstant.circuitN, pointToBits]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  simp only [hx_in, hy_in] at h_holds
  obtain ⟨hxBits, hyBits, hsign⟩ := h_holds
  have hxBool : ∀ i < nBits, env.get (i₀ + i) = 0 ∨ env.get (i₀ + i) = 1 := by
    intro i hi
    have hi' := congrArg (fun v => v[i]'hi) hxBits
    simp only [Vector.getElem_mapRange] at hi'
    rw [hi']
    exact fieldToBits_isBool nBits x i hi
  specialize hsign hxBool
  rw [hxBits, fromBits_fieldToBits_val hp_lt x] at hsign
  apply Vector.ext
  intro i hi
  simp only [eval_packBits, Vector.getElem_ofFn]
  by_cases h1 : i < nBits
  · simp only [h1, ↓reduceDIte, Vector.getElem_mapRange, Expression.eval]
    have hy_i := congrArg (fun v => v[i]'h1) hyBits
    simp only [Vector.getElem_mapRange] at hy_i
    exact hy_i
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < 255
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte, Expression.eval]
      exact hsign

theorem completeness (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    Completeness (F p) (main nBits hn hn255 hp_lt hp_sum) (fun _ => True) := by
  circuit_proof_start [Num2Bits_strict.circuitN, CompConstant.circuitN]
  rcases input with ⟨x, y⟩
  obtain ⟨hx_in, hy_in⟩ := Prod.mk.inj h_input
  simp only [hx_in, hy_in] at h_env ⊢
  obtain ⟨hxBits, _, _⟩ := h_env
  intro i hi
  have hi' := congrArg (fun v => v[i]'hi) hxBits
  simp only [Vector.getElem_mapRange] at hi'
  rw [hi']
  exact fieldToBits_isBool nBits x i hi

def circuitN (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalCircuit (F p) fieldPair (fields 256) where
  main := main nBits hn hn255 hp_lt hp_sum
  elaborated := elaborated nBits hn hn255 hp_lt hp_sum
  Spec := Spec nBits
  soundness := soundness nBits hn hn255 hp_lt hp_sum
  completeness := completeness nBits hn hn255 hp_lt hp_sum
  computableWitnesses := by
    computable_witnesses [Num2Bits_strict.circuitN, CompConstant.circuitN, packBits]

/-- 254-bit `Point2Bits_Strict` circuit for BN254 BabyJubjub (`pointbits.circom`). -/
def circuitBN254 : FormalCircuit (F pBN254) fieldPair (fields 256) :=
  circuitN 254 (by decide) (by decide) (inferInstance : Fact (pBN254 < 2 ^ 254)).elim
    CompConstant.hp_sumBits_254

/-- 255-bit `Point2Bits_Strict` circuit for BLS12-381 Jubjub. -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) fieldPair (fields 256) :=
  circuitN 255 (by decide) (by decide) (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim
    CompConstant.hp_sumBits_255

end Point2Bits_Strict

/-! ## Bits2Point_Strict (`pointbits.circom`) -/

namespace Bits2Point_Strict

structure Inputs (F : Type) where
  bits : Vector F 256
  xHint : Unconstrained field F
deriving CircuitType

instance : Inhabited (Var Inputs (F p)) :=
  ⟨⟨Vector.replicate 256 0, default⟩⟩

def sliceYBits (nBits : ℕ) (hn255 : nBits ≤ 255)
    (bits : Vector (Expression (F p)) 256) : Vector (Expression (F p)) nBits :=
  Vector.ofFn fun i => bits[i.val]'(by omega)

def slicePadBits (nBits : ℕ) (hn255 : nBits ≤ 255)
    (bits : Vector (Expression (F p)) 256) : Vector (Expression (F p)) (255 - nBits) :=
  Vector.ofFn fun i => bits[nBits + i.val]'(by omega)

@[local computable_witnesses_law]
private lemma eval_sliceYBits (nBits : ℕ) (hn255 : nBits ≤ 255) (env : Environment (F p))
    (bits : Vector (Expression (F p)) 256) :
    eval env (sliceYBits nBits hn255 bits) =
      Vector.ofFn fun i => (bits[i.val]'(by omega)).eval env := by
  apply Vector.ext
  intro i hi
  simp only [sliceYBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

@[local computable_witnesses_law]
private lemma eval_slicePadBits (nBits : ℕ) (hn255 : nBits ≤ 255) (env : Environment (F p))
    (bits : Vector (Expression (F p)) 256) :
    eval env (slicePadBits nBits hn255 bits) =
      Vector.ofFn fun i => (bits[nBits + i.val]'(by omega)).eval env := by
  apply Vector.ext
  intro i hi
  simp only [slicePadBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

def main (c : CurveParams (F p)) (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (input : Inputs.Var (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let yBits := sliceYBits nBits hn255 input.bits
  AliasCheck.circuitN nBits hn hp_lt hp_sum yBits
  Circuit.forEach (slicePadBits nBits hn255 input.bits) fun b => b === 0
  let y ← Bits2Num.circuit nBits yBits
  let x ← witnessProgram input.xHint
  BabyCheck.circuit c (x, y)
  let xBits ← Num2Bits_strict.circuitN nBits hn hp_lt hp_sum x
  let sign ← CompConstant.circuitN nBits hn hp_sum ((p - 1) / 2) (by omega) xBits
  sign === input.bits[255]
  return (x, y)

def Assumptions (input : Inputs.Value (F p)) : Prop :=
  let bits : Vector (F p) 256 := input.bits
  ∀ i (_ : i < 256), bits[i] = 0 ∨ bits[i] = 1

def ProverAssumptions (c : CurveParams (F p)) (nBits : ℕ) (hn255 : nBits ≤ 255)
    (input : Inputs.ProverValue (F p)) : Prop :=
  let bits : Vector (F p) 256 := input.bits
  (∀ i (_ : i < 256), bits[i] = 0 ∨ bits[i] = 1) ∧
  let y := fieldFromBits (Vector.ofFn fun (i : Fin nBits) => bits[i.val]'(by omega))
  c.onCurve (input.xHint, y) ∧
  bits = pointToBits nBits (input.xHint, y)

def Spec (c : CurveParams (F p)) (nBits : ℕ) (input : Inputs.Value (F p))
    (output : F p × F p) : Prop :=
  let bits : Vector (F p) 256 := input.bits
  c.onCurve output ∧ bits = pointToBits nBits output

instance elaborated (c : CurveParams (F p)) (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    ElaboratedCircuit (F p) Inputs fieldPair (main c nBits hn hn255 hp_lt hp_sum) := by
  elaborate_circuit

theorem soundness (c : CurveParams (F p)) (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit.WithHint.Soundness (F p) (Input := Inputs) (Output := fieldPair)
      (main c nBits hn hn255 hp_lt hp_sum)
      (fun input _ => Assumptions input) (fun input output _ => Spec c nBits input output) := by
  circuit_proof_start [AliasCheck.circuitN, Bits2Num.circuit, BabyCheck.circuit, BabyCheck.Spec,
    Num2Bits_strict.circuitN, CompConstant.circuitN, pointToBits]
  obtain ⟨hAlias, hPad, hY, hCurve, hXBits, hSign, hSignEq⟩ := h_holds
  simp only [mul_zero, add_zero] at hY hCurve hXBits hSign hSignEq
  change Vector (F p) 256 at input_bits
  have hYBits_eval : eval env (sliceYBits nBits hn255 input_var.bits) =
      Vector.ofFn fun (i : Fin nBits) => input_bits[i.val]'(by omega) := by
    apply Vector.ext
    intro i hi
    have hb := congrArg (fun v => v[i]'(by omega)) h_input.1
    simp only [sliceYBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn] at hb ⊢
    exact hb
  have hYBool : ∀ i (hi : i < nBits),
      (eval env (sliceYBits nBits hn255 input_var.bits))[i] = 0 ∨
      (eval env (sliceYBits nBits hn255 input_var.bits))[i] = 1 := by
    rw [hYBits_eval]
    intro i hi
    simp only [Vector.getElem_ofFn]
    exact h_assumptions i (by omega)
  specialize hAlias hYBool
  specialize hY hYBool
  obtain ⟨hY_eq, _⟩ := hY
  have hY_bits : Vector.ofFn (fun (i : Fin nBits) => input_bits[i.val]'(by omega)) =
      fieldToBits nBits (env.get (i₀ + (CompConstant.numPairs nBits +
        (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1))))) := by
    rw [hY_eq, hYBits_eval, fieldToBits, fieldFromBits, ZMod.val_natCast]
    rw [hYBits_eval] at hAlias
    rw [Nat.mod_eq_of_lt hAlias, toBits_fromBits]
    · apply Vector.ext
      intro i hi
      simp only [Vector.getElem_map, Vector.getElem_ofFn]
      rcases h_assumptions i (by omega) with h0 | h1
      · simp [h0]
      · simp [h1, ZMod.val_one]
    · intro i hi
      simp only [Vector.getElem_map, Vector.getElem_ofFn]
      rcases h_assumptions i (by omega) with h0 | h1
      · simp [h0]
      · simp [h1, ZMod.val_one]
  have hxBool : ∀ i < nBits,
      env.get (i₀ + (CompConstant.numPairs nBits +
        (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1))) + 1 + 1 + 2 + i) = 0 ∨
      env.get (i₀ + (CompConstant.numPairs nBits +
        (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1))) + 1 + 1 + 2 + i) = 1 := by
    intro i hi
    have hi' := congrArg (fun v => v[i]'hi) hXBits
    simp only [Vector.getElem_mapRange] at hi'
    rw [hi']
    exact fieldToBits_isBool nBits _ i hi
  specialize hSign hxBool
  rw [hXBits, fromBits_fieldToBits_val hp_lt] at hSign
  refine ⟨hCurve, ?_⟩
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  by_cases h1 : i < nBits
  · simp only [h1, ↓reduceDIte]
    have := congrArg (fun v => v[i]'h1) hY_bits
    simp only [Vector.getElem_ofFn] at this
    exact this
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i < 255
    · simp only [h2, ↓reduceIte]
      have hj := hPad ⟨i - nBits, by omega⟩
      have hidx : nBits + (i - nBits) = i := by omega
      have hb := congrArg (fun v => v[i]'hi) h_input.1
      simp only [eval_fields, Vector.getElem_map] at hb
      simp only [slicePadBits, Vector.getElem_ofFn, hidx] at hj
      rw [← hb, hj]
    · simp only [h2, ↓reduceIte]
      have hi255 : i = 255 := by omega
      subst hi255
      have hb := congrArg (fun v => v[255]'(by decide)) h_input.1
      simp only [eval_fields, Vector.getElem_map] at hb
      rw [← hb, ← hSignEq, hSign]

theorem completeness (c : CurveParams (F p)) (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit.WithHint.Completeness (F p) (Input := Inputs) (Output := fieldPair)
      (main c nBits hn hn255 hp_lt hp_sum)
      (fun input _ _ => ProverAssumptions c nBits hn255 input) (fun _ _ _ => True) := by
  circuit_proof_start [AliasCheck.circuitN, Bits2Num.circuit, BabyCheck.circuit, BabyCheck.Spec,
    Num2Bits_strict.circuitN, CompConstant.circuitN, pointToBits]
  obtain ⟨hBitsBool, hCurve, hEnc⟩ := h_assumptions
  obtain ⟨hY, hx, hXBits, hSign⟩ := h_env
  simp only [mul_zero, add_zero] at hY hx hXBits hSign ⊢
  change Vector (F p) 256 at input_bits
  have hYBits_eval : eval env.toEnvironment (sliceYBits nBits hn255 input_var.bits) =
      Vector.ofFn fun (i : Fin nBits) => input_bits[i.val]'(by omega) := by
    apply Vector.ext
    intro i hi
    have hb := congrArg (fun v => v[i]'(by omega)) h_input.1
    simp only [sliceYBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn] at hb ⊢
    exact hb
  have hYBool : ∀ i (hi : i < nBits),
      (eval env.toEnvironment (sliceYBits nBits hn255 input_var.bits))[i] = 0 ∨
      (eval env.toEnvironment (sliceYBits nBits hn255 input_var.bits))[i] = 1 := by
    rw [hYBits_eval]
    intro i hi
    simp only [Vector.getElem_ofFn]
    exact hBitsBool i (by omega)
  have hY_val_lt : fromBits ((eval env.toEnvironment (sliceYBits nBits hn255 input_var.bits)).map ZMod.val) < p := by
    rw [hYBits_eval]
    have hy_bits : Vector.ofFn (fun (i : Fin nBits) => input_bits[i.val]'(by omega)) =
        fieldToBits nBits (fieldFromBits (Vector.ofFn fun (i : Fin nBits) => input_bits[i.val]'(by omega))) := by
      apply Vector.ext
      intro i hi
      have hbi := congrArg (fun v => v[i]'(by omega)) hEnc
      simp only [Vector.getElem_ofFn, hi, ↓reduceDIte] at hbi
      simp only [Vector.getElem_ofFn] at hbi ⊢
      exact hbi
    rw [hy_bits, fromBits_fieldToBits_val hp_lt]
    exact ZMod.val_lt _
  have hY_spec := hY hYBool
  have hY_eq : env.get (i₀ + (CompConstant.numPairs nBits +
      (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1)))) =
      fieldFromBits (Vector.ofFn fun (i : Fin nBits) => input_bits[i.val]'(by omega)) := by
    rw [hY_spec.1, hYBits_eval]
  have hxBool : ∀ i < nBits,
      env.get (i₀ + (CompConstant.numPairs nBits +
        (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1))) + 1 + 1 + 2 + i) = 0 ∨
      env.get (i₀ + (CompConstant.numPairs nBits +
        (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1))) + 1 + 1 + 2 + i) = 1 := by
    intro i hi
    have hi' := congrArg (fun v => v[i]'hi) hXBits
    simp only [Vector.getElem_mapRange] at hi'
    rw [hi']
    exact fieldToBits_isBool nBits _ i hi
  refine ⟨⟨hYBool, hY_val_lt⟩, ?_, hYBool, ?_, hxBool, ?_⟩
  · intro j
    have hb := congrArg (fun v => v[nBits + j.val]'(by omega)) h_input.1
    have he := congrArg (fun v => v[nBits + j.val]'(by omega)) hEnc
    simp only [eval_fields, Vector.getElem_map] at hb
    simp only [Vector.getElem_ofFn] at he
    have hge : ¬ (nBits + j.val < nBits) := by omega
    have hlt255 : nBits + j.val < 255 := by omega
    simp only [hge, ↓reduceDIte, hlt255, ↓reduceIte] at he
    simp only [slicePadBits, Vector.getElem_ofFn]
    rw [hb, he]
  · rw [hx, hY_eq]
    exact hCurve
  · have hSign' := hSign hxBool
    rw [hXBits, fromBits_fieldToBits_val hp_lt, hx] at hSign'
    have hb := congrArg (fun v => v[255]'(by decide)) h_input.1
    have he := congrArg (fun v => v[255]'(by decide)) hEnc
    simp only [eval_fields, Vector.getElem_map] at hb
    simp only [Vector.getElem_ofFn] at he
    have hge : ¬ (255 < nBits) := by omega
    simp only [hge, ↓reduceDIte, lt_self_iff_false, ↓reduceIte] at he
    rw [hSign', hb, he]

def circuitN (c : CurveParams (F p)) (nBits : ℕ) (hn : 0 < nBits) (hn255 : nBits ≤ 255)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit.WithHint (F p) Inputs fieldPair where
  main := main c nBits hn hn255 hp_lt hp_sum
  elaborated := elaborated c nBits hn hn255 hp_lt hp_sum
  Assumptions input _ := Assumptions input
  ProverAssumptions input _ _ := ProverAssumptions c nBits hn255 input
  Spec input output _ := Spec c nBits input output
  soundness := soundness c nBits hn hn255 hp_lt hp_sum
  completeness := completeness c nBits hn hn255 hp_lt hp_sum
  computableWitnesses := by
    computable_witnesses [AliasCheck.circuitN, Bits2Num.circuit, BabyCheck.circuit,
      Num2Bits_strict.circuitN, CompConstant.circuitN, sliceYBits, slicePadBits]

/-- 254-bit `Bits2Point_Strict` circuit for BN254 BabyJubjub (`pointbits.circom`). -/
def circuitBN254 : GeneralFormalCircuit.WithHint (F pBN254) Inputs fieldPair :=
  circuitN babyJubjub.toCurveParams 254 (by decide) (by decide)
    (inferInstance : Fact (pBN254 < 2 ^ 254)).elim CompConstant.hp_sumBits_254

/-- 255-bit `Bits2Point_Strict` circuit for BLS12-381 Jubjub. -/
def circuitBLS12_381 : GeneralFormalCircuit.WithHint (F pBLS12_381) Inputs fieldPair :=
  circuitN jubjub.toCurveParams 255 (by decide) (by decide)
    (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim CompConstant.hp_sumBits_255

end Bits2Point_Strict

end Circomlib
