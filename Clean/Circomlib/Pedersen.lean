module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Specs.TwistedEdwardsOrder
public import Clean.Circomlib.BabyJub
public import Clean.Circomlib.Montgomery
public import Clean.Circomlib.EscalarMulFix

@[expose] public section

open Clean
open Utils.Bits
open Specs.TwistedEdwards

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/pedersen.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## Pedersen Mathematical Specification -/

/-- Signed 4-bit Pedersen window scalar: `(1 - 2 * b[3]) * (1 + b[0] + 2*b[1] + 4*b[2]) ∈ [-8, 8] \ {0}`. -/
def window4Scalar (b : Vector (F p) 4) : ℤ :=
  let mag : ℕ := 1 + fromBits (#v[b[0], b[1], b[2]].map ZMod.val)
  if b[3] = 0 then (mag : ℤ) else -(mag : ℤ)

/-- Extract the `j`-th 4-bit window of a bit vector (zero-padded past `len`). -/
def pedersenWindowBits {len : ℕ} (e : Vector (F p) len) (j : ℕ) : Vector (F p) 4 :=
  Vector.ofFn fun (r : Fin 4) =>
    if h : 4 * j + r.val < len then e[4 * j + r.val]'h else 0

/-- Signed integer scalar accumulated across the first `m` 4-bit windows (weighted by `32^j`). -/
def pedersenSegmentScalar {len : ℕ} (e : Vector (F p) len) : ℕ → ℤ
  | 0 => 0
  | m + 1 => pedersenSegmentScalar e m + window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m

/-- Number of 200-bit segments needed for an `n`-bit message (`((n - 1) / 200) + 1 ≥ 1`). -/
def pedersenNSegments (n : ℕ) : ℕ := (n - 1) / 200 + 1

/-- Number of 4-bit windows in the last segment of an `n`-bit message (at most 50). -/
def pedersenLastWindows (n : ℕ) : ℕ :=
  let nSegs := pedersenNSegments n
  let nBits := n - (nSegs - 1) * 200
  (nBits - 1) / 4 + 1

/-- Number of 4-bit windows in segment `i` of an `n`-bit message (`50` for all non-final segments). -/
def pedersenSegWindows (n i : ℕ) : ℕ :=
  if i = pedersenNSegments n - 1 then pedersenLastWindows n else 50

/-- Slice `len` bits starting at `start` from an `n`-bit value vector, zero-padding past `n`. -/
def pedersenSliceBitsVal (n start len : ℕ) (e : Vector (F p) n) : Vector (F p) len :=
  Vector.ofFn fun (j : Fin len) =>
    if h : start + j.val < n then e[start + j.val]'h else 0

/-- Pure specification of the circomlib Pedersen hash on a Twisted Edwards curve `c`:
partitions `e` into 200-bit segments (zero-padding the final window to a multiple of 4 bits),
computes `[pedersenSegmentScalar slice_i nWindows_i] bases[i]` for each segment `i`, and sums
the resulting curve points. -/
def pedersenHash (c : CurveParams (F p)) {n : ℕ}
    (bases : Vector (F p × F p) (pedersenNSegments n)) (e : Vector (F p) n) : F p × F p :=
  Fin.foldl (pedersenNSegments n) (fun acc (i : Fin (pedersenNSegments n)) =>
    let nw := pedersenSegWindows n i.val
    let slice := pedersenSliceBitsVal n (200 * i.val) (4 * nw) e
    c.edAdd acc (c.edZSMul bases[i.val] (pedersenSegmentScalar slice nw))) edId

private lemma window4Scalar_bounds (b : Vector (F p) 4)
    (hb : ∀ i (_ : i < 4), IsBool b[i]) :
    1 ≤ (window4Scalar b).natAbs ∧ (window4Scalar b).natAbs ≤ 8 := by
  have h0 := hb 0 (by decide)
  have h1 := hb 1 (by decide)
  have h2 := hb 2 (by decide)
  have hfb : fromBits (#v[b[0], b[1], b[2]].map ZMod.val) ≤ 7 := by
    have hsum : fromBits (#v[b[0], b[1], b[2]].map ZMod.val) =
        b[0].val + 2 * b[1].val + 4 * b[2].val := by
      simp [fromBits, Fin.foldl]
      ring
    rw [hsum]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h0, h1, h2, ZMod.val_one]
  unfold window4Scalar
  split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega

private lemma pedersenWindowBits_isBool {len : ℕ} (e : Vector (F p) len)
    (he : ∀ i (_ : i < len), IsBool e[i]) (j : ℕ) :
    ∀ r (_ : r < 4), IsBool (pedersenWindowBits e j)[r] := by
  intro r hr
  simp only [pedersenWindowBits, Vector.getElem_ofFn]
  split_ifs with h
  · exact he (4 * j + r) h
  · exact Or.inl rfl

private lemma pedersenSegmentScalar_bound {len : ℕ} (e : Vector (F p) len)
    (he : ∀ i (_ : i < len), IsBool e[i]) (m : ℕ) :
    31 * (pedersenSegmentScalar e m).natAbs ≤ 8 * (32 ^ m - 1) := by
  induction m with
  | zero => simp [pedersenSegmentScalar]
  | succ m ih =>
    rw [pedersenSegmentScalar]
    have hw := window4Scalar_bounds (pedersenWindowBits e m) (pedersenWindowBits_isBool e he m)
    have htri : (pedersenSegmentScalar e m +
        window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m).natAbs ≤
        (pedersenSegmentScalar e m).natAbs +
          (window4Scalar (pedersenWindowBits e m)).natAbs * 32 ^ m := by
      calc (pedersenSegmentScalar e m +
            window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m).natAbs
          ≤ (pedersenSegmentScalar e m).natAbs +
            (window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m).natAbs :=
            Int.natAbs_add_le _ _
        _ = (pedersenSegmentScalar e m).natAbs +
            (window4Scalar (pedersenWindowBits e m)).natAbs * 32 ^ m := by
            rw [Int.natAbs_mul, Int.natAbs_pow]; simp
    have hpow_ge : 1 ≤ 32 ^ m := Nat.one_le_pow m 32 (by decide)
    have hpow_succ : 32 ^ (m + 1) = 32 * 32 ^ m := by rw [pow_succ']
    have hw8 : (window4Scalar (pedersenWindowBits e m)).natAbs * 32 ^ m ≤ 8 * 32 ^ m :=
      Nat.mul_le_mul_right _ hw.2
    omega

private lemma pedersenSegmentScalar_ne_zero {len : ℕ} (e : Vector (F p) len)
    (he : ∀ i (_ : i < len), IsBool e[i]) {m : ℕ} (hm : 0 < m) :
    pedersenSegmentScalar e m ≠ 0 := by
  cases m with
  | zero => omega
  | succ m =>
    rw [pedersenSegmentScalar]
    have hw := window4Scalar_bounds (pedersenWindowBits e m) (pedersenWindowBits_isBool e he m)
    have hb := pedersenSegmentScalar_bound e he m
    have hpow_ge : 1 ≤ 32 ^ m := Nat.one_le_pow m 32 (by decide)
    have hterm : 32 ^ m ≤ (window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      have h32 : (32 : ℤ).natAbs = 32 := by decide
      rw [h32]
      calc 32 ^ m = 1 * 32 ^ m := (one_mul _).symm
        _ ≤ (window4Scalar (pedersenWindowBits e m)).natAbs * 32 ^ m :=
            Nat.mul_le_mul_right _ hw.1
    intro h0
    have heq : pedersenSegmentScalar e m = -(window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m) :=
      eq_neg_of_add_eq_zero_left h0
    have habs : (pedersenSegmentScalar e m).natAbs =
        (window4Scalar (pedersenWindowBits e m) * (32 : ℤ) ^ m).natAbs := by
      rw [heq, Int.natAbs_neg]
    omega

private lemma edwards2Montgomery_edNeg (P : F p × F p) :
    edwards2Montgomery (edNeg P) = ((edwards2Montgomery P).1, -(edwards2Montgomery P).2) := by
  simp only [edwards2Montgomery, edNeg, Prod.mk.injEq, true_and]
  exact div_neg _

/-! ## Window4 (`pedersen.circom`) -/

namespace Window4

structure Inputs (F : Type) where
  inp : Vector F 4
  baseX : F
  baseY : F
deriving ProvableStruct

structure Outputs (F : Type) where
  outX : F
  outY : F
  out8X : F
  out8Y : F
deriving ProvableStruct

def low3 (inp : Vector (Expression (F p)) 4) : Vector (Expression (F p)) 3 :=
  #v[inp[0], inp[1], inp[2]]

@[local computable_witnesses_law]
private lemma eval_low3 (inp : Vector (Expression (F p)) 4) (env : Environment (F p)) :
    (eval env (low3 inp) : Vector (F p) 3) =
      #v[(eval env inp : Vector (F p) 4)[0], (eval env inp : Vector (F p) 4)[1],
        (eval env inp : Vector (F p) 4)[2]] := by
  apply Vector.ext
  intro i hi
  match i with
  | 0 => simp only [low3, eval_fields, Vector.getElem_map, Vector.getElem_mk]; rfl
  | 1 => simp only [low3, eval_fields, Vector.getElem_map, Vector.getElem_mk]; rfl
  | 2 => simp only [low3, eval_fields, Vector.getElem_map, Vector.getElem_mk]; rfl

def main (c : CompleteCurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let w ← WindowMulFix.circuit c ⟨low3 input.inp, input.baseX, input.baseY⟩
  let outY <== -w.outY * (2 : F p) * input.inp[3] + w.outY
  return ⟨w.outX, outY, w.out8X, w.out8Y⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : Inputs (F p)) : Prop :=
  (∀ i (_ : i < 4), IsBool input.inp[i]) ∧
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P 16 ∧
    (input.baseX, input.baseY) = edwards2Montgomery P

def Spec (c : CompleteCurveParams (F p)) (input : Inputs (F p)) (output : Outputs (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P 16 →
    (input.baseX, input.baseY) = edwards2Montgomery P →
    (output.outX, output.outY) = edwards2Montgomery (c.edZSMul P (window4Scalar input.inp)) ∧
    (output.out8X, output.out8Y) = edwards2Montgomery (c.edSMul P 8)

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs Outputs (main c) := by
  elaborate_circuit_with {
    localLength _ := 26
    output _ i₀ :=
      ⟨var { index := i₀ + 23 },
       var { index := i₀ + 25 },
       var { index := i₀ + 20 },
       var { index := i₀ + 21 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [WindowMulFix.circuit, WindowMulFix.Assumptions, WindowMulFix.Spec]
  obtain ⟨hbool, hP_ex⟩ := h_assumptions
  obtain ⟨hw, houtY⟩ := h_holds
  have hlow_eval : eval env (low3 input_var_inp) = #v[input_inp[0], input_inp[1], input_inp[2]] := by
    rw [eval_low3, h_input.1]
  have hlow_bool : ∀ i (_ : i < 3), IsBool (eval env (low3 input_var_inp))[i] := by
    rw [hlow_eval]
    intro i hi
    match i with
    | 0 => exact hbool 0 (by decide)
    | 1 => exact hbool 1 (by decide)
    | 2 => exact hbool 2 (by decide)
  have hw' := hw ⟨hlow_bool, hP_ex⟩
  intro P hP hord hbase
  obtain ⟨hout_pos, hout8⟩ := hw' P hP hord hbase
  rw [hlow_eval] at hout_pos
  refine ⟨?_, hout8⟩
  have hposX := congrArg Prod.fst hout_pos; dsimp only at hposX
  have hposY := congrArg Prod.snd hout_pos; dsimp only at hposY
  unfold window4Scalar
  rcases hbool 3 (by decide) with hb3 | hb3
  · simp only [hb3, ↓reduceIte, c.edZSMul_ofNat]
    have hy : env.get (i₀ + 25) = env.get (i₀ + 24) := by rw [houtY, hb3]; ring
    rw [hy]
    exact hout_pos
  · simp only [hb3, one_ne_zero, ↓reduceIte, c.edZSMul_neg P, c.edZSMul_ofNat,
      edwards2Montgomery_edNeg]
    have hy : env.get (i₀ + 25) = -env.get (i₀ + 24) := by rw [houtY, hb3]; ring
    exact Prod.ext hposX (by rw [hy, hposY])

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [WindowMulFix.circuit, WindowMulFix.Assumptions, WindowMulFix.Spec]
  obtain ⟨hbool, hP_ex⟩ := h_assumptions
  have hlow_eval : eval env.toEnvironment (low3 input_var_inp) =
      #v[input_inp[0], input_inp[1], input_inp[2]] := by
    rw [eval_low3, h_input.1]
  have hlow_bool : ∀ i (_ : i < 3), IsBool (eval env.toEnvironment (low3 input_var_inp))[i] := by
    rw [hlow_eval]
    intro i hi
    match i with
    | 0 => exact hbool 0 (by decide)
    | 1 => exact hbool 1 (by decide)
    | 2 => exact hbool 2 (by decide)
  exact ⟨⟨hlow_bool, hP_ex⟩, h_env.2⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Inputs Outputs where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [WindowMulFix.circuit]

end Window4

/-! ## Segment (`pedersen.circom`) -/

namespace PedersenSegment

structure InputsN (nBits : ℕ) (F : Type) where
  inp : Vector F nBits
  baseX : F
  baseY : F
deriving ProvableStruct

abbrev Inputs (nWindows : ℕ) := InputsN (4 * nWindows)

/-- Loop state carried between windows inside `Segment`: running Montgomery sum and previous `8 * base`. -/
structure LoopState (F : Type) where
  accX : F
  accY : F
  out8X : F
  out8Y : F
deriving ProvableStruct

/-- Extract the `j`-th 4-bit window of a `4 * nWindows`-bit expression vector. -/
def winSlice {nWindows : ℕ} (inp : Vector (Expression (F p)) (4 * nWindows)) (j : ℕ) :
    Vector (Expression (F p)) 4 :=
  Vector.ofFn fun (r : Fin 4) =>
    if h : 4 * j + r.val < 4 * nWindows then inp[4 * j + r.val]'h else 0

@[local computable_witnesses_law]
private lemma eval_winSlice {nWindows : ℕ} (inp : Vector (Expression (F p)) (4 * nWindows)) (j : ℕ)
    (env : Environment (F p)) :
    eval env (winSlice inp j) = pedersenWindowBits (eval env inp) j := by
  apply Vector.ext
  intro r hr
  simp only [winSlice, pedersenWindowBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · simp [Expression.eval]

/- Single iteration `i ≥ 1` of `Segment`:
doubles previous `out8` twice (`4 * 8 = 32`), runs `Window4`, and adds to the running accumulator. -/
namespace Step

structure Inputs (F : Type) where
  win : Vector F 4
  state : LoopState F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var LoopState (F p)) := do
  let d1 ← MontgomeryDouble.circuit c.toCurveParams (input.state.out8X, input.state.out8Y)
  let d2 ← MontgomeryDouble.circuit c.toCurveParams (d1.1, d1.2)
  let w ← Window4.circuit c ⟨input.win, d2.1, d2.2⟩
  let add ← MontgomeryAdd.circuit c.toCurveParams ⟨input.state.accX, input.state.accY, w.outX, w.outY⟩
  return ⟨add.1, add.2, w.out8X, w.out8Y⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : Inputs (F p)) : Prop :=
  (∀ r (_ : r < 4), IsBool input.win[r]) ∧
  ∃ (P : F p × F p) (j : ℕ) (acc : ℤ),
    c.onCurve P ∧ c.HasOrderGt P (32 ^ (j + 2)) ∧
    acc ≠ 0 ∧ 31 * acc.natAbs ≤ 8 * (32 ^ (j + 1) - 1) ∧
    (input.state.accX, input.state.accY) = edwards2Montgomery (c.edZSMul P acc) ∧
    (input.state.out8X, input.state.out8Y) = edwards2Montgomery (c.edSMul P (8 * 32 ^ j))

def Spec (c : CompleteCurveParams (F p)) (input : Inputs (F p)) (output : LoopState (F p)) : Prop :=
  ∀ (P : F p × F p) (j : ℕ) (acc : ℤ),
    c.onCurve P → c.HasOrderGt P (32 ^ (j + 2)) →
    acc ≠ 0 → 31 * acc.natAbs ≤ 8 * (32 ^ (j + 1) - 1) →
    (input.state.accX, input.state.accY) = edwards2Montgomery (c.edZSMul P acc) →
    (input.state.out8X, input.state.out8Y) = edwards2Montgomery (c.edSMul P (8 * 32 ^ j)) →
    (output.accX, output.accY) =
      edwards2Montgomery (c.edZSMul P (acc + window4Scalar input.win * (32 : ℤ) ^ (j + 1))) ∧
    (output.out8X, output.out8Y) = edwards2Montgomery (c.edSMul P (8 * 32 ^ (j + 1)))

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs LoopState (main c) := by
  elaborate_circuit_with {
    localLength _ := 37
    output _ i₀ :=
      ⟨var { index := i₀ + 35 },
       var { index := i₀ + 36 },
       var { index := i₀ + 28 },
       var { index := i₀ + 29 }⟩
  } using by
    simp +arith only [circuit_norm]

private lemma step_math (c : CompleteCurveParams (F p)) {P : F p × F p} (hP : c.onCurve P)
    {j : ℕ} {acc : ℤ} (hord : c.HasOrderGt P (32 ^ (j + 2)))
    (hacc0 : acc ≠ 0) (hacc_bd : 31 * acc.natAbs ≤ 8 * (32 ^ (j + 1) - 1))
    (win : Vector (F p) 4) (hwin : ∀ r (_ : r < 4), IsBool win[r]) :
    let m (z : ℤ) := edwards2Montgomery (c.edZSMul P z)
    let mN (k : ℕ) := edwards2Montgomery (c.edSMul P k)
    let Pnext := c.edSMul P (32 ^ (j + 1))
    2 * c.montB * (mN (8 * 32 ^ j)).2 ≠ 0 ∧
    c.montDouble (mN (8 * 32 ^ j)) = mN (16 * 32 ^ j) ∧
    2 * c.montB * (mN (16 * 32 ^ j)).2 ≠ 0 ∧
    c.montDouble (mN (16 * 32 ^ j)) = edwards2Montgomery Pnext ∧
    c.onCurve Pnext ∧
    c.HasOrderGt Pnext 16 ∧
    c.edZSMul Pnext (window4Scalar win) = c.edZSMul P (window4Scalar win * (32 : ℤ) ^ (j + 1)) ∧
    c.edSMul Pnext 8 = c.edSMul P (8 * 32 ^ (j + 1)) ∧
    (m (window4Scalar win * (32 : ℤ) ^ (j + 1))).1 - (m acc).1 ≠ 0 ∧
    c.montAdd (m acc) (m (window4Scalar win * (32 : ℤ) ^ (j + 1))) =
      m (acc + window4Scalar win * (32 : ℤ) ^ (j + 1)) := by
  have hpow_ge : 1 ≤ 32 ^ j := Nat.one_le_pow j 32 (by decide)
  have hpow1 : 32 ^ (j + 1) = 32 * 32 ^ j := by rw [pow_succ']
  have hpow2 : 32 ^ (j + 2) = 32 * 32 ^ (j + 1) := by rw [pow_succ']
  have hd1_pos : 0 < 8 * 32 ^ j := by omega
  have hd1_bd : 4 * (8 * 32 ^ j) ≤ 32 ^ (j + 2) := by omega
  have hd1_v : 2 * c.montB * (edwards2Montgomery (c.edSMul P (8 * 32 ^ j))).2 ≠ 0 := by
    have h := (c.edZSMul_m2e_assumptions hP hord (z := ((8 * 32 ^ j : ℕ) : ℤ)) (by omega)
      (by simp only [Int.natAbs_natCast]; omega)).2.2
    rw [c.edZSMul_ofNat] at h
    exact h
  have hd1_eq : c.montDouble (edwards2Montgomery (c.edSMul P (8 * 32 ^ j))) =
      edwards2Montgomery (c.edSMul P (16 * 32 ^ j)) := by
    have h := c.montDouble_edwards2Montgomery_edSMul hP hord hd1_pos hd1_bd
    rw [show 2 * (8 * 32 ^ j) = 16 * 32 ^ j by ring] at h
    exact h
  have hd2_pos : 0 < 16 * 32 ^ j := by omega
  have hd2_bd : 4 * (16 * 32 ^ j) ≤ 32 ^ (j + 2) := by omega
  have hd2_v : 2 * c.montB * (edwards2Montgomery (c.edSMul P (16 * 32 ^ j))).2 ≠ 0 := by
    have h := (c.edZSMul_m2e_assumptions hP hord (z := ((16 * 32 ^ j : ℕ) : ℤ)) (by omega)
      (by simp only [Int.natAbs_natCast]; omega)).2.2
    rw [c.edZSMul_ofNat] at h
    exact h
  have hd2_eq : c.montDouble (edwards2Montgomery (c.edSMul P (16 * 32 ^ j))) =
      edwards2Montgomery (c.edSMul P (32 ^ (j + 1))) := by
    have h := c.montDouble_edwards2Montgomery_edSMul hP hord hd2_pos hd2_bd
    rw [show 2 * (16 * 32 ^ j) = 32 ^ (j + 1) by omega] at h
    exact h
  have hPnext_curve : c.onCurve (c.edSMul P (32 ^ (j + 1))) := c.edSMul_onCurve hP _
  have hPnext_ord : c.HasOrderGt (c.edSMul P (32 ^ (j + 1))) 16 := by
    intro t ht1 ht16
    rw [← c.edSMul_mul hP]
    have hmul_pos : 1 ≤ 32 ^ (j + 1) * t := Nat.mul_pos (by omega) ht1
    have hmul_le : 32 ^ (j + 1) * t ≤ 32 ^ (j + 2) := by
      calc 32 ^ (j + 1) * t ≤ 32 ^ (j + 1) * 16 := Nat.mul_le_mul_left _ ht16
        _ ≤ 32 ^ (j + 2) := by omega
    exact hord (32 ^ (j + 1) * t) hmul_pos hmul_le
  have hmul_z : c.edZSMul (c.edSMul P (32 ^ (j + 1))) (window4Scalar win) =
      c.edZSMul P (window4Scalar win * (32 : ℤ) ^ (j + 1)) := by
    rw [← c.edZSMul_mul hP (32 ^ (j + 1)) (window4Scalar win)]
    congr 1
    push_cast
    ring
  have hmul_8 : c.edSMul (c.edSMul P (32 ^ (j + 1))) 8 = c.edSMul P (8 * 32 ^ (j + 1)) := by
    rw [← c.edSMul_mul hP, mul_comm]
  have hw := window4Scalar_bounds win hwin
  set b : ℤ := window4Scalar win * (32 : ℤ) ^ (j + 1)
  have hb_abs : b.natAbs = (window4Scalar win).natAbs * 32 ^ (j + 1) := by
    simp only [b, Int.natAbs_mul, Int.natAbs_pow]; simp
  have hb_ge : 32 ^ (j + 1) ≤ b.natAbs := by
    rw [hb_abs]
    calc 32 ^ (j + 1) = 1 * 32 ^ (j + 1) := (one_mul _).symm
      _ ≤ (window4Scalar win).natAbs * 32 ^ (j + 1) := Nat.mul_le_mul_right _ hw.1
  have hb_le : b.natAbs ≤ 8 * 32 ^ (j + 1) := by
    rw [hb_abs]
    exact Nat.mul_le_mul_right _ hw.2
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0] at hb_ge; simp at hb_ge
  have hab_ne : acc ≠ b := by
    intro h; rw [h] at hacc_bd; omega
  have hab_neg : acc ≠ -b := by
    intro h
    have habs : acc.natAbs = b.natAbs := by rw [h, Int.natAbs_neg]
    omega
  have hsum_bd : 2 * (acc.natAbs + b.natAbs) ≤ 32 ^ (j + 2) := by omega
  have hdu : (edwards2Montgomery (c.edZSMul P b)).1 - (edwards2Montgomery (c.edZSMul P acc)).1 ≠ 0 :=
    c.edZSMul_mont_u_ne hP hord hacc0 hb0 hab_ne hab_neg (by omega) (by omega) (by omega)
  have hadd_eq : c.montAdd (edwards2Montgomery (c.edZSMul P acc))
      (edwards2Montgomery (c.edZSMul P b)) =
      edwards2Montgomery (c.edZSMul P (acc + b)) :=
    c.montAdd_edwards2Montgomery_edZSMul hP hord hacc0 hb0 hab_ne hab_neg hsum_bd
  exact ⟨hd1_v, hd1_eq, hd2_v, hd2_eq, hPnext_curve, hPnext_ord, hmul_z, hmul_8, hdu, hadd_eq⟩

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions, MontgomeryDouble.Spec,
    Window4.circuit, Window4.Assumptions, Window4.Spec,
    MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  obtain ⟨hwin, _⟩ := h_assumptions
  obtain ⟨hd1, hd2, hw, hadd⟩ := h_holds
  intro P j acc hP hord hacc0 hacc_bd hacc_eq hout8_eq
  obtain ⟨hd1_v, hd1_eq, hd2_v, hd2_eq, hPnext_c, hPnext_ord, hmul_z, hmul_8, hdu, hadd_eq⟩ :=
    step_math c hP hord hacc0 hacc_bd input_win hwin
  have ho8X := congrArg Prod.fst hout8_eq; dsimp only at ho8X
  have ho8Y := congrArg Prod.snd hout8_eq; dsimp only at ho8Y
  have hd1' : (env.get (i₀ + 2), env.get (i₀ + 3)) = edwards2Montgomery (c.edSMul P (16 * 32 ^ j)) := by
    have h := hd1 (by rw [ho8Y]; exact hd1_v)
    rw [ho8X, ho8Y, Prod.mk.eta] at h
    exact h.trans hd1_eq
  have hd1X := congrArg Prod.fst hd1'; dsimp only at hd1X
  have hd1Y := congrArg Prod.snd hd1'; dsimp only at hd1Y
  have hd2' : (env.get (i₀ + 6), env.get (i₀ + 7)) =
      edwards2Montgomery (c.edSMul P (32 ^ (j + 1))) := by
    have h := hd2 (by rw [hd1Y]; exact hd2_v)
    rw [hd1X, hd1Y, Prod.mk.eta] at h
    exact h.trans hd2_eq
  obtain ⟨hw_out, hw_8⟩ := hw ⟨hwin, c.edSMul P (32 ^ (j + 1)), hPnext_c, hPnext_ord, hd2'⟩
    (c.edSMul P (32 ^ (j + 1))) hPnext_c hPnext_ord hd2'
  rw [hmul_z] at hw_out
  rw [hmul_8] at hw_8
  have hwX := congrArg Prod.fst hw_out; dsimp only at hwX
  have hwY := congrArg Prod.snd hw_out; dsimp only at hwY
  have haX := congrArg Prod.fst hacc_eq; dsimp only at haX
  have haY := congrArg Prod.snd hacc_eq; dsimp only at haY
  have hadd' : (env.get (i₀ + 35), env.get (i₀ + 36)) =
      edwards2Montgomery (c.edZSMul P (acc + window4Scalar input_win * (32 : ℤ) ^ (j + 1))) := by
    have h := hadd (by rw [hwX, haX]; exact hdu)
    rw [haX, haY, hwX, hwY, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans hadd_eq
  have h28 : i₀ + 28 = i₀ + 4 + 4 + 20 := by omega
  have h29 : i₀ + 29 = i₀ + 4 + 4 + 21 := by omega
  rw [h28, h29]
  exact ⟨hadd', hw_8⟩

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions, MontgomeryDouble.Spec,
    Window4.circuit, Window4.Assumptions, Window4.Spec,
    MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  obtain ⟨hwin, P, j, acc, hP, hord, hacc0, hacc_bd, hacc_eq, hout8_eq⟩ := h_assumptions
  obtain ⟨hd1, hd2, hw, _⟩ := h_env
  obtain ⟨hd1_v, hd1_eq, hd2_v, hd2_eq, hPnext_c, hPnext_ord, hmul_z, _, hdu, _⟩ :=
    step_math c hP hord hacc0 hacc_bd input_win hwin
  have ho8X := congrArg Prod.fst hout8_eq; dsimp only at ho8X
  have ho8Y := congrArg Prod.snd hout8_eq; dsimp only at ho8Y
  have hd1' : (env.get (i₀ + 2), env.get (i₀ + 3)) = edwards2Montgomery (c.edSMul P (16 * 32 ^ j)) := by
    have h := hd1 (by rw [ho8Y]; exact hd1_v)
    rw [ho8X, ho8Y, Prod.mk.eta] at h
    exact h.trans hd1_eq
  have hd1X := congrArg Prod.fst hd1'; dsimp only at hd1X
  have hd1Y := congrArg Prod.snd hd1'; dsimp only at hd1Y
  have hd2' : (env.get (i₀ + 6), env.get (i₀ + 7)) =
      edwards2Montgomery (c.edSMul P (32 ^ (j + 1))) := by
    have h := hd2 (by rw [hd1Y]; exact hd2_v)
    rw [hd1X, hd1Y, Prod.mk.eta] at h
    exact h.trans hd2_eq
  obtain ⟨hw_out, _⟩ := hw ⟨hwin, c.edSMul P (32 ^ (j + 1)), hPnext_c, hPnext_ord, hd2'⟩
    (c.edSMul P (32 ^ (j + 1))) hPnext_c hPnext_ord hd2'
  rw [hmul_z] at hw_out
  have hwX := congrArg Prod.fst hw_out; dsimp only at hwX
  have haX := congrArg Prod.fst hacc_eq; dsimp only at haX
  exact ⟨by rw [ho8Y]; exact hd1_v,
    by rw [hd1Y]; exact hd2_v,
    ⟨hwin, c.edSMul P (32 ^ (j + 1)), hPnext_c, hPnext_ord, hd2'⟩,
    by rw [hwX, haX]; exact hdu⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Inputs LoopState where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [MontgomeryDouble.circuit, Window4.circuit, MontgomeryAdd.circuit]

end Step

/- `Circuit.foldlRange (k + 1)` loop over windows `1 .. k + 1` of `Segment(k + 2)`. -/
namespace StepLoop

structure InputsN (nBits : ℕ) (F : Type) where
  inp : Vector F nBits
  init : LoopState F
deriving ProvableStruct

abbrev Inputs (k : ℕ) := InputsN (4 * (k + 2))

def main (c : CompleteCurveParams (F p)) (k : ℕ) (input : Var (Inputs k) (F p)) :
    Circuit (F p) (Var LoopState (F p)) :=
  Circuit.foldlRange (k + 1) input.init
    (fun st j => Step.circuit c ⟨winSlice input.inp (j.val + 1), st⟩)
    (by intro pair ofs; simp only [circuit_norm, Step.circuit])
    ⟨37, by intro pair ofs; simp only [circuit_norm, Step.circuit]⟩

def Assumptions (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p)) : Prop :=
  (∀ i (_ : i < 4 * (k + 2)), IsBool input.inp[i]) ∧
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P (32 ^ (k + 2)) ∧
    (input.init.accX, input.init.accY) =
      edwards2Montgomery (c.edZSMul P (pedersenSegmentScalar input.inp 1)) ∧
    (input.init.out8X, input.init.out8Y) = edwards2Montgomery (c.edSMul P 8)

def Spec (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p))
    (output : LoopState (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P (32 ^ (k + 2)) →
    (input.init.accX, input.init.accY) =
      edwards2Montgomery (c.edZSMul P (pedersenSegmentScalar input.inp 1)) →
    (input.init.out8X, input.init.out8Y) = edwards2Montgomery (c.edSMul P 8) →
    (output.accX, output.accY) =
      edwards2Montgomery (c.edZSMul P (pedersenSegmentScalar input.inp (k + 2))) ∧
    (output.out8X, output.out8Y) = edwards2Montgomery (c.edSMul P (8 * 32 ^ (k + 1)))

instance elaborated (c : CompleteCurveParams (F p)) (k : ℕ) :
    ElaboratedCircuit (F p) (Inputs k) LoopState (main c k) := by
  elaborate_circuit_with {
    localLength _ := (k + 1) * 37
    output _ i₀ :=
      ⟨var { index := i₀ + k * 37 + 35 },
       var { index := i₀ + k * 37 + 36 },
       var { index := i₀ + k * 37 + 28 },
       var { index := i₀ + k * 37 + 29 }⟩
  } using by
    simp only [circuit_norm, Nat.add_sub_cancel]

theorem soundness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Soundness (F p) (main c k) (Assumptions c k) (Spec c k) := by
  circuit_proof_start [Step.circuit, Step.Assumptions, Step.Spec]
  obtain ⟨hbool, _⟩ := h_assumptions
  obtain ⟨hstep0, hstepSucc⟩ := h_holds
  simp only [Nat.zero_mod] at hstep0
  intro P hP hord hinit_acc hinit_8
  have hwin_eval : ∀ j, eval env (winSlice input_var_inp j) = pedersenWindowBits input_inp j := by
    intro j; rw [eval_winSlice, h_input.1]
  have hwin_bool : ∀ j r (_ : r < 4), IsBool (eval env (winSlice input_var_inp j))[r] := by
    intro j; rw [hwin_eval j]; exact pedersenWindowBits_isBool input_inp hbool j
  let stAt (m : ℕ) : (F p × F p) × (F p × F p) :=
    match m with
    | 0 => ((input_init_accX, input_init_accY), (input_init_out8X, input_init_out8Y))
    | m' + 1 => ((env.get (i₀ + m' * 37 + 35), env.get (i₀ + m' * 37 + 36)),
                 (env.get (i₀ + m' * 37 + 28), env.get (i₀ + m' * 37 + 29)))
  have hinv : ∀ m (_ : m ≤ k + 1),
      (stAt m).1 = edwards2Montgomery (c.edZSMul P (pedersenSegmentScalar input_inp (m + 1))) ∧
      (stAt m).2 = edwards2Montgomery (c.edSMul P (8 * 32 ^ m)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [stAt, pow_zero, mul_one]
      exact ⟨hinit_acc, hinit_8⟩
    | succ m ih =>
      obtain ⟨hprev_acc, hprev_8⟩ := ih (by omega)
      have hord_m : c.HasOrderGt P (32 ^ (m + 2)) :=
        hord.mono (Nat.pow_le_pow_right (by decide) (by omega))
      have hacc0 : pedersenSegmentScalar input_inp (m + 1) ≠ 0 :=
        pedersenSegmentScalar_ne_zero input_inp hbool (by omega)
      have hacc_bd := pedersenSegmentScalar_bound input_inp hbool (m + 1)
      cases m with
      | zero =>
        simp only [stAt] at hprev_acc hprev_8 ⊢
        have hstep := hstep0 ⟨hwin_bool 1, P, 0, pedersenSegmentScalar input_inp 1,
          hP, hord_m, hacc0, hacc_bd, hprev_acc, hprev_8⟩
          P 0 (pedersenSegmentScalar input_inp 1) hP hord_m hacc0 hacc_bd hprev_acc hprev_8
        rw [hwin_eval 1] at hstep
        simp only [Nat.zero_mul, Nat.add_zero]
        exact hstep
      | succ m' =>
        simp only [stAt] at hprev_acc hprev_8 ⊢
        have hstep := hstepSucc m' (by omega) ⟨hwin_bool (m' + 2), P, m' + 1,
          pedersenSegmentScalar input_inp (m' + 2), hP, hord_m, hacc0, hacc_bd, hprev_acc, hprev_8⟩
          P (m' + 1) (pedersenSegmentScalar input_inp (m' + 2))
          hP hord_m hacc0 hacc_bd hprev_acc hprev_8
        rw [hwin_eval (m' + 2)] at hstep
        exact hstep
  exact hinv (k + 1) (le_refl _)

theorem completeness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Completeness (F p) (main c k) (Assumptions c k) := by
  circuit_proof_start [Step.circuit, Step.Assumptions, Step.Spec]
  obtain ⟨hbool, P, hP, hord, hinit_acc, hinit_8⟩ := h_assumptions
  obtain ⟨hstep0, hstepSucc⟩ := h_env
  simp only [Nat.zero_mod] at hstep0 ⊢
  have hwin_eval : ∀ j, eval env.toEnvironment (winSlice input_var_inp j) =
      pedersenWindowBits input_inp j := by
    intro j; rw [eval_winSlice, h_input.1]
  have hwin_bool : ∀ j r (_ : r < 4),
      IsBool (eval env.toEnvironment (winSlice input_var_inp j))[r] := by
    intro j; rw [hwin_eval j]; exact pedersenWindowBits_isBool input_inp hbool j
  let stAt (m : ℕ) : (F p × F p) × (F p × F p) :=
    match m with
    | 0 => ((input_init_accX, input_init_accY), (input_init_out8X, input_init_out8Y))
    | m' + 1 => ((env.get (i₀ + m' * 37 + 35), env.get (i₀ + m' * 37 + 36)),
                 (env.get (i₀ + m' * 37 + 28), env.get (i₀ + m' * 37 + 29)))
  have hinv : ∀ m (_ : m ≤ k + 1),
      (stAt m).1 = edwards2Montgomery (c.edZSMul P (pedersenSegmentScalar input_inp (m + 1))) ∧
      (stAt m).2 = edwards2Montgomery (c.edSMul P (8 * 32 ^ m)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [stAt, pow_zero, mul_one]
      exact ⟨hinit_acc, hinit_8⟩
    | succ m ih =>
      obtain ⟨hprev_acc, hprev_8⟩ := ih (by omega)
      have hord_m : c.HasOrderGt P (32 ^ (m + 2)) :=
        hord.mono (Nat.pow_le_pow_right (by decide) (by omega))
      have hacc0 : pedersenSegmentScalar input_inp (m + 1) ≠ 0 :=
        pedersenSegmentScalar_ne_zero input_inp hbool (by omega)
      have hacc_bd := pedersenSegmentScalar_bound input_inp hbool (m + 1)
      cases m with
      | zero =>
        simp only [stAt] at hprev_acc hprev_8 ⊢
        have hstep := hstep0 ⟨hwin_bool 1, P, 0, pedersenSegmentScalar input_inp 1,
          hP, hord_m, hacc0, hacc_bd, hprev_acc, hprev_8⟩
          P 0 (pedersenSegmentScalar input_inp 1) hP hord_m hacc0 hacc_bd hprev_acc hprev_8
        rw [hwin_eval 1] at hstep
        simp only [Nat.zero_mul, Nat.add_zero]
        exact hstep
      | succ m' =>
        simp only [stAt] at hprev_acc hprev_8 ⊢
        have hstep := hstepSucc m' (by omega) ⟨hwin_bool (m' + 2), P, m' + 1,
          pedersenSegmentScalar input_inp (m' + 2), hP, hord_m, hacc0, hacc_bd, hprev_acc, hprev_8⟩
          P (m' + 1) (pedersenSegmentScalar input_inp (m' + 2))
          hP hord_m hacc0 hacc_bd hprev_acc hprev_8
        rw [hwin_eval (m' + 2)] at hstep
        exact hstep
  refine ⟨⟨hwin_bool 1, P, 0, pedersenSegmentScalar input_inp 1,
      hP, hord.mono (Nat.pow_le_pow_right (by decide) (by omega)),
      pedersenSegmentScalar_ne_zero input_inp hbool (by decide),
      pedersenSegmentScalar_bound input_inp hbool 1, hinit_acc,
      by simp only [pow_zero, mul_one]; exact hinit_8⟩, fun m hm => ?_⟩
  obtain ⟨hprev_acc, hprev_8⟩ := hinv (m + 1) (by omega)
  simp only [stAt] at hprev_acc hprev_8
  exact ⟨hwin_bool (m + 2), P, m + 1, pedersenSegmentScalar input_inp (m + 2), hP,
    hord.mono (Nat.pow_le_pow_right (by decide) (by omega)),
    pedersenSegmentScalar_ne_zero input_inp hbool (by omega),
    pedersenSegmentScalar_bound input_inp hbool (m + 2), hprev_acc, hprev_8⟩

def circuit (c : CompleteCurveParams (F p)) (k : ℕ) :
    FormalCircuit (F p) (Inputs k) LoopState where
  main := main c k
  elaborated := elaborated c k
  Assumptions := Assumptions c k
  Spec := Spec c k
  soundness := soundness c k
  completeness := completeness c k
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 37 (Nat.succ_pos k)
    computable_witnesses [Step.circuit, winSlice, add_one_mul, Nat.sub_one_mul]

end StepLoop

def Assumptions (c : CompleteCurveParams (F p)) (nWindows : ℕ) (input : Inputs nWindows (F p)) :
    Prop :=
  (∀ i (_ : i < 4 * nWindows), IsBool input.inp[i]) ∧
  c.onCurve (input.baseX, input.baseY) ∧
  c.HasOrderGt (input.baseX, input.baseY) (32 ^ nWindows)

def Spec (c : CompleteCurveParams (F p)) (nWindows : ℕ) (input : Inputs nWindows (F p))
    (output : F p × F p) : Prop :=
  output = c.edZSMul (input.baseX, input.baseY) (pedersenSegmentScalar input.inp nWindows)

def segLocalLength (nWindows : ℕ) : ℕ := 30 + (nWindows - 1) * 37

def segOutBase (nWindows : ℕ) : ℕ := 28 + (nWindows - 1) * 37

private lemma seg_ends_math (c : CompleteCurveParams (F p)) {P : F p × F p} (hP : c.onCurve P)
    {nWindows : ℕ} (hnw : 1 ≤ nWindows) (hord : c.HasOrderGt P (32 ^ nWindows))
    (inp : Vector (F p) (4 * nWindows)) (hinp : ∀ i (_ : i < 4 * nWindows), IsBool inp[i]) :
    let S := pedersenSegmentScalar inp nWindows
    (P.1 ≠ 0 ∧ 1 - P.2 ≠ 0) ∧
    c.HasOrderGt P 16 ∧
    (edwards2Montgomery (c.edZSMul P S)).2 ≠ 0 ∧
    (edwards2Montgomery (c.edZSMul P S)).1 + 1 ≠ 0 ∧
    montgomery2Edwards (edwards2Montgomery (c.edZSMul P S)) = c.edZSMul P S := by
  have hpow : 32 ≤ 32 ^ nWindows := by
    calc 32 = 32 ^ 1 := (pow_one 32).symm
      _ ≤ 32 ^ nWindows := Nat.pow_le_pow_right (by decide) hnw
  have he2m := c.edZSMul_e2m_assumptions hP hord (z := (1 : ℕ)) (by decide) (by simp; omega)
  simp only [c.edZSMul_ofNat, c.edSMul_one] at he2m
  have hord16 : c.HasOrderGt P 16 := hord.mono (by omega)
  have hS0 : pedersenSegmentScalar inp nWindows ≠ 0 :=
    pedersenSegmentScalar_ne_zero inp hinp (by omega)
  have hSbd : 2 * (pedersenSegmentScalar inp nWindows).natAbs ≤ 32 ^ nWindows := by
    have hb := pedersenSegmentScalar_bound inp hinp nWindows
    have hpow_ge : 1 ≤ 32 ^ nWindows := Nat.one_le_pow nWindows 32 (by decide)
    omega
  have he2mS := c.edZSMul_e2m_assumptions hP hord hS0 hSbd
  have hm2eS := c.edZSMul_m2e_assumptions hP hord hS0 hSbd
  exact ⟨⟨he2m.1, he2m.2.1⟩, hord16, hm2eS.1, hm2eS.2.1,
    montgomery2Edwards_edwards2Montgomery he2mS.1 he2mS.2.1 he2mS.2.2 c.h2⟩

namespace OneWin

def main (c : CompleteCurveParams (F p)) (input : Var (Inputs 1) (F p)) :
    Circuit (F p) (Var fieldPair (F p)) := do
  let e2m ← Edwards2Montgomery.circuit (input.baseX, input.baseY)
  let w0 ← Window4.circuit c ⟨winSlice input.inp 0, e2m.1, e2m.2⟩
  Montgomery2Edwards.circuit (w0.outX, w0.outY)

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) (Inputs 1) fieldPair (main c) := by
  elaborate_circuit_with {
    localLength _ := 30
    output _ i₀ := (var { index := i₀ + 28 }, var { index := i₀ + 29 })
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c 1) (Spec c 1) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, Window4.circuit, Window4.Assumptions, Window4.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec]
  obtain ⟨hbool, hP, hord⟩ := h_assumptions
  obtain ⟨he2m_c, hw0_c, hm2e_c⟩ := h_holds
  obtain ⟨⟨hPx, hPy⟩, hord16, hSv, hSu, hm2e_id⟩ := seg_ends_math c hP (by decide) hord input_inp hbool
  have he2m' := he2m_c ⟨hPx, hPy⟩
  have hw0_eval : eval env (winSlice input_var_inp 0) = pedersenWindowBits input_inp 0 := by
    rw [eval_winSlice, h_input.1]
  have hw0_bool : ∀ r (_ : r < 4), IsBool (eval env (winSlice input_var_inp 0))[r] := by
    rw [hw0_eval]; exact pedersenWindowBits_isBool input_inp hbool 0
  obtain ⟨hw0_out, _⟩ := hw0_c ⟨hw0_bool, (input_baseX, input_baseY), hP, hord16, he2m'⟩
    (input_baseX, input_baseY) hP hord16 he2m'
  have hS1 : pedersenSegmentScalar input_inp 1 = window4Scalar (pedersenWindowBits input_inp 0) := by
    simp [pedersenSegmentScalar]
  rw [hw0_eval, ← hS1] at hw0_out
  have hx := congrArg Prod.fst hw0_out; dsimp only at hx
  have hy := congrArg Prod.snd hw0_out; dsimp only at hy
  have hm2e' := hm2e_c (by rw [hx, hy]; exact ⟨hSv, hSu⟩)
  rw [hx, hy, Prod.mk.eta] at hm2e'
  exact hm2e'.trans hm2e_id

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c 1) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, Window4.circuit, Window4.Assumptions, Window4.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec]
  obtain ⟨hbool, hP, hord⟩ := h_assumptions
  obtain ⟨he2m_c, hw0_c, _⟩ := h_env
  obtain ⟨⟨hPx, hPy⟩, hord16, hSv, hSu, _⟩ := seg_ends_math c hP (by decide) hord input_inp hbool
  have he2m' := he2m_c ⟨hPx, hPy⟩
  have hw0_eval : eval env.toEnvironment (winSlice input_var_inp 0) = pedersenWindowBits input_inp 0 := by
    rw [eval_winSlice, h_input.1]
  have hw0_bool : ∀ r (_ : r < 4), IsBool (eval env.toEnvironment (winSlice input_var_inp 0))[r] := by
    rw [hw0_eval]; exact pedersenWindowBits_isBool input_inp hbool 0
  obtain ⟨hw0_out, _⟩ := hw0_c ⟨hw0_bool, (input_baseX, input_baseY), hP, hord16, he2m'⟩
    (input_baseX, input_baseY) hP hord16 he2m'
  have hS1 : pedersenSegmentScalar input_inp 1 = window4Scalar (pedersenWindowBits input_inp 0) := by
    simp [pedersenSegmentScalar]
  rw [hw0_eval, ← hS1] at hw0_out
  have hx := congrArg Prod.fst hw0_out; dsimp only at hx
  have hy := congrArg Prod.snd hw0_out; dsimp only at hy
  exact ⟨⟨hPx, hPy⟩,
    ⟨hw0_bool, (input_baseX, input_baseY), hP, hord16, he2m'⟩,
    by rw [hx, hy]; exact ⟨hSv, hSu⟩⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) (Inputs 1) fieldPair where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c 1
  Spec := Spec c 1
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [Edwards2Montgomery.circuit, Window4.circuit, Montgomery2Edwards.circuit]

end OneWin

namespace MultiWin

def main (c : CompleteCurveParams (F p)) (k : ℕ) (input : Var (Inputs (k + 2)) (F p)) :
    Circuit (F p) (Var fieldPair (F p)) := do
  let e2m ← Edwards2Montgomery.circuit (input.baseX, input.baseY)
  let w0 ← Window4.circuit c ⟨winSlice input.inp 0, e2m.1, e2m.2⟩
  let final ← StepLoop.circuit c k ⟨input.inp, ⟨w0.outX, w0.outY, w0.out8X, w0.out8Y⟩⟩
  Montgomery2Edwards.circuit (final.accX, final.accY)

instance elaborated (c : CompleteCurveParams (F p)) (k : ℕ) :
    ElaboratedCircuit (F p) (Inputs (k + 2)) fieldPair (main c k) := by
  elaborate_circuit_with {
    localLength _ := 30 + (k + 1) * 37
    output _ i₀ := (var { index := i₀ + (28 + (k + 1) * 37) },
      var { index := i₀ + (28 + (k + 1) * 37) + 1 })
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Soundness (F p) (main c k) (Assumptions c (k + 2)) (Spec c (k + 2)) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, Window4.circuit, Window4.Assumptions, Window4.Spec,
    StepLoop.circuit, StepLoop.Assumptions, StepLoop.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec]
  obtain ⟨hbool, hP, hord⟩ := h_assumptions
  obtain ⟨he2m_c, hw0_c, hloop_c, hm2e_c⟩ := h_holds
  obtain ⟨⟨hPx, hPy⟩, hord16, hSv, hSu, hm2e_id⟩ := seg_ends_math c hP (by omega) hord input_inp hbool
  have he2m' := he2m_c ⟨hPx, hPy⟩
  have hw0_eval : eval env (winSlice input_var_inp 0) = pedersenWindowBits input_inp 0 := by
    rw [eval_winSlice, h_input.1]
  have hw0_bool : ∀ r (_ : r < 4), IsBool (eval env (winSlice input_var_inp 0))[r] := by
    rw [hw0_eval]; exact pedersenWindowBits_isBool input_inp hbool 0
  obtain ⟨hw0_out, hw0_8⟩ := hw0_c ⟨hw0_bool, (input_baseX, input_baseY), hP, hord16, he2m'⟩
    (input_baseX, input_baseY) hP hord16 he2m'
  have hS1 : pedersenSegmentScalar input_inp 1 = window4Scalar (pedersenWindowBits input_inp 0) := by
    simp [pedersenSegmentScalar]
  rw [hw0_eval, ← hS1] at hw0_out
  obtain ⟨hfinal, _⟩ := hloop_c ⟨hbool, (input_baseX, input_baseY), hP, hord, hw0_out, hw0_8⟩
    (input_baseX, input_baseY) hP hord hw0_out hw0_8
  have hfx := congrArg Prod.fst hfinal; dsimp only at hfx
  have hfy := congrArg Prod.snd hfinal; dsimp only at hfy
  have hm2e' := hm2e_c (by rw [hfx, hfy]; exact ⟨hSv, hSu⟩)
  rw [hfx, hfy, Prod.mk.eta] at hm2e'
  have hidx1 : i₀ + (28 + (k + 1) * 37) = i₀ + 2 + 26 + (k + 1) * 37 := by omega
  rw [hidx1]
  exact hm2e'.trans hm2e_id

theorem completeness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Completeness (F p) (main c k) (Assumptions c (k + 2)) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, Window4.circuit, Window4.Assumptions, Window4.Spec,
    StepLoop.circuit, StepLoop.Assumptions, StepLoop.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec]
  obtain ⟨hbool, hP, hord⟩ := h_assumptions
  obtain ⟨he2m_c, hw0_c, hloop_c, _⟩ := h_env
  obtain ⟨⟨hPx, hPy⟩, hord16, hSv, hSu, _⟩ := seg_ends_math c hP (by omega) hord input_inp hbool
  have he2m' := he2m_c ⟨hPx, hPy⟩
  have hw0_eval : eval env.toEnvironment (winSlice input_var_inp 0) =
      pedersenWindowBits input_inp 0 := by
    rw [eval_winSlice, h_input.1]
  have hw0_bool : ∀ r (_ : r < 4), IsBool (eval env.toEnvironment (winSlice input_var_inp 0))[r] := by
    rw [hw0_eval]; exact pedersenWindowBits_isBool input_inp hbool 0
  obtain ⟨hw0_out, hw0_8⟩ := hw0_c ⟨hw0_bool, (input_baseX, input_baseY), hP, hord16, he2m'⟩
    (input_baseX, input_baseY) hP hord16 he2m'
  have hS1 : pedersenSegmentScalar input_inp 1 = window4Scalar (pedersenWindowBits input_inp 0) := by
    simp [pedersenSegmentScalar]
  rw [hw0_eval, ← hS1] at hw0_out
  obtain ⟨hfinal, _⟩ := hloop_c ⟨hbool, (input_baseX, input_baseY), hP, hord, hw0_out, hw0_8⟩
    (input_baseX, input_baseY) hP hord hw0_out hw0_8
  have hfx := congrArg Prod.fst hfinal; dsimp only at hfx
  have hfy := congrArg Prod.snd hfinal; dsimp only at hfy
  exact ⟨⟨hPx, hPy⟩,
    ⟨hw0_bool, (input_baseX, input_baseY), hP, hord16, he2m'⟩,
    ⟨hbool, (input_baseX, input_baseY), hP, hord, hw0_out, hw0_8⟩,
    by rw [hfx, hfy]; exact ⟨hSv, hSu⟩⟩

def circuit (c : CompleteCurveParams (F p)) (k : ℕ) :
    FormalCircuit (F p) (Inputs (k + 2)) fieldPair where
  main := main c k
  elaborated := elaborated c k
  Assumptions := Assumptions c (k + 2)
  Spec := Spec c (k + 2)
  soundness := soundness c k
  completeness := completeness c k
  computableWitnesses := by
    have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    computable_witnesses [Edwards2Montgomery.circuit, Window4.circuit, StepLoop.circuit,
      Montgomery2Edwards.circuit, Nat.add_zero, Nat.mul_succ, Nat.succ_eq_add_one,
      add_one_mul, hmul]

end MultiWin

def circuitRaw (c : CompleteCurveParams (F p)) (nWindows : ℕ) (hnw : 1 ≤ nWindows) :
    { fc : FormalCircuit (F p) (Inputs nWindows) fieldPair //
      fc.Assumptions = Assumptions c nWindows ∧
      fc.Spec = Spec c nWindows ∧
      fc.channelsWithRequirements = [] ∧
      (∀ inp, fc.elaborated.localLength inp = segLocalLength nWindows) ∧
      (∀ inp i₀, fc.elaborated.output inp i₀ =
        (var { index := i₀ + segOutBase nWindows },
         var { index := i₀ + segOutBase nWindows + 1 })) } :=
  match nWindows, hnw with
  | 1, _ =>
    ⟨OneWin.circuit c, rfl, rfl, rfl,
      fun _ => rfl,
      fun _ _ => rfl⟩
  | k + 2, _ =>
    ⟨MultiWin.circuit c k, rfl, rfl, rfl,
      fun _ => rfl,
      fun _ _ => rfl⟩

/-- Pedersen `Segment(nWindows)` circuit for any `nWindows ≥ 1`. -/
def circuit (c : CompleteCurveParams (F p)) (nWindows : ℕ) (hnw : 1 ≤ nWindows) :
    FormalCircuit (F p) (Inputs nWindows) fieldPair :=
  let b := circuitRaw c nWindows hnw
  let elab' : ElaboratedCircuit (F p) (Inputs nWindows) fieldPair b.1.main :=
    b.1.elaborated.withData {
      localLength := fun _ => segLocalLength nWindows
      output := fun _ i₀ =>
        (var { index := i₀ + segOutBase nWindows },
         var { index := i₀ + segOutBase nWindows + 1 })
    } ⟨b.2.2.2.2.1, b.2.2.2.2.2, List.Subset.refl _⟩
  { b.1 with
    elaborated := elab'
    Assumptions := Assumptions c nWindows
    Spec := Spec c nWindows
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have h := b.1.requirementsChannelsLawful inp ofs
      rw [b.2.2.2.1] at h
      exact h
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : b.1.Assumptions inp := by rw [b.2.1]; exact ha
      have hs := b.1.soundness ofs env iv inp hin ha' hc
      rw [b.2.2.1] at hs
      have hout_eq : elab'.output iv ofs = b.1.elaborated.output iv ofs := by
        rw [← elab'.output_eq, b.1.elaborated.output_eq]
      rw [hout_eq]
      exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : b.1.Assumptions inp := by rw [b.2.1]; exact ha
      exact b.1.completeness ofs env iv henv inp hin ha' }

end PedersenSegment

/-! ## Pedersen (`pedersen.circom`) -/

namespace Pedersen

/-- Slice `len` bits starting at `start` from an `n`-bit expression vector, zero-padding past `n`. -/
def sliceBits (n start len : ℕ) (e : Vector (Expression (F p)) n) :
    Vector (Expression (F p)) len :=
  Vector.ofFn fun (j : Fin len) =>
    if h : start + j.val < n then e[start + j.val]'h else 0

@[local computable_witnesses_law]
private lemma eval_sliceBits (n start len : ℕ) (e : Vector (Expression (F p)) n)
    (env : Environment (F p)) :
    eval env (sliceBits n start len e) = pedersenSliceBitsVal n start len (eval env e) := by
  apply Vector.ext
  intro j hj
  simp only [sliceBits, pedersenSliceBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · simp [Expression.eval]

private lemma sliceBitsVal_isBool (n start len : ℕ) (e : Vector (F p) n)
    (he : ∀ i (_ : i < n), IsBool e[i]) :
    ∀ j (_ : j < len), IsBool (pedersenSliceBitsVal n start len e)[j] := by
  intro j hj
  simp only [pedersenSliceBitsVal, Vector.getElem_ofFn]
  split_ifs with h
  · exact he (start + j) h
  · exact Or.inl rfl

/-- Validity precondition on the Pedersen base points: each base point `bases[i]` lies on `c`
and has order exceeding `32 ^ (pedersenSegWindows n i)` (at most `32^50 = 2^250`). -/
def ValidBases (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) : Prop :=
  ∀ i (hi : i < pedersenNSegments n),
    c.onCurve bases[i] ∧ c.HasOrderGt bases[i] (32 ^ pedersenSegWindows n i)

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (e : Vector (F p) n) : Prop :=
  (∀ i (_ : i < n), IsBool e[i]) ∧ ValidBases c n bases

def Spec (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (e : Vector (F p) n)
    (output : F p × F p) : Prop :=
  output = pedersenHash c.toCurveParams bases e

/-- Partial Pedersen sum over the first `m` segments (`m ≤ pedersenNSegments n`). -/
def partialPedersen (c : CurveParams (F p)) {n : ℕ}
    (bases : Vector (F p × F p) (pedersenNSegments n)) (e : Vector (F p) n) : ℕ → F p × F p
  | 0 => edId
  | m + 1 =>
    if hm : m < pedersenNSegments n then
      let nw := pedersenSegWindows n m
      let slice := pedersenSliceBitsVal n (200 * m) (4 * nw) e
      c.edAdd (partialPedersen c bases e m)
        (c.edZSMul (bases[m]'hm) (pedersenSegmentScalar slice nw))
    else partialPedersen c bases e m

private lemma partialPedersen_eq_foldl (c : CurveParams (F p)) {n : ℕ}
    (bases : Vector (F p × F p) (pedersenNSegments n)) (e : Vector (F p) n)
    (m : ℕ) (hm : m ≤ pedersenNSegments n) :
    partialPedersen c bases e m =
      Fin.foldl m (fun acc (i : Fin m) =>
        let nw := pedersenSegWindows n i.val
        let slice := pedersenSliceBitsVal n (200 * i.val) (4 * nw) e
        c.edAdd acc (c.edZSMul (bases[i.val]'(by omega)) (pedersenSegmentScalar slice nw))) edId := by
  induction m with
  | zero => simp [partialPedersen]
  | succ m ih =>
    have hlt : m < pedersenNSegments n := by omega
    rw [Fin.foldl_succ_last, partialPedersen]
    simp only [hlt, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]

private lemma partialPedersen_full (c : CurveParams (F p)) {n : ℕ}
    (bases : Vector (F p × F p) (pedersenNSegments n)) (e : Vector (F p) n) :
    partialPedersen c bases e (pedersenNSegments n) = pedersenHash c bases e :=
  partialPedersen_eq_foldl c bases e (pedersenNSegments n) (le_refl _)

private lemma partialPedersen_onCurve (c : CompleteCurveParams (F p)) {n : ℕ}
    {bases : Vector (F p × F p) (pedersenNSegments n)} (hb : ValidBases c n bases)
    (e : Vector (F p) n) (m : ℕ) :
    c.onCurve (partialPedersen c.toCurveParams bases e m) := by
  induction m with
  | zero => exact c.edId_onCurve
  | succ m ih =>
    rw [partialPedersen]
    split_ifs with hm
    · exact c.edAdd_onCurve ih (c.edZSMul_onCurve (hb m hm).1 _)
    · exact ih

private lemma segWindows_lt_last (n i : ℕ) (hi : i + 1 < pedersenNSegments n) :
    pedersenSegWindows n i = 50 := by
  unfold pedersenSegWindows
  have hne : i ≠ pedersenNSegments n - 1 := by omega
  simp [hne]

lemma lastWindows_pos (n : ℕ) : 1 ≤ pedersenLastWindows n := by
  unfold pedersenLastWindows; dsimp only; omega

private lemma segLocalLength_50 : PedersenSegment.segLocalLength 50 = 1843 := by decide

private lemma segOutBase_50 : PedersenSegment.segOutBase 50 = 1841 := by decide

private lemma pedersenSegmentScalar_slice_eq {n start len1 len2 m : ℕ} (e : Vector (F p) n)
    (h : len1 = len2) :
    pedersenSegmentScalar (pedersenSliceBitsVal n start len1 e) m =
      pedersenSegmentScalar (pedersenSliceBitsVal n start len2 e) m := by
  subst h; rfl

/- Full-segment accumulation step: evaluates a 50-window segment on slice `200 * idx`
and adds its Edwards output to the running accumulator. -/
namespace FullSegStep

structure Inputs (n : ℕ) (F : Type) where
  e : Vector F n
  accX : F
  accY : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (n idx : ℕ) (base : F p × F p)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let seg ← PedersenSegment.circuit c 50 (by decide)
    ⟨sliceBits n (200 * idx) 200 input.e,
      Expression.const base.1, Expression.const base.2⟩
  BabyAdd.circuitComplete c ⟨input.accX, input.accY, seg.1, seg.2⟩

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ) (base : F p × F p)
    (input : Inputs n (F p)) : Prop :=
  (∀ i (_ : i < n), IsBool input.e[i]) ∧
  c.onCurve (input.accX, input.accY) ∧
  c.onCurve base ∧ c.HasOrderGt base (32 ^ 50)

def Spec (c : CompleteCurveParams (F p)) (n idx : ℕ) (base : F p × F p)
    (input : Inputs n (F p)) (output : F p × F p) : Prop :=
  output = c.edAdd (input.accX, input.accY)
    (c.edZSMul base (pedersenSegmentScalar (pedersenSliceBitsVal n (200 * idx) 200 input.e) 50))

instance elaborated (c : CompleteCurveParams (F p)) (n idx : ℕ) (base : F p × F p) :
    ElaboratedCircuit (F p) (Inputs n) fieldPair (main c n idx base) := by
  elaborate_circuit_with {
    localLength _ := 1849
    output _ i₀ := (var { index := i₀ + 1847 }, var { index := i₀ + 1848 })
  } using by
    simp +arith only [circuit_norm, PedersenSegment.segLocalLength, PedersenSegment.segOutBase]

theorem soundness (c : CompleteCurveParams (F p)) (n idx : ℕ) (base : F p × F p) :
    Soundness (F p) (main c n idx base) (Assumptions c n base) (Spec c n idx base) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec,
    BabyAdd.circuitComplete, BabyAdd.Spec]
  obtain ⟨hbool, hacc, hbase, hord⟩ := h_assumptions
  obtain ⟨hseg, hadd⟩ := h_holds
  have hs_eval : eval env (sliceBits n (200 * idx) 200 input_var_e) =
      pedersenSliceBitsVal n (200 * idx) 200 input_e := by
    rw [eval_sliceBits, h_input.1]
  have hs_bool : ∀ j (_ : j < 200),
      IsBool (eval env (sliceBits n (200 * idx) 200 input_var_e))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) hs_eval]
    exact sliceBitsVal_isBool n (200 * idx) 200 input_e hbool j hj
  have hseg' := hseg ⟨hs_bool, hbase, hord⟩
  rw [hs_eval] at hseg'
  have hadd' := (hadd ⟨hacc, by rw [hseg']; exact c.edZSMul_onCurve hbase _⟩).1
  rw [hseg'] at hadd'
  have h1847 : i₀ + 1847 = i₀ + PedersenSegment.segLocalLength 50 + 1 + 1 + 1 + 1 := by
    unfold PedersenSegment.segLocalLength; omega
  have h1848 : i₀ + 1848 = i₀ + PedersenSegment.segLocalLength 50 + 5 := by
    unfold PedersenSegment.segLocalLength; omega
  rw [h1847, h1848]
  exact hadd'

theorem completeness (c : CompleteCurveParams (F p)) (n idx : ℕ) (base : F p × F p) :
    Completeness (F p) (main c n idx base) (Assumptions c n base) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec,
    BabyAdd.circuitComplete, BabyAdd.Spec]
  obtain ⟨hbool, hacc, hbase, hord⟩ := h_assumptions
  obtain ⟨hseg, _⟩ := h_env
  have hs_eval : eval env.toEnvironment (sliceBits n (200 * idx) 200 input_var_e) =
      pedersenSliceBitsVal n (200 * idx) 200 input_e := by
    rw [eval_sliceBits, h_input.1]
  have hs_bool : ∀ j (_ : j < 200),
      IsBool (eval env.toEnvironment (sliceBits n (200 * idx) 200 input_var_e))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) hs_eval]
    exact sliceBitsVal_isBool n (200 * idx) 200 input_e hbool j hj
  have hseg' := hseg ⟨hs_bool, hbase, hord⟩
  exact ⟨⟨hs_bool, hbase, hord⟩,
    ⟨hacc, by rw [hseg']; exact c.edZSMul_onCurve hbase _⟩⟩

def circuit (c : CompleteCurveParams (F p)) (n idx : ℕ) (base : F p × F p) :
    FormalCircuit (F p) (Inputs n) fieldPair where
  main := main c n idx base
  elaborated := elaborated c n idx base
  Assumptions := Assumptions c n base
  Spec := Spec c n idx base
  soundness := soundness c n idx base
  completeness := completeness c n idx base
  computableWitnesses := by
    computable_witnesses [PedersenSegment.circuit, BabyAdd.circuitComplete,
      segLocalLength_50, segOutBase_50]

end FullSegStep

/- `Circuit.foldlRange (m + 1)` loop over full segments `1 .. m + 1`. -/
namespace FullSegLoop

structure Inputs (n : ℕ) (F : Type) where
  e : Vector F n
  accX : F
  accY : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  Circuit.foldlRange (m + 1) (input.accX, input.accY)
    (fun acc j => FullSegStep.circuit c n (j.val + 1) (bases[j.val + 1]'(by omega))
      ⟨input.e, acc.1, acc.2⟩)
    (by intro pair ofs; simp only [circuit_norm, FullSegStep.circuit])
    ⟨1849, by intro pair ofs; simp only [circuit_norm, FullSegStep.circuit]⟩

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (input : Inputs n (F p)) : Prop :=
  (∀ i (_ : i < n), IsBool input.e[i]) ∧
  ValidBases c n bases ∧
  (input.accX, input.accY) = partialPedersen c.toCurveParams bases input.e 1

def Spec (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n))
    (input : Inputs n (F p)) (output : F p × F p) : Prop :=
  output = partialPedersen c.toCurveParams bases input.e (m + 2)

instance elaborated (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    ElaboratedCircuit (F p) (Inputs n) fieldPair (main c n m bases hm) := by
  elaborate_circuit_with {
    localLength _ := (m + 1) * 1849
    output _ i₀ := (var { index := i₀ + m * 1849 + 1847 }, var { index := i₀ + m * 1849 + 1848 })
  } using by
    simp only [circuit_norm, Nat.add_sub_cancel]

theorem soundness (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    Soundness (F p) (main c n m bases hm) (Assumptions c n bases) (Spec c n m bases) := by
  circuit_proof_start [FullSegStep.circuit, FullSegStep.Assumptions, FullSegStep.Spec]
  obtain ⟨hbool, hbases, hinit⟩ := h_assumptions
  obtain ⟨hstep0, hstepSucc⟩ := h_holds
  simp only [Nat.zero_mod] at hstep0
  let accAt (t : ℕ) : F p × F p :=
    match t with
    | 0 => (input_accX, input_accY)
    | t' + 1 => (env.get (i₀ + t' * 1849 + 1847), env.get (i₀ + t' * 1849 + 1848))
  have hinv : ∀ t (_ : t ≤ m + 1),
      accAt t = partialPedersen c.toCurveParams bases input_e (t + 1) := by
    intro t ht
    induction t with
    | zero => exact hinit
    | succ t ih =>
      have hprev := ih (by omega)
      have hprev_c : c.onCurve (accAt t) := by
        rw [hprev]; exact partialPedersen_onCurve c hbases input_e (t + 1)
      have hlt_seg : t + 1 < pedersenNSegments n := by omega
      have hnw_t : pedersenSegWindows n (t + 1) = 50 := segWindows_lt_last n (t + 1) (by omega)
      obtain ⟨hbt, hot⟩ := hbases (t + 1) hlt_seg
      rw [hnw_t] at hot
      cases t with
      | zero =>
        simp only [accAt] at hprev hprev_c ⊢
        have hs := hstep0 ⟨hbool, hprev_c, hbt, hot⟩
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [hs, hprev]
        conv_rhs => rw [partialPedersen]
        simp only [hlt_seg, ↓reduceDIte, hnw_t]
        rw [pedersenSegmentScalar_slice_eq input_e (show 200 = 4 * pedersenSegWindows n (0 + 1) by rw [hnw_t])]
      | succ t' =>
        simp only [accAt] at hprev hprev_c ⊢
        have hs := hstepSucc t' (by omega) ⟨hbool, hprev_c, hbt, hot⟩
        rw [hs, hprev]
        conv_rhs => rw [partialPedersen]
        simp only [hlt_seg, ↓reduceDIte, hnw_t]
        rw [pedersenSegmentScalar_slice_eq input_e (show 200 = 4 * pedersenSegWindows n (t' + 1 + 1) by rw [hnw_t])]
  exact hinv (m + 1) (le_refl _)

theorem completeness (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    Completeness (F p) (main c n m bases hm) (Assumptions c n bases) := by
  circuit_proof_start [FullSegStep.circuit, FullSegStep.Assumptions, FullSegStep.Spec]
  obtain ⟨hbool, hbases, hinit⟩ := h_assumptions
  obtain ⟨hstep0, hstepSucc⟩ := h_env
  simp only [Nat.zero_mod] at hstep0 ⊢
  let accAt (t : ℕ) : F p × F p :=
    match t with
    | 0 => (input_accX, input_accY)
    | t' + 1 => (env.get (i₀ + t' * 1849 + 1847), env.get (i₀ + t' * 1849 + 1848))
  have hinv : ∀ t (_ : t ≤ m + 1),
      accAt t = partialPedersen c.toCurveParams bases input_e (t + 1) := by
    intro t ht
    induction t with
    | zero => exact hinit
    | succ t ih =>
      have hprev := ih (by omega)
      have hprev_c : c.onCurve (accAt t) := by
        rw [hprev]; exact partialPedersen_onCurve c hbases input_e (t + 1)
      have hlt_seg : t + 1 < pedersenNSegments n := by omega
      have hnw_t : pedersenSegWindows n (t + 1) = 50 := segWindows_lt_last n (t + 1) (by omega)
      obtain ⟨hbt, hot⟩ := hbases (t + 1) hlt_seg
      rw [hnw_t] at hot
      cases t with
      | zero =>
        simp only [accAt] at hprev hprev_c ⊢
        have hs := hstep0 ⟨hbool, hprev_c, hbt, hot⟩
        simp only [Nat.zero_mul, Nat.add_zero]
        rw [hs, hprev]
        conv_rhs => rw [partialPedersen]
        simp only [hlt_seg, ↓reduceDIte, hnw_t]
        rw [pedersenSegmentScalar_slice_eq input_e (show 200 = 4 * pedersenSegWindows n (0 + 1) by rw [hnw_t])]
      | succ t' =>
        simp only [accAt] at hprev hprev_c ⊢
        have hs := hstepSucc t' (by omega) ⟨hbool, hprev_c, hbt, hot⟩
        rw [hs, hprev]
        conv_rhs => rw [partialPedersen]
        simp only [hlt_seg, ↓reduceDIte, hnw_t]
        rw [pedersenSegmentScalar_slice_eq input_e (show 200 = 4 * pedersenSegWindows n (t' + 1 + 1) by rw [hnw_t])]
  have hnw1 : pedersenSegWindows n 1 = 50 := segWindows_lt_last n 1 (by omega)
  obtain ⟨hb1, ho1⟩ := hbases 1 (by omega); rw [hnw1] at ho1
  refine ⟨⟨hbool, by rw [hinit]; exact partialPedersen_onCurve c hbases input_e 1, hb1, ho1⟩,
    fun t ht => ?_⟩
  have hprev := hinv (t + 1) (by omega)
  simp only [accAt] at hprev
  have hnw_t : pedersenSegWindows n (t + 2) = 50 := segWindows_lt_last n (t + 2) (by omega)
  obtain ⟨hbt, hot⟩ := hbases (t + 2) (by omega); rw [hnw_t] at hot
  exact ⟨hbool, by rw [hprev]; exact partialPedersen_onCurve c hbases input_e (t + 2), hbt, hot⟩

def circuit (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    FormalCircuit (F p) (Inputs n) fieldPair where
  main := main c n m bases hm
  elaborated := elaborated c n m bases hm
  Assumptions := Assumptions c n bases
  Spec := Spec c n m bases
  soundness := soundness c n m bases hm
  completeness := completeness c n m bases hm
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 1849 (Nat.succ_pos m)
    computable_witnesses [FullSegStep.circuit, add_one_mul, Nat.sub_one_mul]

end FullSegLoop

def totalOutBase (n : ℕ) : ℕ :=
  if pedersenNSegments n ≤ 1 then
    PedersenSegment.segOutBase (pedersenLastWindows n)
  else
    1843 + (pedersenNSegments n - 2) * 1849 +
      PedersenSegment.segLocalLength (pedersenLastWindows n) + 4

def totalLen (n : ℕ) : ℕ := totalOutBase n + 2

namespace OneSeg

def main (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n))
    (e : Var (fields n) (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  PedersenSegment.circuit c (pedersenLastWindows n) (lastWindows_pos n)
    ⟨sliceBits n 0 (4 * pedersenLastWindows n) e,
      Expression.const (bases[0]'(by unfold pedersenNSegments; omega)).1,
      Expression.const (bases[0]'(by unfold pedersenNSegments; omega)).2⟩

instance elaborated (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) :
    ElaboratedCircuit (F p) (fields n) fieldPair (main c n bases) := by
  elaborate_circuit_with {
    localLength _ := PedersenSegment.segLocalLength (pedersenLastWindows n)
    output _ i₀ :=
      (var { index := i₀ + PedersenSegment.segOutBase (pedersenLastWindows n) },
       var { index := i₀ + PedersenSegment.segOutBase (pedersenLastWindows n) + 1 })
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h1 : pedersenNSegments n = 1) :
    Soundness (F p) (main c n bases) (Assumptions c n bases) (Spec c n bases) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec]
  obtain ⟨hbool, hbases⟩ := h_assumptions
  have hs_eval : eval env (sliceBits n 0 (4 * pedersenLastWindows n) input_var) =
      pedersenSliceBitsVal n 0 (4 * pedersenLastWindows n) input := by
    rw [eval_sliceBits, h_input]
  have hs_bool : ∀ j (_ : j < 4 * pedersenLastWindows n),
      IsBool (eval env (sliceBits n 0 (4 * pedersenLastWindows n) input_var))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) hs_eval]
    exact sliceBitsVal_isBool n 0 (4 * pedersenLastWindows n) input hbool j hj
  have hnw0 : pedersenSegWindows n 0 = pedersenLastWindows n := by
    unfold pedersenSegWindows; rw [h1]; simp
  obtain ⟨hb0, ho0⟩ := hbases 0 (by omega)
  rw [hnw0] at ho0
  have hseg := h_holds ⟨hs_bool, hb0, ho0⟩
  rw [hs_eval] at hseg
  rw [hseg, ← partialPedersen_full]
  have hpp : partialPedersen c.toCurveParams bases input (pedersenNSegments n) =
      c.edZSMul (bases[0]'(by omega))
        (pedersenSegmentScalar (pedersenSliceBitsVal n 0 (4 * pedersenLastWindows n) input)
          (pedersenLastWindows n)) := by
    rw [congrArg (partialPedersen c.toCurveParams bases input) h1, partialPedersen]
    simp only [h1, Nat.zero_lt_one, ↓reduceDIte, mul_zero, hnw0, partialPedersen, c.edAdd_id_left]
    rw [pedersenSegmentScalar_slice_eq input (by rw [hnw0])]
  exact hpp.symm

theorem completeness (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h1 : pedersenNSegments n = 1) :
    Completeness (F p) (main c n bases) (Assumptions c n bases) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec]
  obtain ⟨hbool, hbases⟩ := h_assumptions
  have hs_eval : eval env.toEnvironment (sliceBits n 0 (4 * pedersenLastWindows n) input_var) =
      pedersenSliceBitsVal n 0 (4 * pedersenLastWindows n) input := by
    rw [eval_sliceBits, h_input]
  have hs_bool : ∀ j (_ : j < 4 * pedersenLastWindows n),
      IsBool (eval env.toEnvironment (sliceBits n 0 (4 * pedersenLastWindows n) input_var))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) hs_eval]
    exact sliceBitsVal_isBool n 0 (4 * pedersenLastWindows n) input hbool j hj
  have hnw0 : pedersenSegWindows n 0 = pedersenLastWindows n := by
    unfold pedersenSegWindows; rw [h1]; simp
  obtain ⟨hb0, ho0⟩ := hbases 0 (by omega)
  rw [hnw0] at ho0
  exact ⟨hs_bool, hb0, ho0⟩

def circuit (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h1 : pedersenNSegments n = 1) :
    FormalCircuit (F p) (fields n) fieldPair where
  main := main c n bases
  elaborated := elaborated c n bases
  Assumptions := Assumptions c n bases
  Spec := Spec c n bases
  soundness := soundness c n bases h1
  completeness := completeness c n bases h1
  computableWitnesses := by
    have hlt : PedersenSegment.segOutBase (pedersenLastWindows n) + 1 <
        PedersenSegment.segLocalLength (pedersenLastWindows n) := by
      unfold PedersenSegment.segOutBase PedersenSegment.segLocalLength; omega
    computable_witnesses [PedersenSegment.circuit]

end OneSeg

namespace TwoSeg

def main (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h2 : pedersenNSegments n = 2)
    (e : Var (fields n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let seg0 ← PedersenSegment.circuit c 50 (by decide)
    ⟨sliceBits n 0 200 e,
      Expression.const (bases[0]'(by omega)).1,
      Expression.const (bases[0]'(by omega)).2⟩
  let seg1 ← PedersenSegment.circuit c (pedersenLastWindows n) (lastWindows_pos n)
    ⟨sliceBits n 200 (4 * pedersenLastWindows n) e,
      Expression.const (bases[1]'(by omega)).1,
      Expression.const (bases[1]'(by omega)).2⟩
  BabyAdd.circuitComplete c ⟨seg0.1, seg0.2, seg1.1, seg1.2⟩

instance elaborated (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h2 : pedersenNSegments n = 2) :
    ElaboratedCircuit (F p) (fields n) fieldPair (main c n bases h2) := by
  elaborate_circuit_with {
    localLength _ := 1843 + PedersenSegment.segLocalLength (pedersenLastWindows n) + 6
    output _ i₀ :=
      (var { index := i₀ + (1843 + PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) },
       var { index := i₀ + (1843 + PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) + 1 })
  } using by
    simp +arith only [circuit_norm, PedersenSegment.segLocalLength, PedersenSegment.segOutBase]

theorem soundness (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h2 : pedersenNSegments n = 2) :
    Soundness (F p) (main c n bases h2) (Assumptions c n bases) (Spec c n bases) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec,
    BabyAdd.circuitComplete, BabyAdd.Spec]
  obtain ⟨hbool, hbases⟩ := h_assumptions
  obtain ⟨hseg0, hseg1, hadd⟩ := h_holds
  have hs0_eval : eval env (sliceBits n 0 200 input_var) =
      pedersenSliceBitsVal n 0 200 input := by
    rw [eval_sliceBits, h_input]
  have hs1_eval : eval env (sliceBits n 200 (4 * pedersenLastWindows n) input_var) =
      pedersenSliceBitsVal n 200 (4 * pedersenLastWindows n) input := by
    rw [eval_sliceBits, h_input]
  have hs0_bool : ∀ j (_ : j < 200),
      IsBool (eval env (sliceBits n 0 200 input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hs0_eval]
    exact sliceBitsVal_isBool n 0 200 input hbool j hj
  have hs1_bool : ∀ j (_ : j < 4 * pedersenLastWindows n),
      IsBool (eval env (sliceBits n 200 (4 * pedersenLastWindows n) input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hs1_eval]
    exact sliceBitsVal_isBool n 200 (4 * pedersenLastWindows n) input hbool j hj
  have hnw0 : pedersenSegWindows n 0 = 50 := segWindows_lt_last n 0 (by omega)
  have hnw1 : pedersenSegWindows n 1 = pedersenLastWindows n := by
    unfold pedersenSegWindows; rw [h2]; simp
  obtain ⟨hb0, ho0⟩ := hbases 0 (by omega); rw [hnw0] at ho0
  obtain ⟨hb1, ho1⟩ := hbases 1 (by omega); rw [hnw1] at ho1
  have h0 := hseg0 ⟨hs0_bool, hb0, ho0⟩; rw [hs0_eval] at h0
  have h1 := hseg1 ⟨hs1_bool, hb1, ho1⟩; rw [hs1_eval] at h1
  have ha := (hadd ⟨by rw [h0]; exact c.edZSMul_onCurve hb0 _,
    by rw [h1]; exact c.edZSMul_onCurve hb1 _⟩).1
  rw [h0, h1] at ha
  have hidx1 : i₀ + (1843 + PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) =
      i₀ + PedersenSegment.segLocalLength 50 +
        PedersenSegment.segLocalLength (pedersenLastWindows n) + 1 + 1 + 1 + 1 := by
    rw [segLocalLength_50]; omega
  have hidx2 : i₀ + (1843 + PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) + 1 =
      i₀ + PedersenSegment.segLocalLength 50 +
        PedersenSegment.segLocalLength (pedersenLastWindows n) + 5 := by
    rw [segLocalLength_50]; omega
  rw [hidx2, hidx1, ha, ← partialPedersen_full]
  have hpp : partialPedersen c.toCurveParams bases input (pedersenNSegments n) =
      c.edAdd
        (c.edZSMul (bases[0]'(by omega)) (pedersenSegmentScalar (pedersenSliceBitsVal n 0 200 input) 50))
        (c.edZSMul (bases[1]'(by omega))
          (pedersenSegmentScalar (pedersenSliceBitsVal n 200 (4 * pedersenLastWindows n) input)
            (pedersenLastWindows n))) := by
    rw [congrArg (partialPedersen c.toCurveParams bases input) h2, partialPedersen,
      partialPedersen, partialPedersen]
    simp only [h2, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceDIte, mul_zero, mul_one,
      hnw0, hnw1, c.edAdd_id_left]
    rw [pedersenSegmentScalar_slice_eq input (show 4 * pedersenSegWindows n 0 = 200 by rw [hnw0]),
      pedersenSegmentScalar_slice_eq input (show 4 * pedersenSegWindows n 1 = 4 * pedersenLastWindows n by rw [hnw1])]
  exact hpp.symm

theorem completeness (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h2 : pedersenNSegments n = 2) :
    Completeness (F p) (main c n bases h2) (Assumptions c n bases) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec,
    BabyAdd.circuitComplete, BabyAdd.Spec]
  obtain ⟨hbool, hbases⟩ := h_assumptions
  obtain ⟨hseg0, hseg1, _⟩ := h_env
  have hs0_eval : eval env.toEnvironment (sliceBits n 0 200 input_var) =
      pedersenSliceBitsVal n 0 200 input := by
    rw [eval_sliceBits, h_input]
  have hs1_eval : eval env.toEnvironment (sliceBits n 200 (4 * pedersenLastWindows n) input_var) =
      pedersenSliceBitsVal n 200 (4 * pedersenLastWindows n) input := by
    rw [eval_sliceBits, h_input]
  have hs0_bool : ∀ j (_ : j < 200),
      IsBool (eval env.toEnvironment (sliceBits n 0 200 input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hs0_eval]
    exact sliceBitsVal_isBool n 0 200 input hbool j hj
  have hs1_bool : ∀ j (_ : j < 4 * pedersenLastWindows n),
      IsBool (eval env.toEnvironment (sliceBits n 200 (4 * pedersenLastWindows n) input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hs1_eval]
    exact sliceBitsVal_isBool n 200 (4 * pedersenLastWindows n) input hbool j hj
  have hnw0 : pedersenSegWindows n 0 = 50 := segWindows_lt_last n 0 (by omega)
  have hnw1 : pedersenSegWindows n 1 = pedersenLastWindows n := by
    unfold pedersenSegWindows; rw [h2]; simp
  obtain ⟨hb0, ho0⟩ := hbases 0 (by omega); rw [hnw0] at ho0
  obtain ⟨hb1, ho1⟩ := hbases 1 (by omega); rw [hnw1] at ho1
  have h0 := hseg0 ⟨hs0_bool, hb0, ho0⟩
  have h1 := hseg1 ⟨hs1_bool, hb1, ho1⟩
  exact ⟨⟨hs0_bool, hb0, ho0⟩,
    ⟨hs1_bool, hb1, ho1⟩,
    ⟨by rw [h0]; exact c.edZSMul_onCurve hb0 _,
     by rw [h1]; exact c.edZSMul_onCurve hb1 _⟩⟩

def circuit (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (h2 : pedersenNSegments n = 2) :
    FormalCircuit (F p) (fields n) fieldPair where
  main := main c n bases h2
  elaborated := elaborated c n bases h2
  Assumptions := Assumptions c n bases
  Spec := Spec c n bases
  soundness := soundness c n bases h2
  completeness := completeness c n bases h2
  computableWitnesses := by
    computable_witnesses [PedersenSegment.circuit, BabyAdd.circuitComplete,
      PedersenSegment.segLocalLength, PedersenSegment.segOutBase, Nat.add_zero]

end TwoSeg

namespace MultiSeg

def main (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3)
    (e : Var (fields n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let seg0 ← PedersenSegment.circuit c 50 (by decide)
    ⟨sliceBits n 0 200 e,
      Expression.const (bases[0]'(by omega)).1,
      Expression.const (bases[0]'(by omega)).2⟩
  let acc ← FullSegLoop.circuit c n m bases hm ⟨e, seg0.1, seg0.2⟩
  let segLast ← PedersenSegment.circuit c (pedersenLastWindows n) (lastWindows_pos n)
    ⟨sliceBits n (200 * (m + 2)) (4 * pedersenLastWindows n) e,
      Expression.const (bases[m + 2]'(by omega)).1,
      Expression.const (bases[m + 2]'(by omega)).2⟩
  BabyAdd.circuitComplete c ⟨acc.1, acc.2, segLast.1, segLast.2⟩

instance elaborated (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    ElaboratedCircuit (F p) (fields n) fieldPair (main c n m bases hm) := by
  elaborate_circuit_with {
    localLength _ := 1843 + (m + 1) * 1849 +
      PedersenSegment.segLocalLength (pedersenLastWindows n) + 6
    output _ i₀ :=
      (var { index := i₀ + (1843 + (m + 1) * 1849 +
        PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) },
       var { index := i₀ + (1843 + (m + 1) * 1849 +
        PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) + 1 })
  } using by
    simp +arith only [circuit_norm, PedersenSegment.segLocalLength, PedersenSegment.segOutBase]

theorem soundness (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    Soundness (F p) (main c n m bases hm) (Assumptions c n bases) (Spec c n bases) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec,
    FullSegLoop.circuit, FullSegLoop.Assumptions, FullSegLoop.Spec,
    BabyAdd.circuitComplete, BabyAdd.Spec]
  obtain ⟨hbool, hbases⟩ := h_assumptions
  obtain ⟨hseg0, hloop, hsegLast, hadd⟩ := h_holds
  have hs0_eval : eval env (sliceBits n 0 200 input_var) =
      pedersenSliceBitsVal n 0 200 input := by
    rw [eval_sliceBits, h_input]
  have hs0_bool : ∀ j (_ : j < 200),
      IsBool (eval env (sliceBits n 0 200 input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hs0_eval]
    exact sliceBitsVal_isBool n 0 200 input hbool j hj
  have hnw0 : pedersenSegWindows n 0 = 50 := segWindows_lt_last n 0 (by omega)
  obtain ⟨hb0, ho0⟩ := hbases 0 (by omega); rw [hnw0] at ho0
  have h0 := hseg0 ⟨hs0_bool, hb0, ho0⟩; rw [hs0_eval] at h0
  have h0_pp : (env.get (i₀ + PedersenSegment.segOutBase 50),
      env.get (i₀ + PedersenSegment.segOutBase 50 + 1)) =
      partialPedersen c.toCurveParams bases input 1 := by
    rw [h0, partialPedersen]
    simp only [hm, Nat.zero_lt_succ, ↓reduceDIte, mul_zero, hnw0, partialPedersen, c.edAdd_id_left]
    rw [pedersenSegmentScalar_slice_eq input (show 200 = 4 * pedersenSegWindows n 0 by rw [hnw0])]
  have hacc_final := hloop ⟨hbool, hbases, h0_pp⟩
  have hacc_c : c.onCurve (env.get (i₀ + PedersenSegment.segLocalLength 50 + m * 1849 + 1847),
      env.get (i₀ + PedersenSegment.segLocalLength 50 + m * 1849 + 1848)) := by
    rw [hacc_final]; exact partialPedersen_onCurve c hbases input (m + 2)
  have hsL_eval : eval env (sliceBits n (200 * (m + 2)) (4 * pedersenLastWindows n) input_var) =
      pedersenSliceBitsVal n (200 * (m + 2)) (4 * pedersenLastWindows n) input := by
    rw [eval_sliceBits, h_input]
  have hsL_bool : ∀ j (_ : j < 4 * pedersenLastWindows n),
      IsBool (eval env (sliceBits n (200 * (m + 2)) (4 * pedersenLastWindows n) input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hsL_eval]
    exact sliceBitsVal_isBool n (200 * (m + 2)) (4 * pedersenLastWindows n) input hbool j hj
  have hnwL : pedersenSegWindows n (m + 2) = pedersenLastWindows n := by
    unfold pedersenSegWindows; rw [hm]; simp
  obtain ⟨hbL, hoL⟩ := hbases (m + 2) (by omega); rw [hnwL] at hoL
  have hL := hsegLast ⟨hsL_bool, hbL, hoL⟩; rw [hsL_eval] at hL
  have ha := (hadd ⟨hacc_c, by rw [hL]; exact c.edZSMul_onCurve hbL _⟩).1
  rw [hacc_final, hL] at ha
  have hidx1 : i₀ + (1843 + (m + 1) * 1849 +
      PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) =
      i₀ + PedersenSegment.segLocalLength 50 + (m + 1) * 1849 +
        PedersenSegment.segLocalLength (pedersenLastWindows n) + 1 + 1 + 1 + 1 := by
    rw [segLocalLength_50]; omega
  have hidx2 : i₀ + (1843 + (m + 1) * 1849 +
      PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) + 1 =
      i₀ + PedersenSegment.segLocalLength 50 + (m + 1) * 1849 +
        PedersenSegment.segLocalLength (pedersenLastWindows n) + 5 := by
    rw [segLocalLength_50]; omega
  rw [hidx2, hidx1, ha, ← partialPedersen_full]
  have hpp : partialPedersen c.toCurveParams bases input (pedersenNSegments n) =
      c.edAdd (partialPedersen c.toCurveParams bases input (m + 2))
        (c.edZSMul (bases[m + 2]'(by omega))
          (pedersenSegmentScalar
            (pedersenSliceBitsVal n (200 * (m + 2)) (4 * pedersenLastWindows n) input)
            (pedersenLastWindows n))) := by
    rw [congrArg (partialPedersen c.toCurveParams bases input) hm, partialPedersen]
    have hltL : m + 2 < pedersenNSegments n := by omega
    simp only [hltL, ↓reduceDIte, hnwL]
    rw [pedersenSegmentScalar_slice_eq input (by rw [hnwL])]
  exact hpp.symm

theorem completeness (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    Completeness (F p) (main c n m bases hm) (Assumptions c n bases) := by
  circuit_proof_start [PedersenSegment.circuit, PedersenSegment.Assumptions, PedersenSegment.Spec,
    FullSegLoop.circuit, FullSegLoop.Assumptions, FullSegLoop.Spec,
    BabyAdd.circuitComplete, BabyAdd.Spec]
  obtain ⟨hbool, hbases⟩ := h_assumptions
  obtain ⟨hseg0, hloop, hsegLast, _⟩ := h_env
  have hs0_eval : eval env.toEnvironment (sliceBits n 0 200 input_var) =
      pedersenSliceBitsVal n 0 200 input := by
    rw [eval_sliceBits, h_input]
  have hs0_bool : ∀ j (_ : j < 200),
      IsBool (eval env.toEnvironment (sliceBits n 0 200 input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hs0_eval]
    exact sliceBitsVal_isBool n 0 200 input hbool j hj
  have hnw0 : pedersenSegWindows n 0 = 50 := segWindows_lt_last n 0 (by omega)
  obtain ⟨hb0, ho0⟩ := hbases 0 (by omega); rw [hnw0] at ho0
  have h0 := hseg0 ⟨hs0_bool, hb0, ho0⟩; rw [hs0_eval] at h0
  have h0_pp : (env.get (i₀ + PedersenSegment.segOutBase 50),
      env.get (i₀ + PedersenSegment.segOutBase 50 + 1)) =
      partialPedersen c.toCurveParams bases input 1 := by
    rw [h0, partialPedersen]
    simp only [hm, Nat.zero_lt_succ, ↓reduceDIte, mul_zero, hnw0, partialPedersen, c.edAdd_id_left]
    rw [pedersenSegmentScalar_slice_eq input (show 200 = 4 * pedersenSegWindows n 0 by rw [hnw0])]
  have hacc_final := hloop ⟨hbool, hbases, h0_pp⟩
  have hacc_c : c.onCurve (env.get (i₀ + PedersenSegment.segLocalLength 50 + m * 1849 + 1847),
      env.get (i₀ + PedersenSegment.segLocalLength 50 + m * 1849 + 1848)) := by
    rw [hacc_final]; exact partialPedersen_onCurve c hbases input (m + 2)
  have hsL_eval : eval env.toEnvironment
      (sliceBits n (200 * (m + 2)) (4 * pedersenLastWindows n) input_var) =
      pedersenSliceBitsVal n (200 * (m + 2)) (4 * pedersenLastWindows n) input := by
    rw [eval_sliceBits, h_input]
  have hsL_bool : ∀ j (_ : j < 4 * pedersenLastWindows n),
      IsBool (eval env.toEnvironment
        (sliceBits n (200 * (m + 2)) (4 * pedersenLastWindows n) input_var))[j] := by
    intro j hj; rw [congrArg (fun v => v[j]'hj) hsL_eval]
    exact sliceBitsVal_isBool n (200 * (m + 2)) (4 * pedersenLastWindows n) input hbool j hj
  have hnwL : pedersenSegWindows n (m + 2) = pedersenLastWindows n := by
    unfold pedersenSegWindows; rw [hm]; simp
  obtain ⟨hbL, hoL⟩ := hbases (m + 2) (by omega); rw [hnwL] at hoL
  have hL := hsegLast ⟨hsL_bool, hbL, hoL⟩
  exact ⟨⟨hs0_bool, hb0, ho0⟩,
    ⟨hbool, hbases, h0_pp⟩,
    ⟨hsL_bool, hbL, hoL⟩,
    ⟨hacc_c, by rw [hL]; exact c.edZSMul_onCurve hbL _⟩⟩

def circuit (c : CompleteCurveParams (F p)) (n m : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) (hm : pedersenNSegments n = m + 3) :
    FormalCircuit (F p) (fields n) fieldPair where
  main := main c n m bases hm
  elaborated := elaborated c n m bases hm
  Assumptions := Assumptions c n bases
  Spec := Spec c n bases
  soundness := soundness c n m bases hm
  completeness := completeness c n m bases hm
  computableWitnesses := by
    have hmul1849 : (m + 1).mul 1848 + m + 1 = (m + 1) * 1849 := by
      change (m + 1) * 1848 + m + 1 = (m + 1) * 1849; omega
    have h50 : 30 + (50 - 1) * 37 = 1843 := by decide
    computable_witnesses [PedersenSegment.circuit, FullSegLoop.circuit, BabyAdd.circuitComplete,
      PedersenSegment.segLocalLength, PedersenSegment.segOutBase, hmul1849, h50, Nat.add_zero]

end MultiSeg

def circuitRaw (c : CompleteCurveParams (F p)) (n : ℕ)
    (bases : Vector (F p × F p) (pedersenNSegments n)) :
    { fc : FormalCircuit (F p) (fields n) fieldPair //
      fc.Assumptions = Assumptions c n bases ∧
      fc.Spec = Spec c n bases ∧
      fc.channelsWithRequirements = [] ∧
      (∀ inp, fc.elaborated.localLength inp = totalLen n) ∧
      (∀ inp i₀, fc.elaborated.output inp i₀ =
        (var { index := i₀ + totalOutBase n }, var { index := i₀ + totalOutBase n + 1 })) } :=
  if h1 : pedersenNSegments n = 1 then
    ⟨OneSeg.circuit c n bases h1, rfl, rfl, rfl,
      fun _ => by
        change PedersenSegment.segLocalLength (pedersenLastWindows n) = totalLen n
        simp only [totalLen, totalOutBase, h1, Nat.le_refl, ↓reduceIte,
          PedersenSegment.segLocalLength, PedersenSegment.segOutBase]
        omega,
      fun _ _ => by
        simp only [totalOutBase, h1, Nat.le_refl, ↓reduceIte, OneSeg.circuit, OneSeg.elaborated]
        rfl⟩
  else if h2 : pedersenNSegments n = 2 then
    ⟨TwoSeg.circuit c n bases h2, rfl, rfl, rfl,
      fun _ => by
        change 1843 + PedersenSegment.segLocalLength (pedersenLastWindows n) + 6 = totalLen n
        simp only [totalLen, totalOutBase, h2, show ¬ (2 ≤ 1) by decide, ↓reduceIte],
      fun _ _ => by
        simp only [totalOutBase, h2, show ¬ (2 ≤ 1) by decide, ↓reduceIte,
          TwoSeg.circuit, TwoSeg.elaborated]
        rfl⟩
  else
    have hge3 : pedersenNSegments n = (pedersenNSegments n - 3) + 3 := by
      unfold pedersenNSegments at h1 h2 ⊢; omega
    ⟨MultiSeg.circuit c n (pedersenNSegments n - 3) bases hge3, rfl, rfl, rfl,
      fun _ => by
        have hnot1 : ¬ pedersenNSegments n ≤ 1 := by omega
        change 1843 + (pedersenNSegments n - 3 + 1) * 1849 +
          PedersenSegment.segLocalLength (pedersenLastWindows n) + 6 = totalLen n
        simp only [totalLen, totalOutBase, hnot1, ↓reduceIte]
        have hsub : pedersenNSegments n - 3 + 1 = pedersenNSegments n - 2 := by omega
        rw [hsub],
      fun _ _ => by
        have hnot1 : ¬ pedersenNSegments n ≤ 1 := by omega
        simp only [totalOutBase, hnot1, ↓reduceIte, MultiSeg.circuit]
        have hsub : pedersenNSegments n - 3 + 1 = pedersenNSegments n - 2 := by omega
        change (var { index := _ + (1843 + (pedersenNSegments n - 3 + 1) * 1849 +
            PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) },
          var { index := _ + (1843 + (pedersenNSegments n - 3 + 1) * 1849 +
            PedersenSegment.segLocalLength (pedersenLastWindows n) + 4) + 1 }) = _
        rw [hsub]⟩

/-- General Twisted Edwards Pedersen hash circuit (`Pedersen(n)` in `pedersen.circom`),
parameterized over the curve `c`, non-zero message bit-length `n ≥ 1`, and segment generator table `bases`. -/
def circuit (c : CompleteCurveParams (F p)) (n : ℕ) (_hn : 1 ≤ n)
    (bases : Vector (F p × F p) (pedersenNSegments n)) :
    FormalCircuit (F p) (fields n) fieldPair :=
  let b := circuitRaw c n bases
  let elab' : ElaboratedCircuit (F p) (fields n) fieldPair b.1.main :=
    b.1.elaborated.withData {
      localLength := fun _ => totalLen n
      output := fun _ i₀ =>
        (var { index := i₀ + totalOutBase n }, var { index := i₀ + totalOutBase n + 1 })
    } ⟨b.2.2.2.2.1, b.2.2.2.2.2, List.Subset.refl _⟩
  { b.1 with
    elaborated := elab'
    Assumptions := Assumptions c n bases
    Spec := Spec c n bases
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have h := b.1.requirementsChannelsLawful inp ofs
      rw [b.2.2.2.1] at h
      exact h
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : b.1.Assumptions inp := by rw [b.2.1]; exact ha
      have hs := b.1.soundness ofs env iv inp hin ha' hc
      rw [b.2.2.1] at hs
      have hout_eq : elab'.output iv ofs = b.1.elaborated.output iv ofs := by
        rw [← elab'.output_eq, b.1.elaborated.output_eq]
      rw [hout_eq]
      exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : b.1.Assumptions inp := by rw [b.2.1]; exact ha
      exact b.1.completeness ofs env iv henv inp hin ha' }

/-- Lookup function for the 10 standard BN254 BabyJubjub Pedersen generators (`pedersen.circom`). -/
def basesBN254Fn : Fin 10 → F pBN254 × F pBN254
  | ⟨0, _⟩ => ((10457101036533406547632367118273992217979173478358440826365724437999023779287 : F pBN254),
      (19824078218392094440610104313265183977899662750282163392862422243483260492317 : F pBN254))
  | ⟨1, _⟩ => ((2671756056509184035029146175565761955751135805354291559563293617232983272177 : F pBN254),
      (2663205510731142763556352975002641716101654201788071096152948830924149045094 : F pBN254))
  | ⟨2, _⟩ => ((5802099305472655231388284418920769829666717045250560929368476121199858275951 : F pBN254),
      (5980429700218124965372158798884772646841287887664001482443826541541529227896 : F pBN254))
  | ⟨3, _⟩ => ((7107336197374528537877327281242680114152313102022415488494307685842428166594 : F pBN254),
      (2857869773864086953506483169737724679646433914307247183624878062391496185654 : F pBN254))
  | ⟨4, _⟩ => ((20265828622013100949498132415626198973119240347465898028410217039057588424236 : F pBN254),
      (1160461593266035632937973507065134938065359936056410650153315956301179689506 : F pBN254))
  | ⟨5, _⟩ => ((1487999857809287756929114517587739322941449154962237464737694709326309567994 : F pBN254),
      (14017256862867289575056460215526364897734808720610101650676790868051368668003 : F pBN254))
  | ⟨6, _⟩ => ((14618644331049802168996997831720384953259095788558646464435263343433563860015 : F pBN254),
      (13115243279999696210147231297848654998887864576952244320558158620692603342236 : F pBN254))
  | ⟨7, _⟩ => ((6814338563135591367010655964669793483652536871717891893032616415581401894627 : F pBN254),
      (13660303521961041205824633772157003587453809761793065294055279768121314853695 : F pBN254))
  | ⟨8, _⟩ => ((3571615583211663069428808372184817973703476260057504149923239576077102575715 : F pBN254),
      (11981351099832644138306422070127357074117642951423551606012551622164230222506 : F pBN254))
  | ⟨9, _⟩ => ((18597552580465440374022635246985743886550544261632147935254624835147509493269 : F pBN254),
      (6753322320275422086923032033899357299485124665258735666995435957890214041481 : F pBN254))

/-- Standard 10 BN254 BabyJubjub Pedersen segment generators from `pedersen.circom`
(supports messages up to `2000` bits). -/
def basesBN254 : Vector (F pBN254 × F pBN254) 10 :=
  Vector.ofFn basesBN254Fn

lemma basesBN254_onCurve (i : ℕ) (hi : i < 10) : babyJubjub.onCurve basesBN254[i] := by
  simp only [basesBN254, Vector.getElem_ofFn]
  have h : ∀ j : Fin 10, babyJubjub.onCurve (basesBN254Fn j) := by
    intro j
    fin_cases j <;> (simp only [CurveParams.onCurve, babyJubjub, basesBN254Fn]; decide)
  exact h ⟨i, hi⟩

/-- BN254 BabyJubjub Pedersen hash circuit (`Pedersen(n)` for `1 ≤ n ≤ 2000`, using circomlib's `BASE`). -/
def circuitBN254 (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2000) : FormalCircuit (F pBN254) (fields n) fieldPair :=
  have hseg : pedersenNSegments n ≤ 10 := by unfold pedersenNSegments; omega
  circuit babyJubjub n hn1 (Vector.ofFn fun (i : Fin (pedersenNSegments n)) => basesBN254[i.val]'(by omega))

/-- BLS12-381 Jubjub Pedersen hash circuit (`Pedersen(n)` for `1 ≤ n` and any Jubjub generator table `bases`). -/
def circuitBLS12_381 (n : ℕ) (hn1 : 1 ≤ n)
    (bases : Vector (F pBLS12_381 × F pBLS12_381) (pedersenNSegments n)) :
    FormalCircuit (F pBLS12_381) (fields n) fieldPair :=
  circuit jubjub n hn1 bases

end Pedersen

end Circomlib
