module

public import Clean.Circuit
public import Clean.Utils.Bits
public import Clean.Circomlib.Bitify
public import Mathlib.Data.Int.Basic

@[expose] public section

open Clean
/-
Original source code:
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/comparators.circom
-/

namespace Circomlib
open Utils.Bits
variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

namespace IsZero
/-
template IsZero() {
    signal input in;
    signal output out;

    signal inv;

    inv <-- in!=0 ? 1/in : 0;

    out <== -in*inv +1;
    in*out === 0;
}
-/
def main (input : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let inv ← witness (.ite (input =? 0) 0 input⁻¹)
  let out <== -input * inv + 1
  input * out === 0
  return out

def circuit : FormalCircuit (F p) field field where
  main

  Spec input output :=
    output = (if input = 0 then 1 else 0)

  soundness := by
    circuit_proof_start
    simp only [h_holds]
    split_ifs with h_ifs
    . simp only [h_ifs, zero_mul, neg_zero, zero_add]
    . rw [neg_add_eq_zero]
      have h1 := h_holds.left
      have h2 := h_holds.right
      rw [h1] at h2
      simp only [mul_eq_zero] at h2
      cases h2
      case neg.inl hl => contradiction
      case neg.inr hr =>
        rw [neg_add_eq_zero] at hr
        exact hr

  completeness := by
    circuit_proof_start
    cases h_env with
    | intro left right =>
      simp only [left] at right
      simp only [right, left, mul_ite, mul_zero, mul_eq_zero, true_and]
      split_ifs <;> aesop

end IsZero

namespace IsEqual
/-
template IsEqual() {
    signal input in[2];
    signal output out;

    component isz = IsZero();

    in[1] - in[0] ==> isz.in;

    isz.out ==> out;
}
-/
def main (input : Expression (F p) × Expression (F p)) := do
  let diff := input.1 - input.2
  let out ← IsZero.circuit diff
  return out

def circuit : FormalCircuit (F p) fieldPair field where
  main

  Spec input output :=
    output = (if input.1 = input.2 then 1 else 0)

  completeness := by
    simp only [circuit_norm, main, IsZero.circuit]

  soundness := by
    circuit_proof_start [IsZero.circuit]
    rw [← h_input]
    simp only

    have h1 : Expression.eval env input_var.1 = input.1 := by
      rw [← h_input]
    have h2 : Expression.eval env input_var.2 = input.2 := by
      rw [← h_input]

    rw [h1, h2] at h_holds
    rw [h_holds, h1, h2]

    apply ite_congr
    . ring_nf
      simp [sub_eq_zero]

    . intro h_eq
      rfl
    . intro h_eq
      rfl

end IsEqual

namespace ForceEqualIfEnabled
/-
template ForceEqualIfEnabled() {
    signal input enabled;
    signal input in[2];

    component isz = IsZero();

    in[1] - in[0] ==> isz.in;

    (1 - isz.out)*enabled === 0;
}
-/
structure Inputs (F : Type) where
  enabled : F
  inp : fieldPair F
deriving ProvableStruct

def main (inputs : Var Inputs (F p)) := do
  let isz ← IsZero.circuit (inputs.inp.2 - inputs.inp.1)
  inputs.enabled * (1 - isz) === 0

def circuit : FormalAssertion (F p) Inputs where
  main

  Assumptions := fun { enabled, inp } =>
    enabled = 0 ∨ enabled = 1

  Spec := fun { enabled, inp } =>
    enabled = 1 → inp.1 = inp.2

  soundness := by
    circuit_proof_start [IsZero.circuit]
    intro h_ie
    simp_all only [one_ne_zero, or_true, one_mul]
    cases h_input with
    | intro h_enabled h_inp =>
      rw [← h_inp]
      simp only
      cases h_holds with
      | intro h1 h2 =>
        rw [h1] at h2
        split_ifs at h2 with h_ifs
        . exact (sub_eq_zero.mp h_ifs).symm
        . simp_all only [sub_zero, one_ne_zero]

  completeness := by
    circuit_proof_start
    constructor
    trivial
    rw [mul_eq_zero, sub_eq_zero]
    cases h_assumptions with
    | inl h_enabled_l => apply Or.inl h_enabled_l
    | inr h_enabled_r =>
      simp_all only [forall_const, one_ne_zero, false_or]
      have h_spec := h_spec.symm
      rw [← sub_eq_zero, ← h_input.right] at h_spec
      rw [h_env]
      simp only [h_spec, ↓reduceIte]
      trivial

end ForceEqualIfEnabled

namespace LessThan
/-
template LessThan(n) {
    assert(n <= 252);
    signal input in[2];
    signal output out;

    component n2b = Num2Bits(n+1);

    n2b.in <== in[0]+ (1 << n) - in[1];

    out <== 1-n2b.out[n];
}
-/
def main (n : ℕ) (hn : 2^(n+1) < p) (input : Expression (F p) × Expression (F p)) := do
  let diff := input.1 + (2^n : F p) - input.2
  let bits ← Num2Bits.circuit (n + 1) hn diff
  let out <== 1 - bits[n]
  return out

/-- The top bit of the shifted difference determines a *signed field
difference*, even when neither input was range-checked. The two endpoints
are asymmetric because the internal shift is exactly `2^n`. -/
def Spec (n : ℕ) (x y out : F p) : Prop :=
  (out = 0 ∧ ∃ k : ℕ, k < 2^n ∧ x - y = k) ∨
  (out = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2^n ∧ y - x = k)

section
omit [Fact (p > 2)]

theorem Spec.sub_of_eq_zero {n : ℕ} {x y out : F p} (h : Spec n x y out) (ho : out = 0) :
    ∃ k : ℕ, k < 2^n ∧ x - y = k := by
  rcases h with ⟨_, hk⟩ | ⟨h1, _⟩
  · exact hk
  · exact (zero_ne_one (ho.symm.trans h1)).elim

theorem Spec.sub_of_eq_one {n : ℕ} {x y out : F p} (h : Spec n x y out) (ho : out = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2^n ∧ y - x = k := by
  rcases h with ⟨h0, _⟩ | ⟨_, hk⟩
  · exact (zero_ne_one (h0.symm.trans ho)).elim
  · exact hk

private lemma val_eq_add_of_sub_eq {x y : F p} {k : ℕ} (h : x - y = k)
    (hk : k + y.val < p) : x.val = k + y.val := by
  have he : x = ((k + y.val : ℕ) : F p) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact sub_eq_iff_eq_add.mp h
  rw [he, ZMod.val_natCast_of_lt hk]

/-- The original unsigned comparison follows under the original input bounds. -/
theorem Spec.eq_ite {n : ℕ} {x y out : F p} (h : Spec n x y out)
    (hn : 2^(n+1) < p) (hx : x.val < 2^n) (hy : y.val ≤ 2^n) :
    out = if x.val < y.val then 1 else 0 := by
  rw [pow_succ, mul_two] at hn
  rcases h with ⟨ho, k, hk, he⟩ | ⟨ho, k, hk, hk', he⟩
  · have hv := val_eq_add_of_sub_eq he (by omega)
    rw [ite_eq_right (by omega)]
    exact ho
  · have hv := val_eq_add_of_sub_eq he (by omega)
    rw [ite_eq_left (by omega)]
    exact ho

private lemma spec_of_fieldToBits {n : ℕ} {x y out : F p}
    (hd : (x + 2^n - y).val < 2^(n+1))
    (ho : out = 1 - (fieldToBits (n + 1) (x + 2^n - y))[n]) :
    Spec n x y out := by
  let d := x + 2^n - y
  change d.val < 2^(n+1) at hd
  change out = 1 - (fieldToBits (n + 1) d)[n] at ho
  rw [getElem_fieldToBits, Nat.shiftRight_eq_div_pow] at ho
  have he : (d.val : F p) = x + 2^n - y := ZMod.natCast_zmod_val d
  rw [pow_succ] at hd
  by_cases h : d.val < 2^n
  · refine Or.inr ⟨?_, 2^n - d.val, by omega, by omega, ?_⟩
    · simp only [Nat.div_eq_of_lt h, Nat.zero_mod, Nat.cast_zero, sub_zero] at ho
      exact ho
    · rw [Nat.cast_sub h.le, Nat.cast_pow, Nat.cast_ofNat, he]
      ring
  · have hq : d.val / 2^n = 1 := by
      have hpos : 0 < 2 ^ n := by positivity
      have h₁ : 1 ≤ d.val / 2^n := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h₂ : d.val / 2^n < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    refine Or.inl ⟨?_, d.val - 2^n, by omega, ?_⟩
    · simp only [hq, Nat.mod_eq_of_lt (show 1 < 2 by decide), Nat.cast_one, sub_self] at ho
      exact ho
    · rw [Nat.cast_sub (le_of_not_gt h), Nat.cast_pow, Nat.cast_ofNat, he]
      ring

private lemma val_add_sub_lt {n : ℕ} {x y : F p} (hn : 2^(n+1) < p)
    (hx : x.val < 2^n) (hy : y.val ≤ 2^n) : (x + 2^n - y).val < 2^(n+1) := by
  rw [pow_succ, mul_two] at hn ⊢
  have ht : ((2 : F p)^n).val = 2^n := by
    rw [← Nat.cast_two, ← Nat.cast_pow, ZMod.val_natCast_of_lt (by omega)]
  have ha : (x + 2^n).val = x.val + 2^n := by
    rw [ZMod.val_add_of_lt (by omega), ht]
  rw [ZMod.val_sub (by omega)]
  omega
end

def circuit (n : ℕ) (hn : 2^(n+1) < p) : GeneralFormalCircuit (F p) fieldPair field where
  main := main n hn

  ProverAssumptions := fun (x, y) _ _ => x.val < 2^n ∧ y.val ≤ 2^n
  Spec := fun (x, y) out _ => Spec n x y out

  soundness := by
    circuit_proof_start [Num2Bits.circuit]
    have hx_eval : Expression.eval env input_var.1 = input.1 :=
      congrArg Prod.fst h_input
    have hy_eval : Expression.eval env input_var.2 = input.2 :=
      congrArg Prod.snd h_input
    simp only [hx_eval, hy_eval] at h_holds
    obtain ⟨⟨hd, hbits⟩, ho⟩ := h_holds
    apply spec_of_fieldToBits hd
    rw [← hbits]
    simp only [circuit_norm]
    exact ho

  completeness := by
    circuit_proof_start [Num2Bits.circuit]
    obtain ⟨hx, hy⟩ := h_assumptions
    have hx_eval : Expression.eval env input_var.1 = input.1 :=
      congrArg Prod.fst h_input
    have hy_eval : Expression.eval env input_var.2 = input.2 :=
      congrArg Prod.snd h_input
    simp only [hx_eval, hy_eval] at h_env ⊢
    exact ⟨val_add_sub_lt hn hx hy, h_env.right⟩

end LessThan

omit [Fact (p > 2)] in
private lemma val_add_one_of_lt {n : ℕ} {x : F p} (hn : 2^(n+1) < p)
    (hx : x.val < 2^n) : (x + 1).val = x.val + 1 := by
  rw [pow_succ, mul_two] at hn
  rw [ZMod.val_add_of_lt, ZMod.val_one]
  rw [ZMod.val_one]
  omega

namespace LessEqThan
/-
template LessEqThan(n) {
    signal input in[2];
    signal output out;

    component lt = LessThan(n);

    lt.in[0] <== in[0];
    lt.in[1] <== in[1]+1;
    lt.out ==> out;
}
-/
omit [Fact (p > 2)] in
theorem eq_ite {n : ℕ} {x y out : F p} (h : LessThan.Spec n x (y + 1) out)
    (hn : 2^(n+1) < p) (hx : x.val < 2^n) (hy : y.val < 2^n) :
    out = if x.val ≤ y.val then 1 else 0 := by
  have hv := val_add_one_of_lt hn hy
  have he := h.eq_ite hn hx (by omega)
  simpa only [hv, Nat.lt_add_one_iff] using he

def circuit (n : ℕ) (hn : 2^(n+1) < p) : GeneralFormalCircuit (F p) fieldPair field where
  main := fun (x, y) =>
    LessThan.circuit n hn (x, y + 1)

  ProverAssumptions := fun (x, y) _ _ => x.val < 2^n ∧ y.val < 2^n
  Spec := fun (x, y) out _ => LessThan.Spec n x (y + 1) out

  soundness := by
    circuit_proof_all [LessThan.circuit]

  completeness := by
    circuit_proof_start [LessThan.circuit]
    subst input
    obtain ⟨hx, hy⟩ := h_assumptions
    have hv := val_add_one_of_lt hn hy
    exact ⟨hx, hv.le.trans (Nat.succ_le_of_lt hy)⟩

end LessEqThan

namespace GreaterThan
/-
template GreaterThan(n) {
    signal input in[2];
    signal output out;

    component lt = LessThan(n);

    lt.in[0] <== in[1];
    lt.in[1] <== in[0];
    lt.out ==> out;
}
-/
omit [Fact (p > 2)] in
theorem eq_ite {n : ℕ} {x y out : F p} (h : LessThan.Spec n y x out)
    (hn : 2^(n+1) < p) (hx : x.val < 2^n) (hy : y.val < 2^n) :
    out = if x.val > y.val then 1 else 0 := by
  exact h.eq_ite hn hy hx.le

def circuit (n : ℕ) (hn : 2^(n+1) < p) : GeneralFormalCircuit (F p) fieldPair field where
  main := fun (x, y) =>
    LessThan.circuit n hn (y, x)

  ProverAssumptions := fun (x, y) _ _ => x.val < 2^n ∧ y.val < 2^n
  Spec := fun (x, y) out _ => LessThan.Spec n y x out

  soundness := by
    circuit_proof_all [LessThan.circuit]

  completeness := by
    circuit_proof_start [LessThan.circuit]
    subst input
    obtain ⟨hx, hy⟩ := h_assumptions
    exact ⟨hy, hx.le⟩

end GreaterThan

namespace GreaterEqThan
/-
template GreaterEqThan(n) {
    signal input in[2];
    signal output out;

    component lt = LessThan(n);

    lt.in[0] <== in[1];
    lt.in[1] <== in[0]+1;
    lt.out ==> out;
}
-/
omit [Fact (p > 2)] in
theorem eq_ite {n : ℕ} {x y out : F p} (h : LessThan.Spec n y (x + 1) out)
    (hn : 2^(n+1) < p) (hx : x.val < 2^n) (hy : y.val < 2^n) :
    out = if x.val ≥ y.val then 1 else 0 := by
  have hv := val_add_one_of_lt hn hx
  have he := h.eq_ite hn hy (by omega)
  simpa only [hv, Nat.lt_add_one_iff] using he

def circuit (n : ℕ) (hn : 2^(n+1) < p) : GeneralFormalCircuit (F p) fieldPair field where
  main := fun (x, y) =>
    LessThan.circuit n hn (y, x + 1)

  ProverAssumptions := fun (x, y) _ _ => x.val < 2^n ∧ y.val < 2^n
  Spec := fun (x, y) out _ => LessThan.Spec n y (x + 1) out

  soundness := by
    circuit_proof_all [LessThan.circuit]

  completeness := by
    circuit_proof_start [LessThan.circuit]
    subst input
    obtain ⟨hx, hy⟩ := h_assumptions
    have hv := val_add_one_of_lt hn hx
    exact ⟨hy, hv.le.trans (Nat.succ_le_of_lt hx)⟩

end GreaterEqThan

end Circomlib
