module

public import Clean.Circomlib.Comparators

/-! Regression tests for the comparator interface. No child operations are unfolded. -/

@[expose] public section

open Clean Circomlib

namespace TestComparators
variable {p : ℕ} [Fact p.Prime]

section
variable {n : ℕ} (hn : 2^(n+1) < p) (x y out : F p) (data : ProverData (F p))

-- The old specifications are consequences of the new ones under the same bounds.
example (hx : x.val < 2^n) (hy : y.val ≤ 2^n)
    (hs : (LessThan.circuit n hn).Spec (x, y) out data) :
    out = if x.val < y.val then 1 else 0 :=
  LessThan.Spec.eq_ite hs hn hx hy

example (hx : x.val < 2^n) (hy : y.val < 2^n)
    (hs : (LessEqThan.circuit n hn).Spec (x, y) out data) :
    out = if x.val ≤ y.val then 1 else 0 :=
  LessEqThan.eq_ite hs hn hx hy

example (hx : x.val < 2^n) (hy : y.val < 2^n)
    (hs : (GreaterThan.circuit n hn).Spec (x, y) out data) :
    out = if x.val > y.val then 1 else 0 :=
  GreaterThan.eq_ite hs hn hx hy

example (hx : x.val < 2^n) (hy : y.val < 2^n)
    (hs : (GreaterEqThan.circuit n hn).Spec (x, y) out data) :
    out = if x.val ≥ y.val then 1 else 0 :=
  GreaterEqThan.eq_ite hs hn hx hy

end

namespace BoundCheck

/-- Two comparisons constrain the signed field representative of the input. -/
def main (bits M : ℕ) (hn : 2^(bits+1) < p) (input : Expression (F p)) :
    Circuit (F p) Unit := do
  let shifted := Expression.const (M : F p) + input
  let lower ← LessThan.circuit bits hn (shifted, 0)
  lower === 0
  let upper ← LessThan.circuit bits hn (Expression.const (2 * (M : F p)), shifted)
  upper === 0

def Spec (M : ℕ) (x : F p) : Prop :=
  ∃ m : ℕ, m ≤ M ∧ (x = (m : F p) ∨ x = ((p - m : ℕ) : F p))

-- Both nonnegative differences are small, so their sum lifts to a natural equality.
private lemma spec_of_eq_zero {bits M : ℕ} {x lo hi : F p}
    (hn : 2^(bits+1) < p) (hM : 2*M < 2^bits)
    (hl : LessThan.Spec bits ((M : F p) + x) 0 lo) (hl0 : lo = 0)
    (hu : LessThan.Spec bits (2 * (M : F p)) ((M : F p) + x) hi) (hu0 : hi = 0) :
    Spec M x := by
  obtain ⟨a, ha, hea⟩ := hl.sub_of_eq_zero hl0
  obtain ⟨b, hb, heb⟩ := hu.sub_of_eq_zero hu0
  rw [sub_zero] at hea
  have he : ((a + b : ℕ) : F p) = ((2 * M : ℕ) : F p) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← hea, ← heb]
    ring
  rw [pow_succ, mul_two] at hn
  have hs := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hs
  have hx : x = (a : F p) - (M : F p) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hea
  rcases le_total M a with h | h
  · refine ⟨a - M, by omega, Or.inl ?_⟩
    rw [Nat.cast_sub h]
    exact hx
  · refine ⟨M - a, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub (show M - a ≤ p by omega), ZMod.natCast_self, Nat.cast_sub h, hx]
    ring

/-- Compositional soundness from the two subcircuit specifications alone.
The comparator's own modulus bound suffices. No range hypothesis on the input is needed. -/
theorem soundness (bits M : ℕ) (hn : 2^(bits+1) < p) (hM : 2*M < 2^bits)
    (offset : ℕ) (env : Environment (F p)) (input : Expression (F p))
    (h : ConstraintsHold.Soundness env ((main bits M hn input).operations offset)) :
    Spec M (Expression.eval env input) := by
  simp only [main, circuit_norm, LessThan.circuit] at h
  obtain ⟨hl, hl0, hu, hu0⟩ := h
  exact spec_of_eq_zero hn hM hl hl0 hu hu0

end BoundCheck
end TestComparators
