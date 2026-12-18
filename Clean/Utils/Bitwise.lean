module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Clean.Utils.Field
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
def not64 (a : ℕ) : ℕ := a ^^^ 0xffffffffffffffff

def add32 (a b : ℕ) : ℕ := (a + b) % 2^32

def rotRight8 (x : Fin 256) (offset : Fin 8) : Fin 256 :=
  let low := x % (2^offset.val)
  let high := x / (2^offset.val)
  low * (2^(8-offset.val)) + high

def rotLeft8 (x : Fin 256) (offset : Fin 8) : Fin 256 :=
  let low := x % (2^(8-offset.val))
  let high := x / (2^(8-offset.val))
  low * (2^offset.val) + high

def rotRight64 (x : ℕ) (offset : ℕ) : ℕ :=
  let offset := offset % 64
  let low := x % (2^offset)
  let high := x / (2^offset)
  low * (2^(64-offset)) + high

def rotRight32 (x : ℕ) (offset : ℕ) : ℕ :=
  let offset := offset % 32
  let low := x % (2^offset)
  let high := x / (2^offset)
  low * (2^(32-offset)) + high

def rotLeft64 (value : ℕ) (left : Fin 64) : ℕ:=
  let right := (64 - left) % 64
  rotRight64 value right

lemma rotLeft64_eq_rotRight64 (x : ℕ) (offset : Fin 64) :
    rotLeft64 x offset = rotRight64 x (-offset).val := by
  simp [rotLeft64]

theorem eq_of_mod_eq_and_div_eq (m : ℕ) {x y : ℕ} (mod : x % m = y % m) (div : x / m = y / m) : x = y := by
  rw [←Nat.mod_add_div x m, ←Nat.mod_add_div y m, mod, div]

theorem xor_eq_add {x : ℕ} (n : ℕ) (hx : x < 2^n) (y : ℕ) : x + 2^n * y = x ^^^ 2^n * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [add_comm, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases hi : i < n
  · have : ¬(n ≤ i) := by linarith
    simp [this]
  · have : n ≤ i := by linarith
    replace hx : x < 2^i := by
      apply lt_of_lt_of_le hx
      exact Nat.pow_le_pow_of_le (a:=2) (by norm_num) this
    rw [Nat.testBit_lt_two_pow hx]
    simp [this]

theorem and_mul_two_pow {x y n : ℕ} : 2 ^ n * (x &&& y) =  2 ^ n * x &&&  2 ^ n * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_two_pow_mul, Nat.testBit_and]
  by_cases h : n ≤ i <;> simp [h]

theorem xor_mul_two_pow {x y n : ℕ} : 2 ^ n * (x ^^^ y) =  2 ^ n * x ^^^  2 ^ n * y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_two_pow_mul, Nat.testBit_xor]
  by_cases h : n ≤ i <;> simp [h]

lemma and_mul_two_pow_lt {n : ℕ} {x : ℕ} (hx : x < 2^n) (y : ℕ) : x &&& 2^n * y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow_mul]
  by_cases h : i < n
  · simp [h]
  · have : n ≤ i := by linarith
    replace hx : x < 2^i := by
      apply lt_of_lt_of_le hx
      exact Nat.pow_le_pow_of_le (a:=2) (by norm_num) this
    rw [Nat.testBit_lt_two_pow hx]
    simp

lemma and_xor_sum (x0 x1 y0 y1 : ℕ) (hx0 : x0 < 2^8) (hy0 : y0 < 2^8) :
  (x0 ^^^ (2^8 * x1)) &&& (y0 ^^^ (2^8 * y1)) = (x0 &&& y0) ^^^ 2^8 * (x1 &&& y1) := by
  simp only [Nat.and_xor_distrib_left, Nat.and_xor_distrib_right]
  have zero0 : 2 ^ 8 * x1 &&& y0 = 0 := by rw [Nat.and_comm]; apply and_mul_two_pow_lt hy0
  have zero1 : x0 &&& 2 ^ 8 * y1 = 0 := and_mul_two_pow_lt hx0 _
  rw [zero0, zero1, Nat.xor_zero, Nat.zero_xor]
  congr; symm
  exact and_mul_two_pow

private theorem div_two_testBit (z i : ℕ) : (z / 2).testBit i = z.testBit (i + 1) := by
  have hz : z / 2 = z >>> 1 := by simp [Nat.shiftRight_eq_div_pow]
  rw [hz, Nat.testBit_shiftRight]
  exact congrArg z.testBit (Nat.add_comm 1 i)

private theorem and_div_two (x y : ℕ) : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [div_two_testBit, Nat.testBit_and]

private theorem or_div_two (x y : ℕ) : (x ||| y) / 2 = (x / 2) ||| (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [div_two_testBit, Nat.testBit_or]

private theorem xor_div_two (x y : ℕ) : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [div_two_testBit, Nat.testBit_xor]

private theorem decomp_two (z : ℕ) : z = 2 * (z / 2) + (if z.testBit 0 then 1 else 0) := by
  have hm : z % 2 = if z.testBit 0 then 1 else 0 := by
    rw [Nat.testBit_zero]
    by_cases h : z % 2 = 1
    · simp [h]
    · simp [h]
      omega
  omega

theorem two_mul_and_add_xor (x y : ℕ) : 2 * (x &&& y) + (x ^^^ y) = x + y := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have ih_step := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)) (y / 2)
      conv =>
        lhs
        rw [decomp_two (x &&& y), decomp_two (x ^^^ y), and_div_two, xor_div_two,
          Nat.testBit_and, Nat.testBit_xor]
      conv =>
        rhs
        rw [decomp_two x, decomp_two y]
      cases x.testBit 0 <;> cases y.testBit 0 <;> simp <;> omega

theorem two_mul_or_eq_add_add_xor (x y : ℕ) : 2 * (x ||| y) = x + y + (x ^^^ y) := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx0 : x = 0
    · subst hx0; simp; omega
    · have ih_step := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)) (y / 2)
      conv =>
        lhs
        rw [decomp_two (x ||| y), or_div_two, Nat.testBit_or]
      conv =>
        rhs
        arg 1
        rw [decomp_two x, decomp_two y]
      conv =>
        rhs
        arg 2
        rw [decomp_two (x ^^^ y), xor_div_two, Nat.testBit_xor]
      cases x.testBit 0 <;> cases y.testBit 0 <;> simp <;> omega

theorem not64_eq_sub {x : ℕ} (x_lt : x < 2^64) :
    not64 x = 2^64 - 1 - x := by
  rw [not64]
  change x ^^^ (2 ^ 64 - 1) = 2 ^ 64 - 1 - x
  have h_disj : x &&& (x ^^^ (2 ^ 64 - 1)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    by_cases hi : i < 64
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]
      cases x.testBit i <;> rfl
    · have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hx_false : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x_lt hpow)
      simp [hx_false]
  have h_xor_self : x ^^^ (x ^^^ (2 ^ 64 - 1)) = 2 ^ 64 - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases x.testBit i <;> cases (2 ^ 64 - 1).testBit i <;> rfl
  have h_sum := two_mul_and_add_xor x (x ^^^ (2 ^ 64 - 1))
  rw [h_disj, h_xor_self] at h_sum
  omega

-- Bitwise AND theorems

/-- For binary values, 0 is the absorbing element for `&&&` -/
theorem and_zero_absorb (a : ℕ) :
    0 &&& a = 0 := by
  exact Nat.zero_and a

/-- For binary values, 1 is the identity element for `&&&` -/
theorem and_one_id_binary (a : ℕ) (ha : a = 0 ∨ a = 1) :
    1 &&& a = a := by
  cases ha with
  | inl h0 => rw [h0]; rfl
  | inr h1 => rw [h1]; rfl
