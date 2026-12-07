module

public import Clean.Circuit
public import Clean.Utils.Bits
public import Clean.Circomlib.Bitify
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Circomlib
open Clean
open Utils.Bits

namespace CompConstant

/-! ## General Width Parameters and Helper Definitions -/

/-- Number of 2-bit pairs needed to cover `n` input bits. -/
@[reducible] def numPairs (n : ℕ) : ℕ := (n + 1) / 2

/-- Number of output bits needed by `Num2Bits` for the `CompConstant` sum over `k` pairs.
For `k = 127` (254-bit BN254) this is `135`; for `k = 128` (255-bit BLS12-381) it is `136`. -/
@[reducible] def sumBits (k : ℕ) : ℕ := k + 1 + Nat.clog 2 k

/-- Pad an `n`-element bit vector with a trailing zero bit when `n` is odd so its length
is `2 * numPairs n`. For even `n`, the elements are unchanged. -/
def padZero {α : Type} [Zero α] {n : ℕ} (v : Vector α n) : Vector α (2 * numPairs n) :=
  Vector.ofFn fun i => if h : i.val < n then v[i.val] else 0

/-- The `b` coefficient for `k` pairs at iteration `i`: `b_i = 2^(k + 1) - 2^i`. -/
@[reducible] def bCoeff (k i : ℕ) : ℤ := 2^(k + 1) - 2^i

/-- The `a` coefficient for iteration `i`: `a_i = 2^i`. -/
@[reducible] def aCoeff (i : ℕ) : ℤ := 2^i

/-- Compute the part value for `k` pairs at iteration `i`. -/
def computePart {p : ℕ} [Fact p.Prime] (k i : ℕ) (slsb smsb : F p) (ct : ℕ) : F p :=
  let clsb := (ct >>> (i * 2)) &&& 1
  let cmsb := (ct >>> (i * 2 + 1)) &&& 1
  let b_val : F p := (bCoeff k i : F p)
  let a_val : F p := (aCoeff i : F p)
  if cmsb == 0 && clsb == 0 then
    -b_val * smsb * slsb + b_val * smsb + b_val * slsb
  else if cmsb == 0 && clsb == 1 then
    a_val * smsb * slsb - a_val * slsb + b_val * smsb - a_val * smsb + a_val
  else if cmsb == 1 && clsb == 0 then
    b_val * smsb * slsb - a_val * smsb + a_val
  else
    -a_val * smsb * slsb + a_val

/-- Semantic value of a signal pair (2-bit number: `msb * 2 + lsb`). -/
def signalPairValF {p : ℕ} (slsb smsb : F p) : ℕ := smsb.val * 2 + slsb.val

/-- Semantic value of the signal pair at a two-bit position. -/
def signalPairValAt {p : ℕ} {k : ℕ} (input : Vector (F p) (2 * k)) (i : Fin k) : ℕ :=
  signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega))

/-- Semantic value of constant pair at position `i`. -/
def constPairValAt (i : ℕ) (ct : ℕ) : ℕ :=
  ((ct >>> (i * 2 + 1)) &&& 1) * 2 + ((ct >>> (i * 2)) &&& 1)

/-! ### Helper lemmas for width bounds and padding -/

lemma sumBits_gt (k : ℕ) : k < sumBits k := by
  unfold sumBits
  omega

lemma two_pow_sumBits_gt_two (k : ℕ) (hk : 0 < k) : 2 < 2 ^ sumBits k := by
  have hge : 2 ≤ sumBits k := by unfold sumBits; omega
  have hpow : 2 ^ 2 ≤ 2 ^ sumBits k := Nat.pow_le_pow_right (by omega) hge
  omega

lemma prime_gt_two_of_gt_sumBits {p k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k) : p > 2 := by
  have := two_pow_sumBits_gt_two k hk
  omega

lemma mul_sub_one_lt_two_pow_sumBits (k : ℕ) (hk : 0 < k) :
    k * (2 ^ (k + 1) - 1) < 2 ^ sumBits k := by
  have h1 : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := Nat.sub_one_lt (Nat.two_pow_pos (k + 1)).ne'
  have h2 : k * (2 ^ (k + 1) - 1) < k * 2 ^ (k + 1) := Nat.mul_lt_mul_of_pos_left h1 hk
  have h3 : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by omega) k
  have h4 : k * 2 ^ (k + 1) ≤ 2 ^ Nat.clog 2 k * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h3
  have h5 : 2 ^ Nat.clog 2 k * 2 ^ (k + 1) = 2 ^ sumBits k := by
    unfold sumBits
    rw [← Nat.pow_add, Nat.add_comm]
  omega

lemma two_pow_succ_le_sumBits (k : ℕ) : 2 ^ (k + 1) ≤ 2 ^ sumBits k :=
  Nat.pow_le_pow_right (by omega) (by unfold sumBits; omega)

lemma fromBits_padZero {n : ℕ} (bits : Vector ℕ n) :
    fromBits (padZero bits) = fromBits bits := by
  have haux : ∀ m (_ : n ≤ m),
      Fin.foldl m (fun acc ⟨i, _⟩ => acc + (if h : i < n then bits[i] else 0) * 2^i) 0 =
      Fin.foldl n (fun acc ⟨i, _⟩ => acc + bits[i] * 2^i) 0 := by
    intro m hm
    induction m with
    | zero =>
      have : n = 0 := by omega
      subst this; rfl
    | succ m ih =>
      by_cases hmn : m < n
      · have : m + 1 = n := by omega
        subst this
        congr 1
        funext acc ⟨i, hi⟩
        simp [hi]
      · rw [Fin.foldl_succ_last]
        simp only [Fin.val_last, hmn, ↓reduceDIte, zero_mul, add_zero, Fin.val_castSucc]
        exact ih (by omega)
  unfold fromBits padZero
  simp only [Vector.getElem_ofFn]
  exact haux (2 * numPairs n) (by unfold numPairs; omega)

lemma padZero_map_val {p : ℕ} {n : ℕ} (v : Vector (F p) n) :
    (padZero v).map ZMod.val = padZero (v.map ZMod.val) := by
  ext i hi
  simp only [padZero, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · simp
  · simp [ZMod.val_zero]

lemma padZero_isBool {p : ℕ} {n : ℕ} (v : Vector (F p) n)
    (h : ∀ i (_ : i < n), v[i] = 0 ∨ v[i] = 1) :
    ∀ i (_ : i < 2 * numPairs n), (padZero v)[i] = 0 ∨ (padZero v)[i] = 1 := by
  intro i hi
  simp only [padZero, Vector.getElem_ofFn]
  split_ifs with hin
  · exact h i hin
  · left; rfl

lemma padZero_eval {p : ℕ} [Fact p.Prime] {n : ℕ} (env : Environment (F p))
    (v : Vector (Expression (F p)) n) :
    (padZero v).map (Expression.eval env) = padZero (v.map (Expression.eval env)) := by
  ext i hi
  simp only [padZero, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · rfl
  · simp [circuit_norm]

/-! ### Helper lemmas for coefficients -/

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- The `aCoeff` value is in range for field operations. -/
lemma aCoeff_lt_p {k : ℕ} (hp : p > 2 ^ sumBits k) (i : ℕ) (hi : i < k) : 2^i < p := by
  have h1 : 2^i < 2^(k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : 2^(k + 1) ≤ 2 ^ sumBits k := two_pow_succ_le_sumBits k
  omega

omit [Fact p.Prime] in
/-- The `bCoeff` value is in range for field operations. -/
lemma bCoeff_lt_p {k : ℕ} (hp : p > 2 ^ sumBits k) (i : ℕ) : 2^(k + 1) - 2^i < p := by
  have h1 : 2^(k + 1) - 2^i ≤ 2^(k + 1) := Nat.sub_le _ _
  have h2 : 2^(k + 1) ≤ 2 ^ sumBits k := two_pow_succ_le_sumBits k
  omega

/-- The field value of `aCoeff` equals its natural number value. -/
lemma aCoeff_val {k : ℕ} (hp : p > 2 ^ sumBits k) (i : ℕ) (hi : i < k) :
    (aCoeff i : F p).val = 2^i := by
  have h_a_bound : 2^i < p := aCoeff_lt_p hp i hi
  simp only [aCoeff, Int.cast_pow, Int.cast_ofNat]
  have h_pow_cast : (2 : F p)^i = ((2^i : ℕ) : F p) := by simp only [Nat.cast_pow]; rfl
  rw [h_pow_cast, ZMod.val_natCast_of_lt h_a_bound]

/-- The field value of `bCoeff` equals its natural number value. -/
lemma bCoeff_val {k : ℕ} (hp : p > 2 ^ sumBits k) (i : ℕ) (hi : i < k) :
    (bCoeff k i : F p).val = 2^(k + 1) - 2^i := by
  have h_b_bound : 2^(k + 1) - 2^i < p := bCoeff_lt_p hp i
  have h_2i_lt : 2^i < 2^(k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  simp only [bCoeff]
  have h_eq : ((2 : ℤ)^(k + 1) - 2^i : ℤ) = ((2^(k + 1) - 2^i : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (le_of_lt h_2i_lt)]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [h_eq, Int.cast_natCast, ZMod.val_natCast_of_lt h_b_bound]

/-- Bit extraction with `&&& 1` is either `0` or `1`. -/
lemma bit_and_one_cases (n : ℕ) : n &&& 1 = 0 ∨ n &&& 1 = 1 :=
  (Nat.le_one_iff_eq_zero_or_eq_one).mp Nat.and_le_right

/-! ### Helper lemmas for bit manipulation -/

lemma mod4_mod2_eq_mod2 (n : ℕ) : n % 4 % 2 = n % 2 := by omega

lemma mod4_div2_eq_div2_mod2 (n : ℕ) : n % 4 / 2 = n / 2 % 2 := by omega

lemma pow_double_succ (k : ℕ) : 2 ^ (k * 2 + 1) = 2 ^ (k * 2) * 2 := by ring

/-- Key characterization: `computePart` encodes pair comparison. -/
lemma computePart_characterization {k : ℕ} (hp : p > 2 ^ sumBits k) (i : ℕ) (hi : i < k)
    (slsb smsb : F p) (h_slsb : slsb = 0 ∨ slsb = 1) (h_smsb : smsb = 0 ∨ smsb = 1) (ct : ℕ) :
    let s_pair := signalPairValF slsb smsb
    let c_pair := constPairValAt i ct
    (computePart k i slsb smsb ct).val =
      if s_pair > c_pair then 2^(k + 1) - 2^i
      else if s_pair = c_pair then 0
      else 2^i := by
  have h_val_0 : (0 : F p).val = 0 := ZMod.val_zero
  have h_val_1 : (1 : F p).val = 1 := @ZMod.val_one p ⟨Nat.Prime.one_lt ‹Fact (Nat.Prime p)›.elim⟩
  have h_aCoeff_val : (aCoeff i : F p).val = 2^i := aCoeff_val hp i hi
  have h_bCoeff_val : (bCoeff k i : F p).val = 2^(k + 1) - 2^i := bCoeff_val hp i hi
  have h_cm_cases := bit_and_one_cases (ct >>> (i * 2 + 1))
  have h_cl_cases := bit_and_one_cases (ct >>> (i * 2))

  simp only [signalPairValF, constPairValAt, computePart]
  rcases h_smsb with rfl | rfl <;> rcases h_slsb with rfl | rfl <;>
  rcases h_cm_cases with h_cm | h_cm <;> rcases h_cl_cases with h_cl | h_cl <;>
  simp only [h_val_0, h_val_1, h_cm, h_cl, mul_zero, zero_mul, add_zero, zero_add,
             mul_one, one_mul, beq_self_eq_true, Bool.and_self, Bool.and_true, Bool.true_and,
             ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, sub_zero, sub_self,
             h_aCoeff_val, h_bCoeff_val, Nat.zero_ne_one] <;>
  (simp (config := {decide := true}) only [↓reduceIte]) <;>
  (simp only [show (-↑(bCoeff k i) + ↑(bCoeff k i) + ↑(bCoeff k i) : F p) = ↑(bCoeff k i) by ring,
              show (↑(bCoeff k i) - ↑(aCoeff i) + ↑(aCoeff i) : F p) = ↑(bCoeff k i) by ring,
              show (0 - ↑(aCoeff i) + ↑(aCoeff i) : F p) = 0 by ring,
              show (-↑(aCoeff i) + ↑(aCoeff i) : F p) = 0 by ring,
              h_aCoeff_val, h_bCoeff_val, ZMod.val_zero])

/-! ### Helper lemmas for `sum_range_precise` -/

lemma sum_pow_two_fin (k : ℕ) :
    (Finset.univ : Finset (Fin k)).sum (fun i => 2^i.val) = 2^k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring_nf
    omega

lemma shiftRight_mod4_eq_bits (x k : ℕ) :
    (x >>> k) % 4 = (x / 2^k % 2) + 2 * (x / 2^(k+1) % 2) := by
  simp only [Nat.shiftRight_eq_div_pow]
  have h : x / 2^k % 4 = x / 2^k % 2 + 2 * (x / 2^k / 2 % 2) := by omega
  have h2 : x / 2^k / 2 = x / 2^(k+1) := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul, mul_comm]
  omega

lemma fromBits_testBit_eq {n : ℕ} (bits : Vector ℕ n) (k : ℕ)
    (h_bits : ∀ (i : ℕ) (hi : i < n), bits[i] = 0 ∨ bits[i] = 1)
    (hk : k < n) :
    bits[k] = (fromBits bits) / 2^k % 2 := by
  have h_tb := toBits_fromBits bits h_bits
  have h_eq : (toBits n (fromBits bits))[k] = bits[k] := by rw [h_tb]
  simp only [toBits, Vector.getElem_mapRange, Nat.testBit, Nat.shiftRight_eq_div_pow] at h_eq
  rw [Nat.and_comm, Nat.and_one_is_mod] at h_eq
  have h_mod2 : fromBits bits / 2 ^ k % 2 = 0 ∨ fromBits bits / 2 ^ k % 2 = 1 :=
    Nat.mod_two_eq_zero_or_one _
  rcases h_bits k hk with hb | hb <;> rcases h_mod2 with hm | hm <;> simp_all

lemma fromBits_shiftRight_mod4 {n : ℕ} (bits : Vector ℕ n) (k : ℕ)
    (h_bits : ∀ (i : ℕ) (hi : i < n), bits[i] = 0 ∨ bits[i] = 1)
    (hk : k + 1 < n) :
    (fromBits bits >>> k) % 4 = bits[k] + 2 * bits[k + 1] := by
  rw [shiftRight_mod4_eq_bits, fromBits_testBit_eq bits k h_bits (Nat.lt_of_succ_lt hk),
      fromBits_testBit_eq bits (k+1) h_bits hk]

lemma four_pow_eq_two_pow_double (k : ℕ) : (4:ℕ)^k = 2^(2*k) := by
  calc (4:ℕ)^k = (2^2)^k := by norm_num
    _ = 2^(2*k) := by rw [← Nat.pow_mul]

lemma low_bit_eq_of_pair_eq (x y pos : ℕ) (h_eq : x / 2^(pos * 2) % 4 = y / 2^(pos * 2) % 4) :
    x / 2^(pos * 2) % 2 = y / 2^(pos * 2) % 2 := by
  calc x / 2^(pos * 2) % 2 = (x / 2^(pos * 2) % 4) % 2 := by rw [mod4_mod2_eq_mod2]
    _ = (y / 2^(pos * 2) % 4) % 2 := by rw [h_eq]
    _ = y / 2^(pos * 2) % 2 := by rw [mod4_mod2_eq_mod2]

lemma high_bit_eq_of_pair_eq (x y pos : ℕ) (h_eq : x / 2^(pos * 2) % 4 = y / 2^(pos * 2) % 4) :
    x / 2^(pos * 2 + 1) % 2 = y / 2^(pos * 2 + 1) % 2 := by
  have hpow := pow_double_succ pos
  calc x / 2 ^ (pos * 2 + 1) % 2 = x / (2 ^ (pos * 2) * 2) % 2 := by rw [hpow]
    _ = x / 2 ^ (pos * 2) / 2 % 2 := by rw [Nat.div_div_eq_div_mul]
    _ = x / 2 ^ (pos * 2) % 4 / 2 := by rw [mod4_div2_eq_div2_mod2]
    _ = y / 2 ^ (pos * 2) % 4 / 2 := by rw [h_eq]
    _ = y / 2 ^ (pos * 2) / 2 % 2 := by rw [mod4_div2_eq_div2_mod2]
    _ = y / (2 ^ (pos * 2) * 2) % 2 := by rw [Nat.div_div_eq_div_mul]
    _ = y / 2 ^ (pos * 2 + 1) % 2 := by rw [hpow]

lemma div_pow_eq_zero_of_lt (x n bound : ℕ) (hx : x < 2^bound) (hn : bound ≤ n) :
    x / 2^n = 0 := by
  apply Nat.div_eq_zero_iff.mpr
  right
  calc x < 2^bound := hx
    _ ≤ 2^n := Nat.pow_le_pow_right (by omega) hn

lemma testBit_false_of_bound (x bound i : ℕ) (hx : x < 2^bound) (hi : bound ≤ i) :
    x.testBit i = false := by
  apply Nat.testBit_eq_false_of_lt
  calc x < 2^bound := hx
    _ ≤ 2^i := Nat.pow_le_pow_right (by omega) hi

lemma div_mod_eq_self (n d : ℕ) : n = n / d * d + n % d := by
  have := Nat.div_add_mod n d; linarith

lemma four_pow_pos (k : ℕ) : 0 < 4^k := Nat.pow_pos (by omega : 0 < 4)

lemma high_parts_eq_of_pairs_eq_above {m : ℕ} (x y k : ℕ)
    (h_above : ∀ j : Fin m, j.val > k → (x >>> (j.val * 2)) % 4 = (y >>> (j.val * 2)) % 4)
    (hx : x < 2^(2 * m)) (hy : y < 2^(2 * m)) :
    x / 4^(k + 1) = y / 4^(k + 1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  have h4pow : (4 : ℕ)^(k+1) = 2^(2*(k+1)) := four_pow_eq_two_pow_double (k+1)
  rw [h4pow, Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
  let bit_pos := 2*(k+1) + i
  have hpow_eq : 2^(2*(k+1)) * 2^i = 2^bit_pos := by rw [← Nat.pow_add]
  by_cases hbound : bit_pos < 2 * m
  · let h_pair_pos := bit_pos / 2
    have h_pair_lt_m : h_pair_pos < m := by omega
    have h_pair_eq := h_above ⟨h_pair_pos, h_pair_lt_m⟩ (by omega : h_pair_pos > k)
    simp only [Nat.shiftRight_eq_div_pow] at h_pair_eq
    by_cases h_even : bit_pos % 2 = 0
    · rw [hpow_eq]
      have h_bp_eq : bit_pos = h_pair_pos * 2 := by omega
      rw [h_bp_eq]
      have h_low := low_bit_eq_of_pair_eq x y h_pair_pos h_pair_eq
      simp only [h_low]
    · rw [hpow_eq]
      have h_bp_eq : bit_pos = h_pair_pos * 2 + 1 := by omega
      rw [h_bp_eq]
      have h_high := high_bit_eq_of_pair_eq x y h_pair_pos h_pair_eq
      simp only [h_high]
  · rw [hpow_eq]
    have hx_div := div_pow_eq_zero_of_lt x bit_pos (2 * m) hx (by omega)
    have hy_div := div_pow_eq_zero_of_lt y bit_pos (2 * m) hy (by omega)
    rw [hx_div, hy_div]

lemma mod_four_pow_succ (x k : ℕ) : x % 4^(k+1) = (x / 4^k % 4) * 4^k + x % 4^k := by
  have h41 : (4:ℕ)^(k+1) = 4 * 4^k := by ring
  rw [h41]
  have h_4k_pos : 0 < 4^k := four_pow_pos k
  have h_rem : x % 4^k < 4^k := Nat.mod_lt x h_4k_pos
  have h_qmod : x / 4^k % 4 < 4 := Nat.mod_lt _ (by omega : 0 < 4)
  have h_sum_lt : x / 4^k % 4 * 4^k + x % 4^k < 4 * 4^k := by nlinarith
  have h2 : x = x / 4^k / 4 * (4 * 4^k) + (x / 4^k % 4 * 4^k + x % 4^k) := by
    have h_base := Nat.div_add_mod x (4^k)
    have h_step1 : x = 4^k * (x / 4^k) + x % 4^k := by linarith
    have h_step2 : 4^k * (x / 4^k) = x / 4^k / 4 * (4 * 4^k) + x / 4^k % 4 * 4^k := by
      calc 4^k * (x / 4^k) = 4^k * (x / 4^k / 4 * 4 + x / 4^k % 4) := by
             conv_lhs => rw [div_mod_eq_self (x / 4^k) 4]
        _ = x / 4^k / 4 * 4 * 4^k + x / 4^k % 4 * 4^k := by ring
        _ = x / 4^k / 4 * (4 * 4^k) + x / 4^k % 4 * 4^k := by ring
    linarith
  have h3 : x / 4^k / 4 = x / (4 * 4^k) := by
    rw [Nat.div_div_eq_div_mul]; ring_nf
  rw [h3] at h2
  have h_div_mod := Nat.div_add_mod x (4 * 4^k)
  have h_quot : x / (4 * 4^k) * (4 * 4^k) = (4 * 4^k) * (x / (4 * 4^k)) := by ring
  rw [h_quot] at h2
  omega

lemma lt_of_high_eq_and_pair_lt (x y k : ℕ)
    (h_high_eq : x / 4^(k + 1) = y / 4^(k + 1))
    (h_pair_lt : (x >>> (k * 2)) % 4 < (y >>> (k * 2)) % 4) :
    x < y := by
  simp only [Nat.shiftRight_eq_div_pow] at h_pair_lt
  have h4k : (4:ℕ)^k = 2^(k*2) := by rw [four_pow_eq_two_pow_double]; ring_nf
  have h_pair_lt' : x / 4^k % 4 < y / 4^k % 4 := by rw [h4k]; exact h_pair_lt

  have h_x_low := mod_four_pow_succ x k
  have h_y_low := mod_four_pow_succ y k

  have h_rem_x : x % 4^k < 4^k := Nat.mod_lt x (four_pow_pos k)
  have h_4k_pos : 0 < 4^k := four_pow_pos k

  have h_mod_lt : x % 4^(k+1) < y % 4^(k+1) := by
    rw [h_x_low, h_y_low]
    calc (x / 4^k % 4) * 4^k + x % 4^k
      < (x / 4^k % 4) * 4^k + 4^k := by omega
      _ = (x / 4^k % 4 + 1) * 4^k := by ring
      _ ≤ (y / 4^k % 4) * 4^k := Nat.mul_le_mul_right _ h_pair_lt'
      _ ≤ (y / 4^k % 4) * 4^k + y % 4^k := Nat.le_add_right _ _

  have hx_eq := div_mod_eq_self x (4^(k+1))
  have hy_eq := div_mod_eq_self y (4^(k+1))
  rw [hx_eq, hy_eq, h_high_eq]
  omega

lemma eq_of_all_pairs_eq {m : ℕ} (x y : ℕ) (hx : x < 2^(2 * m)) (hy : y < 2^(2 * m))
    (h_all_eq : ∀ i : Fin m, (x >>> (i.val * 2)) % 4 = (y >>> (i.val * 2)) % 4) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi_bound : i < 2 * m
  · let k : Fin m := ⟨i / 2, by omega⟩
    have h_pair_eq := h_all_eq k
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
    by_cases h_even : i % 2 = 0
    · have h_i_eq : i = k.val * 2 := by
        have hk_def : k.val = i / 2 := rfl
        omega
      rw [h_i_eq]
      simp only [Nat.shiftRight_eq_div_pow] at h_pair_eq
      have h_low := low_bit_eq_of_pair_eq x y k.val h_pair_eq
      simp only [h_low]
    · have h_i_eq : i = k.val * 2 + 1 := by
        have hk_def : k.val = i / 2 := rfl
        omega
      rw [h_i_eq]
      simp only [Nat.shiftRight_eq_div_pow] at h_pair_eq
      have h_high := high_bit_eq_of_pair_eq x y k.val h_pair_eq
      simp only [h_high]
  · have hx_high := testBit_false_of_bound x (2 * m) i hx (by omega)
    have hy_high := testBit_false_of_bound y (2 * m) i hy (by omega)
    rw [hx_high, hy_high]

lemma diff_finset_nonempty_of_ne {m : ℕ} (x y : ℕ) (hx : x < 2^(2 * m)) (hy : y < 2^(2 * m))
    (h_ne : x ≠ y) (diff_finset : Finset (Fin m))
    (h_def : diff_finset = { i : Fin m | (x >>> (i.val * 2)) % 4 ≠ (y >>> (i.val * 2)) % 4 }.toFinset) :
    diff_finset.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h_empty
  have h_all_eq : ∀ i : Fin m, (x >>> (i.val * 2)) % 4 = (y >>> (i.val * 2)) % 4 := by
    intro i
    by_contra h_ne_pair
    have : i ∈ diff_finset := by simp [h_def, h_ne_pair]
    rw [h_empty] at this
    exact Finset.notMem_empty _ this
  exact absurd (eq_of_all_pairs_eq x y hx hy h_all_eq) h_ne

lemma above_max_pairs_eq {m : ℕ} (x y : ℕ) (diff_finset : Finset (Fin m))
    (h_nonempty : diff_finset.Nonempty)
    (h_def : diff_finset = { i : Fin m | (x >>> (i.val * 2)) % 4 ≠ (y >>> (i.val * 2)) % 4 }.toFinset)
    (k : Fin m) (hk : k = diff_finset.max' h_nonempty) :
    ∀ j : Fin m, j > k → (x >>> (j.val * 2)) % 4 = (y >>> (j.val * 2)) % 4 := by
  intro j hj
  by_contra h_ne
  have hj_mem : j ∈ diff_finset := by
    simp only [h_def, Set.mem_toFinset, Set.mem_ofPred_eq]
    exact h_ne
  have h_le := Finset.le_max' diff_finset j hj_mem
  rw [← hk] at h_le
  exact (lt_irrefl _ (lt_of_lt_of_le hj h_le))

lemma exists_msb_win_from_gt {m : ℕ} (x y : ℕ) (hx : x < 2^(2 * m)) (hy : y < 2^(2 * m))
    (h_gt : x > y) :
    ∃ k : Fin m,
      (x >>> (k.val * 2)) % 4 > (y >>> (k.val * 2)) % 4 ∧
      ∀ j : Fin m, j > k → (x >>> (j.val * 2)) % 4 = (y >>> (j.val * 2)) % 4 := by
  let diff_finset := { i : Fin m | (x >>> (i.val * 2)) % 4 ≠ (y >>> (i.val * 2)) % 4 }.toFinset
  have h_nonempty := diff_finset_nonempty_of_ne x y hx hy (by omega) diff_finset rfl
  let k := diff_finset.max' h_nonempty

  have hk_mem : (x >>> (k.val * 2)) % 4 ≠ (y >>> (k.val * 2)) % 4 := by
    have : k ∈ diff_finset := Finset.max'_mem diff_finset h_nonempty
    simp only [diff_finset, Set.mem_toFinset, Set.mem_ofPred_eq] at this
    exact this

  have h_above_eq := above_max_pairs_eq x y diff_finset h_nonempty rfl k rfl

  by_cases h_pair_gt : (x >>> (k.val * 2)) % 4 > (y >>> (k.val * 2)) % 4
  · exact ⟨k, h_pair_gt, h_above_eq⟩
  · have h_pair_lt : (x >>> (k.val * 2)) % 4 < (y >>> (k.val * 2)) % 4 := by
      have h_ne := hk_mem
      omega
    have h_high_eq := high_parts_eq_of_pairs_eq_above x y k.val h_above_eq hx hy
    have h_lt := lt_of_high_eq_and_pair_lt x y k.val h_high_eq h_pair_lt
    omega

lemma fromBits_input_lt_pow {n : ℕ} (input : Vector (F p) n)
    (h_bits : ∀ i (_ : i < n), input[i] = 0 ∨ input[i] = 1) :
    fromBits (input.map ZMod.val) < 2^n := by
  apply fromBits_lt
  intro i hi
  simp only [Vector.getElem_map]
  have hp_gt_1 : 1 < p := Nat.Prime.one_lt ‹Fact (Nat.Prime p)›.elim
  rcases h_bits i hi with h0 | h1
  · left; simp only [ZMod.val_eq_zero]; exact h0
  · right
    apply_fun ZMod.val at h1
    simp only [@ZMod.val_one p ⟨hp_gt_1⟩] at h1
    exact h1

lemma signalPairValF_eq_shiftRight_mod4 {k : ℕ} (input : Vector (F p) (2 * k)) (i : Fin k)
    (h_bits : ∀ j (_ : j < 2 * k), input[j] = 0 ∨ input[j] = 1) :
    signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) =
      (fromBits (input.map ZMod.val) >>> (i.val * 2)) % 4 := by
  unfold signalPairValF
  let bits := input.map ZMod.val
  have h_bits_01 : ∀ (j : ℕ) (hj : j < 2 * k), bits[j] = 0 ∨ bits[j] = 1 := by
    intro j hj
    simp only [Vector.getElem_map, bits]
    have hp_gt_1 : 1 < p := Nat.Prime.one_lt ‹Fact (Nat.Prime p)›.elim
    rcases h_bits j hj with h0 | h1
    · left; simp only [ZMod.val_eq_zero]; exact h0
    · right
      apply_fun ZMod.val at h1
      simp only [@ZMod.val_one p ⟨hp_gt_1⟩] at h1
      exact h1
  have hi_bound : i.val * 2 + 1 < 2 * k := by omega
  have h_fb := fromBits_shiftRight_mod4 bits (i.val * 2) h_bits_01 hi_bound
  simp only [Vector.getElem_map, bits] at h_fb
  rw [h_fb]
  ac_rfl

lemma constPairValAt_eq_shiftRight_mod4' {k : ℕ} (ct : ℕ) (i : Fin k) :
    constPairValAt i.val ct = (ct >>> (i.val * 2)) % 4 := by
  unfold constPairValAt
  have h1 : (ct >>> (i.val * 2 + 1)) &&& 1 = (ct >>> (i.val * 2)) / 2 % 2 := by
    simp only [Nat.shiftRight_add, Nat.shiftRight_one, Nat.and_one_is_mod]
  have h2 : (ct >>> (i.val * 2)) &&& 1 = (ct >>> (i.val * 2)) % 2 := by
    simp only [Nat.and_one_is_mod]
  rw [h1, h2]
  omega

lemma exists_msb_win_position {k : ℕ} (ct : ℕ) (h_ct : ct < 2^(2 * k))
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (h_gt : fromBits (input.map ZMod.val) > ct) :
    ∃ pos : Fin k,
      signalPairValF (input[pos.val * 2]'(by omega)) (input[pos.val * 2 + 1]'(by omega)) >
        constPairValAt pos.val ct ∧
      ∀ j : Fin k, j > pos →
        signalPairValF (input[j.val * 2]'(by omega)) (input[j.val * 2 + 1]'(by omega)) =
          constPairValAt j.val ct := by
  have hx : fromBits (input.map ZMod.val) < 2^(2 * k) := fromBits_input_lt_pow input h_bits
  obtain ⟨pos, h_win, h_above⟩ := exists_msb_win_from_gt (m := k) (fromBits (input.map ZMod.val)) ct hx h_ct h_gt
  refine ⟨pos, ?_, ?_⟩
  · have h_sig := signalPairValF_eq_shiftRight_mod4 input pos h_bits
    have h_const := constPairValAt_eq_shiftRight_mod4' ct pos
    rw [h_sig, h_const]
    exact h_win
  · intro j hj
    have h_sig := signalPairValF_eq_shiftRight_mod4 input j h_bits
    have h_const := constPairValAt_eq_shiftRight_mod4' ct j
    rw [h_sig, h_const]
    exact h_above j hj

lemma msb_determines_le {k : ℕ} (ct : ℕ) (h_ct : ct < 2^(2 * k))
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (h_le : fromBits (input.map ZMod.val) ≤ ct) :
    (∀ i : Fin k, signalPairValAt input i = constPairValAt i.val ct) ∨
    (∃ pos : Fin k,
      signalPairValAt input pos < constPairValAt pos.val ct ∧
      ∀ j : Fin k, j > pos →
        signalPairValAt input j = constPairValAt j.val ct) := by
  let x := fromBits (input.map ZMod.val)
  have hx_lt : x < 2^(2 * k) := fromBits_input_lt_pow input h_bits

  have h_signal_pair : ∀ i : Fin k,
      signalPairValAt input i = (x >>> (i.val * 2)) % 4 :=
    fun i => signalPairValF_eq_shiftRight_mod4 input i h_bits

  have h_const_pair : ∀ i : Fin k, constPairValAt i.val ct = (ct >>> (i.val * 2)) % 4 :=
    fun i => constPairValAt_eq_shiftRight_mod4' ct i

  rcases Nat.lt_or_eq_of_le h_le with h_lt | h_eq
  · right
    obtain ⟨pos, hpos_gt, hpos_eq⟩ := exists_msb_win_from_gt (m := k) ct x h_ct hx_lt h_lt
    use pos
    exact ⟨by rw [h_signal_pair pos, h_const_pair pos]; exact hpos_gt,
           fun j hj => by rw [h_signal_pair j, h_const_pair j]; exact (hpos_eq j hj).symm⟩
  · left
    intro i
    rw [h_signal_pair i, h_const_pair i]
    have hx_eq_ct : x = ct := h_eq
    rw [hx_eq_ct]

lemma computePart_val_bound {k : ℕ} (hp : p > 2 ^ sumBits k) (i : ℕ) (hi : i < k)
    (slsb smsb : F p) (h_slsb : slsb = 0 ∨ slsb = 1) (h_smsb : smsb = 0 ∨ smsb = 1) (ct : ℕ) :
    (computePart k i slsb smsb ct).val ≤ 2^(k + 1) - 1 := by
  have h_char := computePart_characterization hp i hi slsb smsb h_slsb h_smsb ct
  by_cases h_gt : signalPairValF slsb smsb > constPairValAt i ct
  · have h_val : (computePart k i slsb smsb ct).val = 2^(k + 1) - 2^i := by
      simp only [h_gt, ↓reduceIte] at h_char
      exact h_char
    have h_pos : 1 ≤ 2^i := Nat.one_le_two_pow
    omega
  · by_cases h_eq : signalPairValF slsb smsb = constPairValAt i ct
    · have h_val : (computePart k i slsb smsb ct).val = 0 := by
        simp only [h_eq, lt_irrefl, ↓reduceIte] at h_char
        exact h_char
      omega
    · have h_val : (computePart k i slsb smsb ct).val = 2^i := by
        simp only [h_gt, h_eq, ↓reduceIte] at h_char
        exact h_char
      have h2 : 2^i < 2^(k + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega

omit [Fact p.Prime] in
lemma list_sum_val_bound {l : List (F p)} {bound : ℕ}
    (h : ∀ x ∈ l, x.val ≤ bound) :
    (l.map ZMod.val).sum ≤ l.length * bound := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h_x : x.val ≤ bound := h x (List.Mem.head xs)
    have h_xs : ∀ y ∈ xs, y.val ≤ bound := fun y hy => h y (List.Mem.tail x hy)
    have := ih h_xs
    linarith

lemma vector_sum_eq_list_sum' {α} [AddCommMonoid α] {n : ℕ} (v : Vector α n) :
    v.sum = v.toList.sum := by
  rw [Vector.sum_mk, ← Array.sum_toList]
  rfl

lemma list_sum_val_eq {l : List (F p)} (h : (l.map ZMod.val).sum < p) :
    l.sum.val = (l.map ZMod.val).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have h_xs : (xs.map ZMod.val).sum < p := by
      have : x.val < p := ZMod.val_lt x
      linarith
    have ih' := ih h_xs
    rw [ZMod.val_add, ih', Nat.mod_eq_of_lt h]

lemma parts_val_bounded {k : ℕ} (hp : p > 2 ^ sumBits k) (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k) (ct : ℕ)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct) :
    ∀ i : Fin k, parts[i].val ≤ 2^(k + 1) - 1 := by
  intro i
  rw [h_parts i]
  exact computePart_val_bound hp i.val i.isLt _ _
    (h_bits (i.val * 2) (by omega)) (h_bits (i.val * 2 + 1) (by omega)) ct

omit [Fact p.Prime] in
lemma parts_sum_lt_sumBits {k : ℕ} (hk : 0 < k) (parts : Vector (F p) k)
    (h_parts_bounded : ∀ i : Fin k, parts[i].val ≤ 2^(k + 1) - 1) :
    (parts.toList.map ZMod.val).sum < 2 ^ sumBits k := by
  have h_bound : ∀ x, x ∈ parts.toList → x.val ≤ 2^(k + 1) - 1 := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Vector.getElem_toList]
    rw [Vector.length_toList] at hi
    exact h_parts_bounded ⟨i, hi⟩
  calc (parts.toList.map ZMod.val).sum
      ≤ parts.toList.length * (2^(k + 1) - 1) := list_sum_val_bound h_bound
    _ = k * (2^(k + 1) - 1) := by simp [Vector.length_toList]
    _ < 2 ^ sumBits k := mul_sub_one_lt_two_pow_sumBits k hk

omit [Fact p.Prime] in
lemma parts_sum_lt_p {k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k) (parts : Vector (F p) k)
    (h_parts_bounded : ∀ i : Fin k, parts[i].val ≤ 2^(k + 1) - 1) :
    (parts.toList.map ZMod.val).sum < p :=
  lt_trans (parts_sum_lt_sumBits hk parts h_parts_bounded) hp

lemma computePart_val_when_win {k : ℕ} (hp : p > 2 ^ sumBits k) (i : Fin k)
    (input : Vector (F p) (2 * k)) (ct : ℕ)
    (h_bits : ∀ j (_ : j < 2 * k), input[j] = 0 ∨ input[j] = 1)
    (h_win : signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) >
      constPairValAt i.val ct) :
    (computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct).val =
      2^(k + 1) - 2^i.val := by
  have := computePart_characterization hp i.val i.isLt
    (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega))
    (h_bits (i.val * 2) (by omega)) (h_bits (i.val * 2 + 1) (by omega)) ct
  simp only [signalPairValF] at this h_win
  simp only [this, h_win, ↓reduceIte]

lemma computePart_val_when_tie {k : ℕ} (hp : p > 2 ^ sumBits k) (i : Fin k)
    (input : Vector (F p) (2 * k)) (ct : ℕ)
    (h_bits : ∀ j (_ : j < 2 * k), input[j] = 0 ∨ input[j] = 1)
    (h_tie : signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) =
      constPairValAt i.val ct) :
    (computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct).val = 0 := by
  have := computePart_characterization hp i.val i.isLt
    (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega))
    (h_bits (i.val * 2) (by omega)) (h_bits (i.val * 2 + 1) (by omega)) ct
  simp only [signalPairValF] at this h_tie
  simp only [this, h_tie, lt_irrefl, ↓reduceIte]

lemma computePart_val_when_lose {k : ℕ} (hp : p > 2 ^ sumBits k) (i : Fin k)
    (input : Vector (F p) (2 * k)) (ct : ℕ)
    (h_bits : ∀ j (_ : j < 2 * k), input[j] = 0 ∨ input[j] = 1)
    (h_lose : signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) <
      constPairValAt i.val ct) :
    (computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct).val =
      2^i.val := by
  have := computePart_characterization hp i.val i.isLt
    (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega))
    (h_bits (i.val * 2) (by omega)) (h_bits (i.val * 2 + 1) (by omega)) ct
  simp only [signalPairValF] at this h_lose
  have h_not_gt : ¬((input[i.val * 2 + 1]'(by omega)).val * 2 + (input[i.val * 2]'(by omega)).val >
      constPairValAt i.val ct) := by omega
  have h_not_eq : ¬((input[i.val * 2 + 1]'(by omega)).val * 2 + (input[i.val * 2]'(by omega)).val =
      constPairValAt i.val ct) := by omega
  simp only [this, h_not_gt, h_not_eq, ↓reduceIte]

lemma geom_sum_filter_eq {m : ℕ} (k : Fin m) :
    (Finset.filter (fun i : Fin m => i.val < k.val) Finset.univ).sum (fun i : Fin m => 2^i.val)
    = (Finset.univ : Finset (Fin k.val)).sum (fun i => 2^i.val) := by
  symm
  apply Finset.sum_bij (fun (i : Fin k.val) _ => (⟨i.val, Nat.lt_trans i.isLt k.isLt⟩ : Fin m))
  · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt
  · intro _ _ _ _ h; simp only [Fin.mk.injEq] at h; exact Fin.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma sum_sub_pow_eq {k : ℕ} (t : Finset (Fin k)) :
    t.sum (fun i => 2^(k + 1) - 2^i.val) = t.card * 2^(k + 1) - t.sum (fun i => 2^i.val) := by
  induction t using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have h_a_ge : 2^a.val ≤ 2^(k + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (Nat.lt_trans a.isLt (Nat.lt_succ_self k)))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    rw [ih]
    have h_sum_bound : s.sum (fun i => 2^i.val) ≤ s.sum (fun _ => 2^(k + 1)) :=
      Finset.sum_le_sum (fun i _ =>
        Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (Nat.lt_trans i.isLt (Nat.lt_succ_self k))))
    have h_sum_eq : s.sum (fun _ => 2^(k + 1)) = s.card * 2^(k + 1) := by
      simp [Finset.sum_const, smul_eq_mul]
    have h_sum_le : s.sum (fun i => 2^i.val) ≤ s.card * 2^(k + 1) :=
      Nat.le_trans h_sum_bound (Nat.le_of_eq h_sum_eq)
    have h_mul : (s.card + 1) * 2^(k + 1) = s.card * 2^(k + 1) + 2^(k + 1) := by ring
    omega

lemma ties_sum_zero {k : ℕ} (hp : p > 2 ^ sumBits k) (ct : ℕ) (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (ties : Finset (Fin k))
    (h_ties : ties = Finset.filter (fun i : Fin k =>
      signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) =
        constPairValAt i.val ct) Finset.univ) :
    ties.sum (fun i => parts[i].val) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [h_ties] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [h_parts i]
  exact computePart_val_when_tie hp i input ct h_bits hi

lemma wins_sum_val {k : ℕ} (hp : p > 2 ^ sumBits k) (ct : ℕ) (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (wins : Finset (Fin k))
    (h_wins : wins = Finset.filter (fun i : Fin k =>
      signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) >
        constPairValAt i.val ct) Finset.univ) :
    wins.sum (fun i => parts[i].val) = wins.card * 2^(k + 1) - wins.sum (fun i => 2^i.val) := by
  have h_eq : wins.sum (fun i => parts[i].val) = wins.sum (fun i => 2^(k + 1) - 2^i.val) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h_wins] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [h_parts i]
    exact computePart_val_when_win hp i input ct h_bits hi
  rw [h_eq, sum_sub_pow_eq]

lemma losses_sum_val {k : ℕ} (hp : p > 2 ^ sumBits k) (ct : ℕ) (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (losses : Finset (Fin k))
    (h_losses : losses = Finset.filter (fun i : Fin k =>
      signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) <
        constPairValAt i.val ct) Finset.univ) :
    losses.sum (fun i => parts[i].val) = losses.sum (fun i => 2^i.val) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h_losses] at hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [h_parts i]
  exact computePart_val_when_lose hp i input ct h_bits hi

omit [Fact p.Prime] in
lemma parts_list_sum_eq_finset_sum {k : ℕ} (parts : Vector (F p) k) :
    (parts.toList.map ZMod.val).sum = (Finset.univ : Finset (Fin k)).sum (fun i => parts[i].val) := by
  trans (List.ofFn (fun i : Fin k => parts[i].val)).sum
  · congr 1
    apply List.ext_getElem
    · rw [List.length_map, Vector.length_toList, List.length_ofFn]
    · intro i h1 h2
      rw [List.length_map, Vector.length_toList] at h1
      simp only [List.getElem_map, Vector.getElem_toList, List.getElem_ofFn]
      rfl
  · simp only [List.sum_ofFn]

lemma sum_partition {k : ℕ} (hp : p > 2 ^ sumBits k) (ct : ℕ) (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct) :
    let wins := Finset.filter (fun i : Fin k =>
      signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) >
        constPairValAt i.val ct) Finset.univ
    let losses := Finset.filter (fun i : Fin k =>
      signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) <
        constPairValAt i.val ct) Finset.univ
    let W := wins.sum (fun i => 2^i.val)
    let Λ := losses.sum (fun i => 2^i.val)
    (parts.toList.map ZMod.val).sum = wins.card * 2^(k + 1) - W + Λ := by
  intro wins losses W Λ
  rw [parts_list_sum_eq_finset_sum]

  let ties := Finset.filter (fun i : Fin k =>
    signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) =
      constPairValAt i.val ct) Finset.univ

  have h_disjoint_wl : Disjoint wins losses := by
    simp only [wins, losses, Finset.disjoint_filter]; intro i _ h1 h2; omega
  have h_disjoint_wt : Disjoint wins ties := by
    simp only [wins, ties, Finset.disjoint_filter]; intro i _ h1 h2; omega
  have h_disjoint_lt : Disjoint losses ties := by
    simp only [losses, ties, Finset.disjoint_filter]; intro i _ h1 h2; omega

  have h_union : wins ∪ losses ∪ ties = Finset.univ := by
    ext i; simp only [Finset.mem_union, wins, losses, ties, Finset.mem_filter,
                      Finset.mem_univ, true_and, iff_true]; omega

  have h_ties_zero : ties.sum (fun i => parts[i].val) = 0 :=
    ties_sum_zero hp ct input h_bits parts h_parts ties rfl

  calc (Finset.univ : Finset (Fin k)).sum (fun i => parts[i].val)
      = (wins ∪ losses ∪ ties).sum (fun i => parts[i].val) := by rw [h_union]
    _ = (wins ∪ losses).sum (fun i => parts[i].val) + ties.sum (fun i => parts[i].val) :=
        Finset.sum_union (by rw [Finset.disjoint_union_left]; exact ⟨h_disjoint_wt, h_disjoint_lt⟩)
    _ = wins.sum (fun i => parts[i].val) + losses.sum (fun i => parts[i].val) +
        ties.sum (fun i => parts[i].val) := by
        rw [Finset.sum_union h_disjoint_wl]
    _ = wins.sum (fun i => parts[i].val) + losses.sum (fun i => parts[i].val) := by
        rw [h_ties_zero]; ring
    _ = wins.card * 2^(k + 1) - W + Λ := by
        rw [wins_sum_val hp ct input h_bits parts h_parts wins rfl,
            losses_sum_val hp ct input h_bits parts h_parts losses rfl]

lemma pow_sum_bound {k : ℕ} (s : Finset (Fin k)) : s.sum (fun i => 2^i.val) ≤ 2^k - 1 := by
  calc s.sum (fun i => 2^i.val)
      ≤ (Finset.univ : Finset (Fin k)).sum (fun i => 2^i.val) :=
        Finset.sum_le_sum_of_subset (fun _ _ => Finset.mem_univ _)
    _ = 2^k - 1 := sum_pow_two_fin k

lemma pow_sum_ge_of_mem {k : ℕ} (s : Finset (Fin k)) (pos : Fin k) (hpos : pos ∈ s) :
    s.sum (fun i => 2^i.val) ≥ 2^pos.val := by
  show 2^pos.val ≤ s.sum (fun i => 2^i.val)
  exact Finset.single_le_sum (f := fun i : Fin k => 2^i.val) (fun _ _ => Nat.zero_le _) hpos

lemma pow_sum_lt_of_all_below {k : ℕ} (s : Finset (Fin k)) (pos : Fin k)
    (h_all_lt : ∀ j ∈ s, j < pos) : s.sum (fun i => 2^i.val) < 2^pos.val := by
  have h_subset : s ⊆ Finset.filter (fun i : Fin k => i.val < pos.val) Finset.univ := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h_all_lt j hj
  have h1 : s.sum (fun i => 2^i.val) ≤
      (Finset.filter (fun i : Fin k => i.val < pos.val) Finset.univ).sum (fun i => 2^i.val) :=
    Finset.sum_le_sum_of_subset h_subset
  have h_sum_eq := geom_sum_filter_eq pos
  have h2 : (Finset.filter (fun i : Fin k => i.val < pos.val) Finset.univ).sum (fun i => 2^i.val)
          ≤ 2^pos.val - 1 := by rw [h_sum_eq, sum_pow_two_fin]
  have h3 : 2^pos.val - 1 < 2^pos.val := Nat.sub_one_lt (Nat.two_pow_pos pos.val).ne'
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3

omit [Fact p.Prime] in
lemma losses_below_win_position {k : ℕ} (input : Vector (F p) (2 * k)) (ct : ℕ) (pos : Fin k)
    (h_win_pos : signalPairValF (input[pos.val * 2]'(by omega)) (input[pos.val * 2 + 1]'(by omega)) >
      constPairValAt pos.val ct)
    (h_tie_above : ∀ j : Fin k, j > pos →
      signalPairValF (input[j.val * 2]'(by omega)) (input[j.val * 2 + 1]'(by omega)) =
        constPairValAt j.val ct)
    (i : Fin k)
    (h_loss : signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) <
      constPairValAt i.val ct) :
    i < pos := by
  by_contra h_not_lt
  push Not at h_not_lt
  have h_ge_pos : pos ≤ i := h_not_lt
  rcases Nat.lt_or_eq_of_le h_ge_pos with h_gt_pos | h_eq_pos
  · have h_tie := h_tie_above i h_gt_pos
    simp only [signalPairValF] at h_loss h_tie
    omega
  · have h_eq : pos = i := Fin.ext h_eq_pos
    subst h_eq
    simp only [signalPairValF] at h_loss h_win_pos
    omega

omit [Fact p.Prime] in
lemma wins_below_lose_position {k : ℕ} (input : Vector (F p) (2 * k)) (ct : ℕ) (pos : Fin k)
    (h_lose_pos : signalPairValF (input[pos.val * 2]'(by omega)) (input[pos.val * 2 + 1]'(by omega)) <
      constPairValAt pos.val ct)
    (h_tie_above : ∀ j : Fin k, j > pos →
      signalPairValF (input[j.val * 2]'(by omega)) (input[j.val * 2 + 1]'(by omega)) =
        constPairValAt j.val ct)
    (i : Fin k)
    (h_win : signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) >
      constPairValAt i.val ct) :
    i < pos := by
  by_contra h_not_lt
  push Not at h_not_lt
  have h_ge_pos : pos ≤ i := h_not_lt
  rcases Nat.lt_or_eq_of_le h_ge_pos with h_gt_pos | h_eq_pos
  · have h_tie := h_tie_above i h_gt_pos
    simp only [signalPairValF] at h_win h_tie
    omega
  · have h_eq : pos = i := Fin.ext h_eq_pos
    subst h_eq
    simp only [signalPairValF] at h_win h_lose_pos
    omega

lemma div_wins_case {k : ℕ} (n W Λ : ℕ) (h_n_pos : n ≥ 1) (hW_bound : W ≤ 2^k - 1)
    (hW_gt_Λ : W > Λ) (hW_sub_Λ_bound : W - Λ < 2^k) :
    (n * 2^(k + 1) - W + Λ) / 2^k = 2 * n - 1 := by
  have h_W_ge_Λ : W ≥ Λ := Nat.le_of_lt hW_gt_Λ
  have h_W_lt : W < 2^k := Nat.lt_of_le_of_lt hW_bound (Nat.sub_one_lt (Nat.two_pow_pos k).ne')
  have h1 : (2 : ℕ)^k ≤ 1 * 2^(k + 1) := by
    calc (2 : ℕ)^k ≤ 2^(k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = 1 * 2^(k + 1) := by ring
  have h2 : 1 * 2^(k + 1) ≤ n * 2^(k + 1) := Nat.mul_le_mul_right _ h_n_pos
  have h3 : W < n * 2^(k + 1) := calc W < 2^k := h_W_lt
    _ ≤ 1 * 2^(k + 1) := h1
    _ ≤ n * 2^(k + 1) := h2
  have h_W_le : W ≤ n * 2^(k + 1) := Nat.le_of_lt h3
  have h_rearrange : n * 2^(k + 1) - W + Λ = n * 2^(k + 1) - (W - Λ) := by omega
  rw [h_rearrange]
  have h_WΛ_pos : W - Λ > 0 := Nat.sub_pos_of_lt hW_gt_Λ
  have h_mul_eq : n * 2^(k + 1) = 2 * n * 2^k := by rw [pow_succ]; ring
  have h_2n_split : 2 * n * 2^k = (2 * n - 1) * 2^k + 2^k := by
    calc 2 * n * 2^k = (2 * n - 1 + 1) * 2^k := by rw [Nat.sub_add_cancel (by omega : 2 * n ≥ 1)]
      _ = (2 * n - 1) * 2^k + 2^k := by ring
  have h_expand : n * 2^(k + 1) - (W - Λ) = (2 * n - 1) * 2^k + (2^k - (W - Λ)) := by
    calc n * 2^(k + 1) - (W - Λ) = 2 * n * 2^k - (W - Λ) := by rw [h_mul_eq]
      _ = (2 * n - 1) * 2^k + 2^k - (W - Λ) := by rw [h_2n_split]
      _ = (2 * n - 1) * 2^k + (2^k - (W - Λ)) := by omega
  rw [h_expand]
  have h_remainder_lt : 2^k - (W - Λ) < 2^k := Nat.sub_lt (Nat.two_pow_pos k) h_WΛ_pos
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt h_remainder_lt]
  simp

lemma div_losses_case {k : ℕ} (n W Λ : ℕ) (h_n_pos : n ≥ 1) (_hW_bound : W ≤ 2^k - 1)
    (hΛ_bound : Λ ≤ 2^k - 1) (hW_lt_Λ : W < Λ) :
    (n * 2^(k + 1) - W + Λ) / 2^k = 2 * n := by
  have h2 : (2 : ℕ)^k - 1 < 2^(k + 1) := by
    calc (2 : ℕ)^k - 1 < 2^k := Nat.sub_one_lt (Nat.two_pow_pos k).ne'
      _ ≤ 2^(k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (1 : ℕ) * 2^(k + 1) ≤ n * 2^(k + 1) := Nat.mul_le_mul_right _ h_n_pos
  have h_W_le : W ≤ n * 2^(k + 1) := by omega
  have h_rearrange : n * 2^(k + 1) - W + Λ = n * 2^(k + 1) + (Λ - W) := by omega
  rw [h_rearrange]
  have h_expand : n * 2^(k + 1) + (Λ - W) = 2 * n * 2^k + (Λ - W) := by rw [pow_succ]; ring
  rw [h_expand]
  have h_Λ_W_bound : Λ - W < 2^k := by
    have : 2^k - 1 < 2^k := Nat.sub_one_lt (Nat.two_pow_pos k).ne'
    omega
  have h_upper : 2 * n * 2^k + (Λ - W) < (2 * n + 1) * 2^k := by
    calc 2 * n * 2^k + (Λ - W) < 2 * n * 2^k + 2^k := by omega
      _ = (2 * n + 1) * 2^k := by ring
  apply Nat.div_eq_of_lt_le
  · exact Nat.le_add_right _ _
  · exact h_upper

lemma sum_bit_one_when_gt {k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k)
    (ct : ℕ) (h_ct : ct < 2^(2 * k))
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (h_gt : fromBits (input.map ZMod.val) > ct) :
    parts.sum.val / 2^k % 2 = 1 := by
  obtain ⟨pos, h_win_pos, h_tie_above⟩ := exists_msb_win_position ct h_ct input h_bits h_gt
  have h_parts_bounded := parts_val_bounded hp input h_bits parts ct h_parts
  have h_sum_lt_p := parts_sum_lt_p hk hp parts h_parts_bounded

  let wins := Finset.filter (fun i : Fin k =>
    signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) >
      constPairValAt i.val ct) Finset.univ
  let losses := Finset.filter (fun i : Fin k =>
    signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) <
      constPairValAt i.val ct) Finset.univ

  have hpos_in_wins : pos ∈ wins := by
    simp only [wins, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h_win_pos

  have h_losses_lt_pos : ∀ j ∈ losses, j < pos := by
    intro j hj
    simp only [losses, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact losses_below_win_position input ct pos h_win_pos h_tie_above j hj

  let W := wins.sum (fun i => 2^i.val)
  let Λ := losses.sum (fun i => 2^i.val)

  have hW_ge : W ≥ 2^pos.val := pow_sum_ge_of_mem wins pos hpos_in_wins
  have hΛ_lt : Λ < 2^pos.val := pow_sum_lt_of_all_below losses pos h_losses_lt_pos
  have hW_bound : W ≤ 2^k - 1 := pow_sum_bound wins

  have h_wins_nonempty : wins.Nonempty := ⟨pos, hpos_in_wins⟩
  have h_wins_card_pos : 0 < wins.card := Finset.card_pos.mpr h_wins_nonempty

  have h_sum_partition : (parts.toList.map ZMod.val).sum = wins.card * 2^(k + 1) - W + Λ :=
    sum_partition hp ct input h_bits parts h_parts

  rw [vector_sum_eq_list_sum', list_sum_val_eq h_sum_lt_p, h_sum_partition]

  have h_n_pos : wins.card ≥ 1 := h_wins_card_pos
  have h_key := div_wins_case wins.card W Λ h_n_pos hW_bound
    (Nat.lt_of_lt_of_le hΛ_lt hW_ge)
    (Nat.lt_of_le_of_lt (Nat.sub_le W Λ)
      (Nat.lt_of_le_of_lt hW_bound (Nat.sub_one_lt (Nat.two_pow_pos k).ne')))

  rw [h_key]
  have : 2 * wins.card - 1 = 2 * (wins.card - 1) + 1 := by omega
  rw [this]
  simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.one_mod]

lemma sum_zero_when_all_tie {k : ℕ} (hp : p > 2 ^ sumBits k) (ct : ℕ)
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (h_all_tie : ∀ i : Fin k,
      signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) =
        constPairValAt i.val ct) :
    parts.sum.val / 2^k % 2 = 0 := by
  have h_all_zero : ∀ i : Fin k, parts[i].val = 0 := by
    intro i
    rw [h_parts i]
    have := computePart_characterization hp i.val i.isLt
      (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega))
      (h_bits (i.val * 2) (by omega)) (h_bits (i.val * 2 + 1) (by omega)) ct
    simp only [signalPairValF] at this
    have h_tie := h_all_tie i
    simp only [signalPairValF] at h_tie
    simp only [this, h_tie, lt_irrefl, ↓reduceIte]
  have h_sum_zero : parts.sum = 0 := by
    rw [vector_sum_eq_list_sum']
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [Vector.getElem_toList]
    rw [Vector.length_toList] at hi
    have := h_all_zero ⟨i, hi⟩
    simp only [ZMod.val_eq_zero] at this
    exact this
  simp only [h_sum_zero, ZMod.val_zero, Nat.zero_div, Nat.zero_mod]

lemma sum_bit_zero_when_loss {k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k) (ct : ℕ)
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (pos : Fin k)
    (h_lose_pos : signalPairValF (input[pos.val * 2]'(by omega)) (input[pos.val * 2 + 1]'(by omega)) <
      constPairValAt pos.val ct)
    (h_tie_above : ∀ j : Fin k, j > pos →
      signalPairValF (input[j.val * 2]'(by omega)) (input[j.val * 2 + 1]'(by omega)) =
        constPairValAt j.val ct) :
    parts.sum.val / 2^k % 2 = 0 := by
  have h_parts_bounded := parts_val_bounded hp input h_bits parts ct h_parts
  have h_sum_lt_p := parts_sum_lt_p hk hp parts h_parts_bounded

  let wins := Finset.filter (fun i : Fin k =>
    signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) >
      constPairValAt i.val ct) Finset.univ
  let losses := Finset.filter (fun i : Fin k =>
    signalPairValF (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) <
      constPairValAt i.val ct) Finset.univ

  have hpos_in_losses : pos ∈ losses := by
    simp only [losses, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h_lose_pos

  have h_wins_lt_pos : ∀ j ∈ wins, j < pos := by
    intro j hj
    simp only [wins, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact wins_below_lose_position input ct pos h_lose_pos h_tie_above j hj

  let W := wins.sum (fun i => 2^i.val)
  let Λ := losses.sum (fun i => 2^i.val)

  have hW_lt : W < 2^pos.val := pow_sum_lt_of_all_below wins pos h_wins_lt_pos
  have hΛ_ge : Λ ≥ 2^pos.val := pow_sum_ge_of_mem losses pos hpos_in_losses
  have hΛ_bound : Λ ≤ 2^k - 1 := pow_sum_bound losses
  have hW_bound : W ≤ 2^k - 1 := pow_sum_bound wins

  have h_sum_partition : (parts.toList.map ZMod.val).sum = wins.card * 2^(k + 1) - W + Λ :=
    sum_partition hp ct input h_bits parts h_parts

  rw [vector_sum_eq_list_sum', list_sum_val_eq h_sum_lt_p, h_sum_partition]

  have h_key : (wins.card * 2^(k + 1) - W + Λ) / 2^k = 2 * wins.card := by
    by_cases h_wins_zero : wins.card = 0
    · have h_wins_empty : wins = ∅ := Finset.card_eq_zero.mp h_wins_zero
      have hW_zero : W = 0 := by simp only [W, h_wins_empty, Finset.sum_empty]
      simp only [h_wins_zero, hW_zero, Nat.zero_mul, Nat.zero_sub, Nat.zero_add]
      have hΛ_lt : Λ < 2^k := Nat.lt_of_le_of_lt hΛ_bound (Nat.sub_one_lt (Nat.two_pow_pos k).ne')
      rw [Nat.div_eq_of_lt hΛ_lt]
    · exact div_losses_case wins.card W Λ (Nat.one_le_iff_ne_zero.mpr h_wins_zero)
        hW_bound hΛ_bound (by omega)

  rw [h_key]
  omega

lemma sum_bit_zero_when_le {k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k)
    (ct : ℕ) (h_ct : ct < 2^(2 * k))
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct)
    (h_le : fromBits (input.map ZMod.val) ≤ ct) :
    parts.sum.val / 2^k % 2 = 0 := by
  obtain h_all_tie | ⟨pos, h_lose_pos, h_tie_above⟩ := msb_determines_le ct h_ct input h_bits h_le
  · apply sum_zero_when_all_tie hp ct input h_bits parts h_parts
    exact h_all_tie
  · apply sum_bit_zero_when_loss hk hp ct input h_bits parts h_parts pos
    · exact h_lose_pos
    · exact h_tie_above

lemma sum_range_precise {k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k)
    (ct : ℕ) (h_ct : ct < 2^(2 * k))
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct) :
    let sum := parts.sum
    let input_val := fromBits (input.map ZMod.val)
    (input_val > ct → sum.val / 2^k % 2 = 1) ∧
    (input_val ≤ ct → sum.val / 2^k % 2 = 0) := by
  constructor
  · exact sum_bit_one_when_gt hk hp ct h_ct input h_bits parts h_parts
  · exact sum_bit_zero_when_le hk hp ct h_ct input h_bits parts h_parts

lemma sum_bit_encodes_gt {k : ℕ} (hk : 0 < k) (hp : p > 2 ^ sumBits k)
    (ct : ℕ) (h_ct : ct < 2^(2 * k))
    (input : Vector (F p) (2 * k))
    (h_bits : ∀ i (_ : i < 2 * k), input[i] = 0 ∨ input[i] = 1)
    (parts : Vector (F p) k)
    (h_parts : ∀ i : Fin k,
      parts[i] = computePart k i.val (input[i.val * 2]'(by omega)) (input[i.val * 2 + 1]'(by omega)) ct) :
    let sum := parts.sum
    let input_val := fromBits (input.map ZMod.val)
    sum.val.testBit k = (input_val > ct) := by
  have h_range := sum_range_precise hk hp ct h_ct input h_bits parts h_parts
  by_cases h_cmp : fromBits (input.map ZMod.val) > ct
  · have h_odd := h_range.1 h_cmp
    simp only [h_cmp, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.one_and_eq_mod_two, h_odd]
    decide
  · have h_le : fromBits (input.map ZMod.val) ≤ ct := by omega
    have h_even := h_range.2 h_le
    simp only [h_cmp, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.one_and_eq_mod_two, h_even]
    decide

lemma fieldToBits_testBit (x : F p) (k n : ℕ) (hk : k < n) :
    (fieldToBits n x)[k] = if x.val.testBit k then 1 else 0 := by
  simp only [fieldToBits, toBits, Vector.getElem_map, Vector.getElem_mapRange]
  split_ifs <;> simp_all

end CompConstant

end Circomlib
