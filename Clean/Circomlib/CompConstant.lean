module

public import Clean.Circuit
public import Clean.Utils.Bits
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.CompConstantLemmas

@[expose] public section

open Clean

/-
Original source code:
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/compconstant.circom
-/

namespace Circomlib
open Utils.Bits

namespace CompConstant
/-
template CompConstant(ct) {
    signal input in[254];
    signal output out;

    signal parts[127];
    signal sout;

    var clsb;
    var cmsb;
    var slsb;
    var smsb;

    var sum=0;

    var b = (1 << 128) -1;
    var a = 1;
    var e = 1;
    var i;

    for (i=0;i<127; i++) {
        clsb = (ct >> (i*2)) & 1;
        cmsb = (ct >> (i*2+1)) & 1;
        slsb = in[i*2];
        smsb = in[i*2+1];

        if ((cmsb==0)&&(clsb==0)) {
            parts[i] <== -b*smsb*slsb + b*smsb + b*slsb;
        } else if ((cmsb==0)&&(clsb==1)) {
            parts[i] <== a*smsb*slsb - a*slsb + b*smsb - a*smsb + a;
        } else if ((cmsb==1)&&(clsb==0)) {
            parts[i] <== b*smsb*slsb - a*smsb + a;
        } else {
            parts[i] <== -a*smsb*slsb + a;
        }

        sum = sum + parts[i];

        b = b -e;
        a = a +e;
        e = e*2;
    }

    sout <== sum;

    component num2bits = Num2Bits(135);

    num2bits.in <== sout;

    out <== num2bits.out[127];
}
-/

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma hp_sumBits_254 [Fact (p > 2^253)] : p > 2 ^ sumBits (numPairs 254) := by
  have h1 : 2 ^ sumBits (numPairs 254) < 2^253 := by decide
  linarith [‹Fact (p > 2^253)›.elim]

omit [Fact p.Prime] in
lemma hp_sumBits_255 [Fact (p > 2^254)] : p > 2 ^ sumBits (numPairs 255) := by
  have h1 : 2 ^ sumBits (numPairs 255) < 2^254 := by decide
  linarith [‹Fact (p > 2^254)›.elim]

/-- General `n`-bit `CompConstant` circuit supporting both even (e.g. 254-bit BN254)
and odd (e.g. 255-bit BLS12-381) bit widths. Odd inputs are zero-padded to an even
number of bits `2 * numPairs n` without changing their numerical value. -/
def mainN (n : ℕ) (hp : p > 2 ^ sumBits (numPairs n)) (ct : ℕ)
    (input : Vector (Expression (F p)) n) := do
  let k := numPairs n
  let m := sumBits k
  let parts : Vector (Expression (F p)) k <== Vector.ofFn fun i =>
    let clsb := (ct >>> (i.val * 2)) &&& 1
    let cmsb := (ct >>> (i.val * 2 + 1)) &&& 1
    let slsb := input[i.val * 2]'(by have := i.isLt; unfold k numPairs at this; omega)
    let smsb : Expression (F p) :=
      if h : i.val * 2 + 1 < n then input[i.val * 2 + 1]'h else 0

    -- Compute b, a values for this iteration
    let b_val : ℤ := 2^(k + 1) - 2^i.val
    let a_val : ℤ := 2^i.val

    if cmsb == 0 && clsb == 0 then
      -(b_val : F p) * smsb * slsb + (b_val : F p) * smsb + (b_val : F p) * slsb
    else if cmsb == 0 && clsb == 1 then
      (a_val : F p) * smsb * slsb - (a_val : F p) * slsb + (b_val : F p) * smsb - (a_val : F p) * smsb + (a_val : F p)
    else if cmsb == 1 && clsb == 0 then
      (b_val : F p) * smsb * slsb - (a_val : F p) * smsb + (a_val : F p)
    else
      -(a_val : F p) * smsb * slsb + (a_val : F p)

  -- Compute sum
  let sout <== parts.sum

  -- Convert sum to bits
  let bits ← Num2Bits.circuit m hp sout

  let out <== bits[k]'(sumBits_gt k)
  return out

private lemma list_sum_eval (env : Environment (F p)) (l : List (Expression (F p))) :
    (l.map (Expression.eval env)).sum = Expression.eval env l.sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, circuit_norm]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [circuit_norm]

instance elaboratedN (n : ℕ) (hp : p > 2 ^ sumBits (numPairs n)) (ct : ℕ) :
    ElaboratedCircuit (F p) (fields n) field (mainN n hp ct) := by
  elaborate_circuit

def circuitN (n : ℕ) (hn : 0 < n) (hp : p > 2 ^ sumBits (numPairs n))
    (c : ℕ) (h_c : c < 2^n) : FormalCircuit (F p) (fields n) field where
  main := mainN n hp c
  elaborated := elaboratedN n hp c
  Assumptions input :=
    (∀ i (_ : i < n), input[i] = 0 ∨ input[i] = 1)

  Spec bits output :=
    output = if fromBits (bits.map ZMod.val) > c then 1 else 0

  soundness := by
    circuit_proof_start [mainN, elaboratedN, Num2Bits.circuit]
    rcases h_holds with ⟨h_parts, h_holds⟩
    rcases h_holds with ⟨h_sout, h_holds⟩
    rcases h_holds with ⟨h_num2bits, h_out⟩
    rcases h_num2bits with ⟨h_sout_range, h_bits_valid⟩

    let k := numPairs n
    let m := sumBits k
    have hk : 0 < k := by unfold k numPairs; omega
    let padded_in : Vector (F p) (2 * k) := padZero input
    let parts : Vector (F p) k := Vector.mapRange k fun i => env.get (i₀ + i)
    let sout : F p := env.get (i₀ + k)
    let bits : Vector (F p) m := Vector.mapRange m fun i => env.get (i₀ + k + 1 + i)
    let out : F p := env.get (i₀ + k + 1 + m)

    have h_parts' :
        ∀ i : Fin k,
          parts[i] = computePart k i.val
            (padded_in[i.val * 2]'(by omega)) (padded_in[i.val * 2 + 1]'(by omega)) c := by
      intro i
      have h_parts_i := congrArg (fun v => v[i]) h_parts
      simp only [circuit_norm] at h_parts_i
      show (Vector.mapRange k fun j => env.get (i₀ + j))[i.val] = _
      simp only [Vector.getElem_mapRange, h_parts_i]
      simp only [apply_ite (Expression.eval env)]
      simp only [circuit_norm]
      have hi2 : i.val * 2 < n := by have := i.isLt; unfold k numPairs at this; omega
      have h_in1 : Expression.eval env (if h : i.val * 2 + 1 < n then input_var[i.val * 2 + 1]'h else 0) =
          padded_in[i.val * 2 + 1]'(by omega) := by
        simp only [padded_in, padZero, Vector.getElem_ofFn]
        split_ifs with h1
        · have := congrArg (fun v => v[i.val * 2 + 1]'h1) h_input
          simpa [circuit_norm] using this
        · simp [circuit_norm]
      rw [h_in1]
      simp only [h_input, computePart, bCoeff, aCoeff, Bool.and_eq_true,
        padded_in, padZero, Vector.getElem_ofFn, hi2, ↓reduceDIte]
      have h_pow_le : (2 : ℕ)^(i : ℕ) ≤ 2^(numPairs n + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h_int_eq_nat_sub :
          ((2^(numPairs n + 1) - 2^(i : ℕ) : ℤ) : F p) = ((2^(numPairs n + 1) - 2^(i : ℕ) : ℕ) : F p) := by
        rw [Int.cast_sub, Nat.cast_sub h_pow_le]
        simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      simp only [k] at *
      simp_rw [h_int_eq_nat_sub]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h_pow_le]
      split_ifs <;> ring

    have h_c_padded : c < 2^(2 * k) :=
      lt_of_lt_of_le h_c (Nat.pow_le_pow_right (by omega) (by unfold k numPairs; omega))

    have h_sum_encodes :=
      sum_bit_encodes_gt hk hp c h_c_padded padded_in (padZero_isBool input h_assumptions) parts h_parts'

    have h_fromBits_eq : fromBits (padded_in.map ZMod.val) = fromBits (input.map ZMod.val) := by
      simp only [padded_in, padZero_map_val, fromBits_padZero]

    have h_sout' : parts.sum = sout := by
      show (Vector.mapRange k fun i => env.get (i₀ + i)).sum = env.get (i₀ + k)
      rw [h_sout]
      have h_vec_eq : (Vector.mapRange k fun i => env.get (i₀ + i)) =
          Vector.map (Expression.eval env) (Vector.mapRange k fun i => var { index := i₀ + i }) := by
        ext j hj
        simp only [Vector.getElem_mapRange, Vector.getElem_map, circuit_norm]
      rw [h_vec_eq]
      simp only [Vector.sum, Vector.toArray_map]
      conv_lhs => rw [← Array.sum_toList, Array.toList_map]
      conv_rhs => rw [← Array.sum_toList]
      exact list_sum_eval env _

    have h_sum_encodes' : sout.val.testBit k = (fromBits (input.map ZMod.val) > c) := by
      rw [← h_sout', ← h_fromBits_eq]
      exact h_sum_encodes

    have h_bits' : bits = fieldToBits m sout := by
      show Vector.mapRange m (fun i => env.get (i₀ + k + 1 + i)) = fieldToBits m (env.get (i₀ + k))
      ext j hj
      have h_bits_j := congrArg (fun v => v[j]) h_bits_valid
      simp only [Vector.getElem_mapRange] at h_bits_j ⊢
      exact h_bits_j

    have h_bits_k : bits[k]'(sumBits_gt k) = if fromBits (input.map ZMod.val) > c then 1 else 0 := by
      rw [h_bits', fieldToBits_testBit sout k m (sumBits_gt k)]
      simp only [h_sum_encodes']

    have h_out' : out = bits[k]'(sumBits_gt k) := by
      simp only [out, bits, Vector.getElem_mapRange]
      simpa [k, m, Nat.add_assoc] using h_out

    exact h_out'.trans h_bits_k

  completeness := by
    circuit_proof_start [mainN, elaboratedN, Num2Bits.circuit]
    rcases h_env with ⟨h_parts, h_sout, h_num2bits, h_out⟩

    let k := numPairs n
    have hk : 0 < k := by unfold k numPairs; omega
    let padded_in : Vector (F p) (2 * k) := padZero input
    let parts : Vector (F p) k := Vector.mapRange k fun i => env.get (i₀ + i)
    let sout : F p := env.get (i₀ + k)

    have h_parts' :
        ∀ i : Fin k,
          parts[i] = computePart k i.val
            (padded_in[i.val * 2]'(by omega)) (padded_in[i.val * 2 + 1]'(by omega)) c := by
      intro i
      have h_parts_i := h_parts i
      show (Vector.mapRange k fun j => env.get (i₀ + j))[i.val] = _
      simp only [Vector.getElem_mapRange, h_parts_i]
      simp only [apply_ite (Expression.eval env.toEnvironment)]
      simp only [circuit_norm]
      have hi2 : i.val * 2 < n := by have := i.isLt; unfold k numPairs at this; omega
      have h_in1 : Expression.eval env.toEnvironment
          (if h : i.val * 2 + 1 < n then input_var[i.val * 2 + 1]'h else 0) =
          padded_in[i.val * 2 + 1]'(by omega) := by
        simp only [padded_in, padZero, Vector.getElem_ofFn]
        split_ifs with h1
        · have := congrArg (fun v => v[i.val * 2 + 1]'h1) h_input
          simpa [circuit_norm] using this
        · simp [circuit_norm]
      rw [h_in1]
      simp only [h_input, computePart, bCoeff, aCoeff, Bool.and_eq_true,
        padded_in, padZero, Vector.getElem_ofFn, hi2, ↓reduceDIte]
      have h_pow_le : (2 : ℕ)^(i : ℕ) ≤ 2^(numPairs n + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h_int_eq_nat_sub :
          ((2^(numPairs n + 1) - 2^(i : ℕ) : ℤ) : F p) = ((2^(numPairs n + 1) - 2^(i : ℕ) : ℕ) : F p) := by
        rw [Int.cast_sub, Nat.cast_sub h_pow_le]
        simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      have h_int_eq_nat_pow : ((2^(i : ℕ) : ℤ) : F p) = ((2^(i : ℕ) : ℕ) : F p) := by
        simp only [Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      simp only [k] at *
      simp_rw [h_int_eq_nat_sub, h_int_eq_nat_pow]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h_pow_le]
      split_ifs <;> ring

    have h_sout' : parts.sum = sout := by
      show (Vector.mapRange k fun i => env.get (i₀ + i)).sum = env.get (i₀ + k)
      rw [h_sout]
      have h_vec_eq : (Vector.mapRange k fun i => env.get (i₀ + i)) =
          Vector.map (Expression.eval env) (Vector.mapRange k fun i => var { index := i₀ + i }) := by
        ext j hj
        simp only [Vector.getElem_mapRange, Vector.getElem_map, circuit_norm]
      rw [h_vec_eq]
      simp only [Vector.sum, Vector.toArray_map]
      conv_lhs => rw [← Array.sum_toList, Array.toList_map]
      conv_rhs => rw [← Array.sum_toList]
      exact list_sum_eval env.toEnvironment _

    have h_parts_bounded :=
      parts_val_bounded hp padded_in (padZero_isBool input h_assumptions) parts c h_parts'

    have h_sum_lt_sumBits := parts_sum_lt_sumBits hk parts h_parts_bounded
    have h_sum_lt_p := parts_sum_lt_p hk hp parts h_parts_bounded

    have h_parts_sum_val : parts.sum.val = (parts.toList.map ZMod.val).sum := by
      rw [vector_sum_eq_list_sum' parts, list_sum_val_eq h_sum_lt_p]

    have h_sout_lt : sout.val < 2 ^ sumBits k := by
      have h_sout_val : parts.sum.val = sout.val := congrArg ZMod.val h_sout'
      rw [← h_sout_val, h_parts_sum_val]
      exact h_sum_lt_sumBits

    and_intros
    · ext i hi
      have h_parts_i := h_parts ⟨i, hi⟩
      simp only [Vector.getElem_mapRange, circuit_norm]
      exact h_parts_i
    · exact h_sout
    · exact h_sout_lt
    · exact h_out

/-- 254-bit `CompConstant` specialization (BN254 / circomlib default). -/
def main [Fact (p < 2^254)] [Fact (p > 2^253)] (ct : ℕ) (input : Vector (Expression (F p)) 254) :=
  mainN 254 hp_sumBits_254 ct input

/-- 254-bit `CompConstant` formal circuit (BN254 / circomlib default). -/
def circuit [Fact (p < 2^254)] [Fact (p > 2^253)] (c : ℕ) (h_c : c < 2^254) :
    FormalCircuit (F p) (fields 254) field :=
  circuitN 254 (by decide) hp_sumBits_254 c h_c

/-- 255-bit `CompConstant` formal circuit (BLS12-381). -/
def circuit255 [Fact (p < 2^255)] [Fact (p > 2^254)] (c : ℕ) (h_c : c < 2^255) :
    FormalCircuit (F p) (fields 255) field :=
  circuitN 255 (by decide) hp_sumBits_255 c h_c

end CompConstant

end Circomlib
