module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Utils.Bitwise
public import Clean.Utils.Fin
public import Clean.Gadgets.Boolean
public import Clean.Circomlib.Rotate
public import Clean.Circomlib.BinSum
public import Clean.Specs.SHA256

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/sha256/
  - shift.circom
  - ch.circom
  - maj.circom
  - xor3.circom
  - constants.circom
  - sigma.circom
  - sigmaplus.circom
  - t1.circom
  - t2.circom
-/

namespace Circomlib
open Utils.Bits

namespace Sha256

variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

/-! ## Bit-vector arithmetic helpers -/

def bitsVal {n : ℕ} (v : Vector (F p) n) : ℕ :=
  fromBits (v.map ZMod.val)

def AllBool {n : ℕ} (v : Vector (F p) n) : Prop :=
  ∀ i (_ : i < n), IsBool v[i]

omit [Fact (p > 2)] in
lemma allBool_val {n : ℕ} {v : Vector (F p) n} (hv : AllBool v) :
    ∀ i (hi : i < n), (v.map ZMod.val)[i] = 0 ∨ (v.map ZMod.val)[i] = 1 := by
  intro i hi
  simp only [Vector.getElem_map]
  rcases hv i hi with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]

omit [Fact (p > 2)] in
lemma bitsVal_lt {n : ℕ} {v : Vector (F p) n} (hv : AllBool v) :
    bitsVal v < 2 ^ n :=
  fromBits_lt _ (allBool_val hv)

omit [Fact (p > 2)] in
lemma testBit_bitsVal {n : ℕ} {v : Vector (F p) n} (hv : AllBool v) (k : ℕ) :
    (bitsVal v).testBit k = if h : k < n then decide (v[k] = 1) else false := by
  split_ifs with hk
  · have htb := toBits_fromBits (v.map ZMod.val) (allBool_val hv)
    have hki := congrArg (fun u => u[k]'hk) htb
    simp only [toBits, Vector.getElem_mapRange, Vector.getElem_map] at hki
    rcases hv k hk with h0 | h1
    · rw [h0, ZMod.val_zero] at hki
      have hfalse : (bitsVal v).testBit k = false := by
        cases hb : (bitsVal v).testBit k <;> simp_all [bitsVal]
      simp [hfalse, h0]
    · rw [h1, ZMod.val_one] at hki
      have htrue : (bitsVal v).testBit k = true := by
        cases hb : (bitsVal v).testBit k <;> simp_all [bitsVal]
      simp [htrue, h1]
  · apply Nat.testBit_lt_two_pow
    have hlt := bitsVal_lt hv
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))

omit [Fact (p > 2)] in
lemma bitsVal_rotate32 {v : Vector (F p) 32} (hv : AllBool v) (r : ℕ) :
    bitsVal (v.rotate r) = rotRight32 (bitsVal v) r := by
  have hrot_bool : AllBool (v.rotate r) := by
    intro i hi
    rw [Vector.getElem_rotate]
    exact hv _ (Nat.mod_lt _ (by decide))
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsVal hrot_bool k]
  unfold rotRight32
  dsimp only
  set s := r % 32 with hs_def
  have hs_lt : s < 32 := Nat.mod_lt r (by decide)
  have hhigh_lt : bitsVal v / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact bitsVal_lt hv
  rw [mul_comm (bitsVal v % 2 ^ s) (2 ^ (32 - s)),
    Nat.testBit_two_pow_mul_add _ hhigh_lt]
  by_cases hk : k < 32
  · simp only [hk, ↓reduceDIte, Vector.getElem_rotate]
    by_cases hk1 : k < 32 - s
    · simp only [hk1, ↓reduceIte, Nat.testBit_div_two_pow]
      rw [testBit_bitsVal hv (k + s)]
      have hlt : k + s < 32 := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx : (k + r) % 32 = k + s := by omega
      simp only [hidx]
    · simp only [hk1, ↓reduceIte, Nat.testBit_mod_two_pow]
      have hk2 : k - (32 - s) < s := by omega
      simp only [hk2, decide_true, Bool.true_and]
      rw [testBit_bitsVal hv (k - (32 - s))]
      have hlt : k - (32 - s) < 32 := by omega
      simp only [hlt, ↓reduceDIte]
      have hidx : (k + r) % 32 = k - (32 - s) := by omega
      simp only [hidx]
  · simp only [hk, ↓reduceDIte]
    have hk1 : ¬ k < 32 - s := by omega
    simp only [hk1, ↓reduceIte, Nat.testBit_mod_two_pow]
    have hk2 : ¬ k - (32 - s) < s := by omega
    simp [hk2]

omit [Fact (p > 2)] in
lemma bitsVal_take32_of_fieldFromBits {nout : ℕ} (h32 : 32 ≤ nout) {v : Vector (F p) nout}
    (hv : AllBool v) :
    bitsVal (Vector.mapFinRange 32 fun i => v[i.val]'(by omega)) = bitsVal v % 2 ^ 32 := by
  have htake_bool : AllBool (Vector.mapFinRange 32 fun i => v[i.val]'(by omega)) := by
    intro i hi
    simp only [Vector.getElem_mapFinRange]
    exact hv i (by omega)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsVal htake_bool k, Nat.testBit_mod_two_pow, testBit_bitsVal hv k]
  by_cases hk : k < 32
  · have hkn : k < nout := by omega
    simp [hk, hkn, Vector.getElem_mapFinRange]
  · simp [hk]

/-! ## ShR (`sha256/shift.circom`) -/

namespace ShR

def main (n r : ℕ) (inp : Vector (Expression (F p)) n) :
    Circuit (F p) (Vector (Expression (F p)) n) := do
  let out <== Vector.mapFinRange n fun i =>
    if h : i.val + r < n then inp[i.val + r]'h else (0 : Expression (F p))
  return out

def circuit (n r : ℕ) : FormalCircuit (F p) (fields n) (fields n) where
  main := main n r

  Assumptions input := AllBool input

  Spec input output :=
    AllBool output ∧ bitsVal output = bitsVal input / 2 ^ r

  soundness := by
    circuit_proof_start
    have hout : ∀ i (hi : i < n),
        env.get (i₀ + i) = if h : i + r < n then input[i + r]'h else 0 := by
      intro i hi
      have hi_eq := congrArg (fun v => v[i]'hi) h_holds
      simp only [circuit_norm, Vector.getElem_mapRange, Vector.getElem_mapFinRange] at hi_eq
      rw [hi_eq]
      split_ifs with h
      · have h_in := congrArg (fun v => v[i + r]'h) h_input
        simp [circuit_norm] at h_in ⊢
        exact h_in
      · rfl
    have hall : AllBool (Vector.mapRange n fun i => env.get (i₀ + i)) := by
      intro i hi
      simp only [Vector.getElem_mapRange]
      rw [hout i hi]
      split_ifs with h
      · exact h_assumptions (i + r) h
      · exact Or.inl rfl
    refine ⟨hall, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_bitsVal hall k, Nat.testBit_div_two_pow, testBit_bitsVal h_assumptions (k + r)]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Vector.getElem_mapRange]
      rw [hout k hk]
      by_cases hkr : k + r < n
      · simp only [hkr, ↓reduceDIte]
      · simp [hkr]
    · have hkr : ¬ k + r < n := by omega
      simp [hk, hkr]

  completeness := by
    circuit_proof_start
    ext i hi
    simp only [Vector.getElem_mapRange, circuit_norm]
    rw [h_env ⟨i, hi⟩]

end ShR

/-! ## Ch_t (`sha256/ch.circom`) -/

namespace Ch_t

structure Inputs (n : ℕ) (F : Type) where
  a : Vector F n
  b : Vector F n
  c : Vector F n
deriving ProvableStruct

def main (n : ℕ) (input : Var (Inputs n) (F p)) :
    Circuit (F p) (Vector (Expression (F p)) n) := do
  let out <== Vector.mapFinRange n fun k =>
    input.a[k] * (input.b[k] - input.c[k]) + input.c[k]
  return out

def circuit (n : ℕ) : FormalCircuit (F p) (Inputs n) (fields n) where
  main := main n

  Assumptions input := AllBool input.a ∧ AllBool input.b ∧ AllBool input.c

  Spec input output :=
    AllBool output
    ∧ bitsVal output =
        (bitsVal input.a &&& bitsVal input.b) ^^^
        ((bitsVal input.a ^^^ (2 ^ n - 1)) &&& bitsVal input.c)

  soundness := by
    circuit_proof_start
    obtain ⟨ha, hb, hc⟩ := h_assumptions
    have hout : ∀ k (hk : k < n),
        env.get (i₀ + k) = input_a[k] * (input_b[k] - input_c[k]) + input_c[k] := by
      intro k hk
      have hk_eq := congrArg (fun v => v[k]'hk) h_holds
      simp only [circuit_norm, Vector.getElem_mapRange, Vector.getElem_mapFinRange] at hk_eq
      exact hk_eq
    have hall : AllBool (Vector.mapRange n fun i => env.get (i₀ + i)) := by
      intro k hk
      simp only [Vector.getElem_mapRange]
      rw [hout k hk]
      rcases ha k hk with h0 | h0 <;> rcases hb k hk with h1 | h1 <;>
        rcases hc k hk with h2 | h2 <;> simp [IsBool, h0, h1, h2]
    refine ⟨hall, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_bitsVal hall k, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      testBit_bitsVal ha k, testBit_bitsVal hb k, testBit_bitsVal hc k]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Vector.getElem_mapRange, decide_true]
      rw [hout k hk]
      rcases ha k hk with h0 | h0 <;> rcases hb k hk with h1 | h1 <;>
        rcases hc k hk with h2 | h2 <;> simp [h0, h1, h2]
    · simp [hk]

  completeness := by
    circuit_proof_start
    ext i hi
    simp only [Vector.getElem_mapRange, circuit_norm]
    rw [h_env ⟨i, hi⟩]

end Ch_t

/-! ## Maj_t (`sha256/maj.circom`) -/

omit [Fact (p > 2)] in
private lemma maj_bit {a b c : F p} (ha : IsBool a) (hb : IsBool b) (hc : IsBool c) :
    let z := a * (b + c - 2 * (b * c)) + b * c
    IsBool z ∧ (z = 1 ↔ (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1)) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [IsBool]
  all_goals ring_nf; simp

omit [Fact (p > 2)] in
private lemma xor3_bit {a b c : F p} (ha : IsBool a) (hb : IsBool b) (hc : IsBool c) :
    let z := a * (1 - 2 * b - 2 * c + 4 * (b * c)) + b + c - 2 * (b * c)
    IsBool z ∧ (z = 1 ↔ (a = 1) ≠ ((b = 1) ≠ (c = 1))) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [IsBool]
  all_goals ring_nf; simp

namespace Maj_t

structure Inputs (n : ℕ) (F : Type) where
  a : Vector F n
  b : Vector F n
  c : Vector F n
deriving ProvableStruct

def main (n : ℕ) (input : Var (Inputs n) (F p)) :
    Circuit (F p) (Vector (Expression (F p)) n) := do
  let mid <== Vector.mapFinRange n fun k => input.b[k] * input.c[k]
  let out <== Vector.mapFinRange n fun k =>
    input.a[k] * (input.b[k] + input.c[k] - 2 * mid[k]) + mid[k]
  return out

def circuit (n : ℕ) : FormalCircuit (F p) (Inputs n) (fields n) where
  main := main n

  Assumptions input := AllBool input.a ∧ AllBool input.b ∧ AllBool input.c

  Spec input output :=
    AllBool output
    ∧ bitsVal output = Specs.SHA256.Maj (bitsVal input.a) (bitsVal input.b) (bitsVal input.c)

  soundness := by
    circuit_proof_start
    obtain ⟨ha, hb, hc⟩ := h_assumptions
    obtain ⟨h_mid, h_out⟩ := h_holds
    have hout : ∀ k (hk : k < n),
        env.get (i₀ + n + k) =
          input_a[k] * (input_b[k] + input_c[k] - 2 * (input_b[k] * input_c[k])) +
          input_b[k] * input_c[k] := by
      intro k hk
      have hmk := congrArg (fun v => v[k]'hk) h_mid
      have hok := congrArg (fun v => v[k]'hk) h_out
      simp only [circuit_norm, Vector.getElem_mapRange, Vector.getElem_mapFinRange] at hmk hok
      rw [hok, hmk]
    have hall : AllBool (Vector.mapRange n fun i => env.get (i₀ + n + i)) := by
      intro k hk
      simp only [Vector.getElem_mapRange]
      rw [hout k hk]
      exact (maj_bit (ha k hk) (hb k hk) (hc k hk)).1
    refine ⟨hall, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro k
    unfold Specs.SHA256.Maj
    rw [testBit_bitsVal hall k, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
      testBit_bitsVal ha k, testBit_bitsVal hb k, testBit_bitsVal hc k]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Vector.getElem_mapRange]
      rw [hout k hk]
      have hmb := (maj_bit (ha k hk) (hb k hk) (hc k hk)).2
      simp only [hmb]
      rcases ha k hk with h0 | h0 <;> rcases hb k hk with h1 | h1 <;>
        rcases hc k hk with h2 | h2 <;> simp [h0, h1, h2]
    · simp [hk]

  completeness := by
    circuit_proof_start
    obtain ⟨h_mid, h_out⟩ := h_env
    constructor
    · ext i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      rw [h_mid ⟨i, hi⟩]
    · ext i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      rw [h_out ⟨i, hi⟩]

end Maj_t

/-! ## Xor3 (`sha256/xor3.circom`) -/

namespace Xor3

structure Inputs (n : ℕ) (F : Type) where
  a : Vector F n
  b : Vector F n
  c : Vector F n
deriving ProvableStruct

def main (n : ℕ) (input : Var (Inputs n) (F p)) :
    Circuit (F p) (Vector (Expression (F p)) n) := do
  let mid <== Vector.mapFinRange n fun k => input.b[k] * input.c[k]
  let out <== Vector.mapFinRange n fun k =>
    input.a[k] * (1 - 2 * input.b[k] - 2 * input.c[k] + 4 * mid[k]) +
    input.b[k] + input.c[k] - 2 * mid[k]
  return out

def circuit (n : ℕ) : FormalCircuit (F p) (Inputs n) (fields n) where
  main := main n

  Assumptions input := AllBool input.a ∧ AllBool input.b ∧ AllBool input.c

  Spec input output :=
    AllBool output
    ∧ bitsVal output = bitsVal input.a ^^^ bitsVal input.b ^^^ bitsVal input.c

  soundness := by
    circuit_proof_start
    obtain ⟨ha, hb, hc⟩ := h_assumptions
    obtain ⟨h_mid, h_out⟩ := h_holds
    have hout : ∀ k (hk : k < n),
        env.get (i₀ + n + k) =
          input_a[k] * (1 - 2 * input_b[k] - 2 * input_c[k] + 4 * (input_b[k] * input_c[k])) +
          input_b[k] + input_c[k] - 2 * (input_b[k] * input_c[k]) := by
      intro k hk
      have hmk := congrArg (fun v => v[k]'hk) h_mid
      have hok := congrArg (fun v => v[k]'hk) h_out
      simp only [circuit_norm, Vector.getElem_mapRange, Vector.getElem_mapFinRange] at hmk hok
      rw [hok, hmk]
    have hall : AllBool (Vector.mapRange n fun i => env.get (i₀ + n + i)) := by
      intro k hk
      simp only [Vector.getElem_mapRange]
      rw [hout k hk]
      exact (xor3_bit (ha k hk) (hb k hk) (hc k hk)).1
    refine ⟨hall, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_bitsVal hall k, Nat.testBit_xor, Nat.testBit_xor,
      testBit_bitsVal ha k, testBit_bitsVal hb k, testBit_bitsVal hc k]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, Vector.getElem_mapRange]
      rw [hout k hk]
      have hxb := (xor3_bit (ha k hk) (hb k hk) (hc k hk)).2
      simp only [hxb]
      rcases ha k hk with h0 | h0 <;> rcases hb k hk with h1 | h1 <;>
        rcases hc k hk with h2 | h2 <;> simp [h0, h1, h2]
    · simp [hk]

  completeness := by
    circuit_proof_start
    obtain ⟨h_mid, h_out⟩ := h_env
    constructor
    · ext i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      rw [h_mid ⟨i, hi⟩]
    · ext i hi
      simp only [Vector.getElem_mapRange, circuit_norm]
      rw [h_out ⟨i, hi⟩]

end Xor3

/-! ## Constants H and K (`sha256/constants.circom`) -/

def constBits32Val (c : ℕ) : Vector (F p) 32 :=
  Vector.mapFinRange 32 fun i => (((c >>> i.val) &&& 1 : ℕ) : F p)

def constBits32 (c : ℕ) : Vector (Expression (F p)) 32 :=
  Vector.mapFinRange 32 fun i => Expression.const (((c >>> i.val) &&& 1 : ℕ) : F p)

omit [Fact (p > 2)] in
lemma allBool_constBits32Val (c : ℕ) : AllBool (constBits32Val (p := p) c) := by
  intro i hi
  simp only [constBits32Val, Vector.getElem_mapFinRange]
  rcases Nat.and_one_is_mod (c >>> i) ▸ Nat.mod_two_eq_zero_or_one (c >>> i) with h | h <;>
    simp [IsBool, h]

omit [Fact (p > 2)] in
lemma bitsVal_constBits32Val (c : ℕ) (hc : c < 2 ^ 32) :
    bitsVal (constBits32Val (p := p) c) = c := by
  have hall := allBool_constBits32Val (p := p) c
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsVal hall k]
  by_cases hk : k < 32
  · simp only [hk, ↓reduceDIte, constBits32Val, Vector.getElem_mapFinRange,
      Nat.and_one_is_mod, Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h | h <;> simp [h]
  · simp only [hk, ↓reduceDIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))

lemma h0_lt_two_pow_32 (x : Fin 8) : Specs.SHA256.H0[x] < 2 ^ 32 := by
  fin_cases x <;> decide

namespace ConstWord

def main (c : ℕ) (_ : Var unit (F p)) : Circuit (F p) (Var (fields 32) (F p)) := do
  let out <== constBits32 (p := p) c
  return out

def Spec (c : ℕ) (_ : unit (F p)) (output : fields 32 (F p)) : Prop :=
  AllBool output ∧ bitsVal output = c

@[reducible]
instance elaborated (c : ℕ) : ElaboratedCircuit (F p) unit (fields 32) (main (p := p) c) := by
  elaborate_circuit_with { localLength _ := 32 }

omit [Fact (p > 2)] in
theorem soundness (c : ℕ) (hc : c < 2 ^ 32) :
    Soundness (F p) (main (p := p) c) (fun _ => True) (Spec c) := by
  circuit_proof_start
  have h_eq : (Vector.mapRange 32 fun i => env.get (i₀ + i)) = constBits32Val c := by
    rw [h_holds]
    ext i hi
    simp [constBits32, constBits32Val, circuit_norm]
  rw [h_eq]
  exact ⟨allBool_constBits32Val c, bitsVal_constBits32Val c hc⟩

omit [Fact (p > 2)] in
theorem completeness (c : ℕ) :
    Completeness (F p) (main (p := p) c) (fun _ => True) := by
  circuit_proof_start
  ext i hi
  simp only [Vector.getElem_mapRange, circuit_norm]
  rw [h_env ⟨i, hi⟩]
  simp [constBits32, circuit_norm]

def circuit (c : ℕ) (hc : c < 2 ^ 32) : FormalCircuit (F p) unit (fields 32) where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  computableWitnesses := by computable_witnesses [constBits32]
  soundness := soundness c hc
  completeness := completeness c

end ConstWord

namespace H

@[reducible]
def circuit (x : Fin 8) : FormalCircuit (F p) unit (fields 32) :=
  ConstWord.circuit Specs.SHA256.H0[x] (h0_lt_two_pow_32 x)

end H

namespace K

@[reducible]
def circuit (x : Fin 64) : FormalCircuit (F p) unit (fields 32) :=
  ConstWord.circuit Specs.SHA256.K[x].toNat Specs.SHA256.K[x].toNat_lt

end K

/-! ## SmallSigma and BigSigma (`sha256/sigma.circom`) -/

namespace SmallSigma

def main (ra rb rc : ℕ) (inp : Vector (Expression (F p)) 32) :
    Circuit (F p) (Vector (Expression (F p)) 32) := do
  let rota ← RotR.circuit 32 ra inp
  let rotb ← RotR.circuit 32 rb inp
  let shrc ← ShR.circuit 32 rc inp
  Xor3.circuit 32 { a := rota, b := rotb, c := shrc }

def circuit (ra rb rc : ℕ) : FormalCircuit (F p) (fields 32) (fields 32) where
  main := main ra rb rc

  Assumptions input := AllBool input

  Spec input output :=
    AllBool output
    ∧ bitsVal output =
        rotRight32 (bitsVal input) ra ^^^ rotRight32 (bitsVal input) rb ^^^ (bitsVal input / 2 ^ rc)

  soundness := by
    circuit_proof_start [RotR.circuit, ShR.circuit, Xor3.circuit]
    obtain ⟨h_ra, h_rb, h_rc, h_xor⟩ := h_holds
    have h_rc' := h_rc h_assumptions
    have h_ra_bool : AllBool (input.rotate ra) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    have h_rb_bool : AllBool (input.rotate rb) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    rw [h_ra, h_rb] at h_xor
    obtain ⟨h_bool, h_val⟩ := h_xor ⟨h_ra_bool, h_rb_bool, h_rc'.1⟩
    exact ⟨h_bool, by rw [h_val, bitsVal_rotate32 h_assumptions ra, bitsVal_rotate32 h_assumptions rb, h_rc'.2]⟩

  completeness := by
    circuit_proof_start [RotR.circuit, ShR.circuit, Xor3.circuit]
    have h_ra_bool : AllBool (input.rotate ra) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    have h_rb_bool : AllBool (input.rotate rb) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    refine ⟨h_assumptions, ?_⟩
    obtain ⟨h_ra, h_rb, h_rc, _⟩ := h_env
    rw [h_ra, h_rb]
    exact ⟨h_ra_bool, h_rb_bool, (h_rc h_assumptions).1⟩

end SmallSigma

namespace BigSigma

def main (ra rb rc : ℕ) (inp : Vector (Expression (F p)) 32) :
    Circuit (F p) (Vector (Expression (F p)) 32) := do
  let rota ← RotR.circuit 32 ra inp
  let rotb ← RotR.circuit 32 rb inp
  let rotc ← RotR.circuit 32 rc inp
  Xor3.circuit 32 { a := rota, b := rotb, c := rotc }

def circuit (ra rb rc : ℕ) : FormalCircuit (F p) (fields 32) (fields 32) where
  main := main ra rb rc

  Assumptions input := AllBool input

  Spec input output :=
    AllBool output
    ∧ bitsVal output =
        rotRight32 (bitsVal input) ra ^^^ rotRight32 (bitsVal input) rb ^^^ rotRight32 (bitsVal input) rc

  soundness := by
    circuit_proof_start [RotR.circuit, Xor3.circuit]
    obtain ⟨h_ra, h_rb, h_rc, h_xor⟩ := h_holds
    have h_ra_bool : AllBool (input.rotate ra) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    have h_rb_bool : AllBool (input.rotate rb) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    have h_rc_bool : AllBool (input.rotate rc) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    rw [h_ra, h_rb, h_rc] at h_xor
    obtain ⟨h_bool, h_val⟩ := h_xor ⟨h_ra_bool, h_rb_bool, h_rc_bool⟩
    exact ⟨h_bool, by rw [h_val, bitsVal_rotate32 h_assumptions ra,
      bitsVal_rotate32 h_assumptions rb, bitsVal_rotate32 h_assumptions rc]⟩

  completeness := by
    circuit_proof_start [RotR.circuit, Xor3.circuit]
    have h_ra_bool : AllBool (input.rotate ra) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    have h_rb_bool : AllBool (input.rotate rb) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    have h_rc_bool : AllBool (input.rotate rc) := by
      intro i hi; rw [Vector.getElem_rotate]; exact h_assumptions _ (Nat.mod_lt _ (by decide))
    obtain ⟨h_ra, h_rb, h_rc, _⟩ := h_env
    rw [h_ra, h_rb, h_rc]
    exact ⟨h_ra_bool, h_rb_bool, h_rc_bool⟩

end BigSigma

/-! ## Modular 32-bit addition helper via BinSum -/

omit [Fact (p > 2)] in
lemma bitsVal_of_binSum_mod {ops : ℕ} (hp : 2 ^ nbits ((2 ^ 32 - 1) * ops) < p)
    {inputs : Vector (Vector (F p) 32) ops}
    (h_in : ∀ j k (hj : j < ops) (hk : k < 32), IsBool inputs[j][k])
    {out : Vector (F p) (nbits ((2 ^ 32 - 1) * ops))}
    (h_out : AllBool out)
    (h_sum : fieldFromBits out = Fin.foldl ops (fun acc (j : Fin ops) => acc + fieldFromBits inputs[j]) 0) :
    bitsVal out = ∑ j : Fin ops, bitsVal inputs[j] := by
  have h_out_lt : bitsVal out < p := lt_trans (bitsVal_lt h_out) hp
  have h_sum_lt : (∑ j : Fin ops, bitsVal inputs[j]) < p := by
    have h_each : ∀ j : Fin ops, bitsVal inputs[j] ≤ 2 ^ 32 - 1 := fun j =>
      Nat.le_sub_one_of_lt (bitsVal_lt (fun k hk => h_in j.val k j.isLt hk))
    have h_le : (∑ j : Fin ops, bitsVal inputs[j]) ≤ ops * (2 ^ 32 - 1) := by
      calc ∑ j : Fin ops, bitsVal inputs[j]
          ≤ ∑ _j : Fin ops, (2 ^ 32 - 1) := Finset.sum_le_sum (fun j _ => h_each j)
        _ = ops * (2 ^ 32 - 1) := by simp
    have h_log : ops * (2 ^ 32 - 1) < 2 ^ nbits ((2 ^ 32 - 1) * ops) := by
      simp only [nbits]
      rw [mul_comm]
      split_ifs with h
      · rw [h]; decide
      · exact Nat.lt_log2_self
    exact lt_trans (lt_of_le_of_lt h_le h_log) hp
  have h_cast : (bitsVal out : F p) = ((∑ j : Fin ops, bitsVal inputs[j] : ℕ) : F p) := by
    rw [show (bitsVal out : F p) = fieldFromBits out from rfl, h_sum, Fin.foldl_to_sum, Nat.cast_sum]
    rfl
  have := congrArg ZMod.val h_cast
  rwa [ZMod.val_natCast_of_lt h_out_lt, ZMod.val_natCast_of_lt h_sum_lt] at this

lemma nbits_32_2 : nbits ((2 ^ 32 - 1) * 2) = 33 := by
  unfold nbits
  simp only [show (2 ^ 32 - 1) * 2 ≠ 0 by norm_num, ↓reduceIte]
  have h : Nat.log2 ((2 ^ 32 - 1) * 2) = 32 := (Nat.log2_eq_iff (by norm_num)).mpr (by norm_num)
  omega

lemma nbits_32_4 : nbits ((2 ^ 32 - 1) * 4) = 34 := by
  unfold nbits
  simp only [show (2 ^ 32 - 1) * 4 ≠ 0 by norm_num, ↓reduceIte]
  have h : Nat.log2 ((2 ^ 32 - 1) * 4) = 33 := (Nat.log2_eq_iff (by norm_num)).mpr (by norm_num)
  omega

lemma nbits_32_5 : nbits ((2 ^ 32 - 1) * 5) = 35 := by
  unfold nbits
  simp only [show (2 ^ 32 - 1) * 5 ≠ 0 by norm_num, ↓reduceIte]
  have h : Nat.log2 ((2 ^ 32 - 1) * 5) = 34 := (Nat.log2_eq_iff (by norm_num)).mpr (by norm_num)
  omega

/-! ## SigmaPlus (`sha256/sigmaplus.circom`) -/

namespace SigmaPlus

structure Inputs (F : Type) where
  in2 : Vector F 32
  in7 : Vector F 32
  in15 : Vector F 32
  in16 : Vector F 32
deriving ProvableStruct

def main (hp : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var (fields 32) (F p)) := do
  let s1 ← SmallSigma.circuit 17 19 10 input.in2
  let s0 ← SmallSigma.circuit 7 18 3 input.in15
  let sum ← BinSum.circuit 32 4 hp #v[s1, input.in7, s0, input.in16]
  return Vector.mapFinRange 32 fun i => sum[i.val]'(Nat.lt_of_lt_of_le i.isLt (by rw [nbits_32_4]; omega))

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBool input.in2 ∧ AllBool input.in7 ∧ AllBool input.in15 ∧ AllBool input.in16

def Spec (input : Inputs (F p)) (output : Vector (F p) 32) : Prop :=
  AllBool output
  ∧ bitsVal output =
      add32 (add32 (Specs.SHA256.lowerSigma1 (bitsVal input.in2)) (bitsVal input.in7))
            (add32 (Specs.SHA256.lowerSigma0 (bitsVal input.in15)) (bitsVal input.in16))

@[reducible]
instance elaborated (hp : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    ElaboratedCircuit (F p) Inputs (fields 32) (main hp) := by
  elaborate_circuit_with { localLength _ := 354 } using by
    simp only [circuit_norm, nbits_32_4]

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    Soundness (F p) (main hp) Assumptions Spec := by
  circuit_proof_start [SmallSigma.circuit, BinSum.circuit]
  obtain ⟨h2, h7, h15, h16⟩ := h_assumptions
  obtain ⟨hs1, hs0, hsum⟩ := h_holds
  have hs1' := hs1 h2
  have hs0' := hs0 h15
  have h_bin_in : ∀ j k (hj : j < 4) (hk : k < 32),
      IsBool (#v[Vector.mapRange 32 fun i => env.get (i₀ + 32 + 32 + 32 + 32 + i),
        input_in7,
        Vector.mapRange 32 fun i => env.get (i₀ + 160 + 32 + 32 + 32 + 32 + i),
        input_in16])[j][k] := by
    intro j k hj hk
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact hs1'.1 k hk
    · exact h7 k hk
    · exact hs0'.1 k hk
    · exact h16 k hk
  obtain ⟨hsum_bool, hsum_eq⟩ := hsum h_bin_in
  have hsum_all : AllBool (Vector.mapRange (nbits ((2 ^ 32 - 1) * 4)) fun i => env.get (i₀ + 160 + 160 + i)) := by
    intro i hi
    simp only [Vector.getElem_mapRange]
    exact hsum_bool i hi
  have hall : AllBool (Vector.mapFinRange 32 fun i => env.get (i₀ + 160 + 160 + i.val)) := by
    intro i hi
    simp only [Vector.getElem_mapFinRange]
    exact hsum_bool i (Nat.lt_of_lt_of_le hi (by rw [nbits_32_4]; omega))
  refine ⟨hall, ?_⟩
  have htake := bitsVal_take32_of_fieldFromBits (show 32 ≤ nbits ((2 ^ 32 - 1) * 4) by rw [nbits_32_4]; omega) hsum_all
  have hbv := bitsVal_of_binSum_mod hp h_bin_in hsum_all hsum_eq
  simp only [Vector.getElem_mapRange] at htake
  rw [htake, hbv]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
    Fin.val_two, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, hs1'.2, hs0'.2]
  unfold add32 Specs.SHA256.lowerSigma1 Specs.SHA256.lowerSigma0
  simp only [Nat.add_mod_mod, Nat.mod_add_mod]
  ac_rfl

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    Completeness (F p) (main hp) Assumptions := by
  circuit_proof_start [SmallSigma.circuit]
  obtain ⟨h2, h7, h15, h16⟩ := h_assumptions
  obtain ⟨hs1, hs0, _⟩ := h_env
  refine ⟨h2, h15, ?_⟩
  simp only [BinSum.circuit, circuit_norm]
  intro j k hj hk
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact (hs1 h2).1 k hk
  · exact h7 k hk
  · exact (hs0 h15).1 k hk
  · exact h16 k hk

def circuit (hp : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) : FormalCircuit (F p) Inputs (fields 32) where
  main := main hp
  elaborated := elaborated hp
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp

end SigmaPlus

/-! ## T1 (`sha256/t1.circom`) -/

namespace T1

structure Inputs (F : Type) where
  h : Vector F 32
  e : Vector F 32
  f : Vector F 32
  g : Vector F 32
  k : Vector F 32
  w : Vector F 32
deriving ProvableStruct

def main (hp : 2 ^ nbits ((2 ^ 32 - 1) * 5) < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var (fields 32) (F p)) := do
  let ch ← Ch_t.circuit 32 { a := input.e, b := input.f, c := input.g }
  let bigsigma1 ← BigSigma.circuit 6 11 25 input.e
  let sum ← BinSum.circuit 32 5 hp #v[input.h, bigsigma1, ch, input.k, input.w]
  return Vector.mapFinRange 32 fun i => sum[i.val]'(Nat.lt_of_lt_of_le i.isLt (by rw [nbits_32_5]; omega))

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBool input.h ∧ AllBool input.e ∧ AllBool input.f ∧ AllBool input.g
  ∧ AllBool input.k ∧ AllBool input.w

def Spec (input : Inputs (F p)) (output : Vector (F p) 32) : Prop :=
  AllBool output
  ∧ bitsVal output =
      add32 (add32 (add32 (add32 (bitsVal input.h) (Specs.SHA256.upperSigma1 (bitsVal input.e)))
        (Specs.SHA256.Ch (bitsVal input.e) (bitsVal input.f) (bitsVal input.g)))
        (bitsVal input.k)) (bitsVal input.w)

@[reducible]
instance elaborated (hp : 2 ^ nbits ((2 ^ 32 - 1) * 5) < p) :
    ElaboratedCircuit (F p) Inputs (fields 32) (main hp) := by
  elaborate_circuit_with { localLength _ := 227 } using by
    simp only [circuit_norm, nbits_32_5]

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 5) < p) :
    Soundness (F p) (main hp) Assumptions Spec := by
  circuit_proof_start [Ch_t.circuit, BigSigma.circuit, BinSum.circuit]
  obtain ⟨hh, he, hf, hg, hk, hw⟩ := h_assumptions
  obtain ⟨hch, hbs, hsum⟩ := h_holds
  have hch' := hch ⟨he, hf, hg⟩
  have hbs' := hbs he
  have h_bin_in : ∀ j k (hj : j < 5) (hk' : k < 32),
      IsBool (#v[input_h,
        Vector.mapRange 32 fun i => env.get (i₀ + 32 + 32 + 32 + 32 + 32 + i),
        Vector.mapRange 32 fun i => env.get (i₀ + i),
        input_k, input_w])[j][k] := by
    intro j k hj hk'
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hh k hk'
    · exact hbs'.1 k hk'
    · exact hch'.1 k hk'
    · exact hk k hk'
    · exact hw k hk'
  obtain ⟨hsum_bool, hsum_eq⟩ := hsum h_bin_in
  have hsum_all : AllBool (Vector.mapRange (nbits ((2 ^ 32 - 1) * 5)) fun i => env.get (i₀ + 32 + 160 + i)) := by
    intro i hi
    simp only [Vector.getElem_mapRange]
    exact hsum_bool i hi
  have hall : AllBool (Vector.mapFinRange 32 fun i => env.get (i₀ + 32 + 160 + i.val)) := by
    intro i hi
    simp only [Vector.getElem_mapFinRange]
    exact hsum_bool i (Nat.lt_of_lt_of_le hi (by rw [nbits_32_5]; omega))
  refine ⟨hall, ?_⟩
  have htake := bitsVal_take32_of_fieldFromBits (show 32 ≤ nbits ((2 ^ 32 - 1) * 5) by rw [nbits_32_5]; omega) hsum_all
  have hbv := bitsVal_of_binSum_mod hp h_bin_in hsum_all hsum_eq
  simp only [Vector.getElem_mapRange] at htake
  rw [htake, hbv]
  simp only [Fin.sum_univ_five, Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
    Fin.val_two, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, hbs'.2, hch'.2]
  unfold add32 Specs.SHA256.upperSigma1 Specs.SHA256.Ch Specs.SHA256.not32
  simp only [Nat.mod_add_mod]
  rfl

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 5) < p) :
    Completeness (F p) (main hp) Assumptions := by
  circuit_proof_start [Ch_t.circuit, BigSigma.circuit]
  obtain ⟨hh, he, hf, hg, hk, hw⟩ := h_assumptions
  obtain ⟨hch, hbs, _⟩ := h_env
  refine ⟨⟨he, hf, hg⟩, he, ?_⟩
  simp only [BinSum.circuit, circuit_norm]
  intro j k hj hk'
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
  · exact hh k hk'
  · exact (hbs he).1 k hk'
  · exact (hch ⟨he, hf, hg⟩).1 k hk'
  · exact hk k hk'
  · exact hw k hk'

def circuit (hp : 2 ^ nbits ((2 ^ 32 - 1) * 5) < p) : FormalCircuit (F p) Inputs (fields 32) where
  main := main hp
  elaborated := elaborated hp
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp

end T1

/-! ## T2 (`sha256/t2.circom`) -/

namespace T2

structure Inputs (F : Type) where
  a : Vector F 32
  b : Vector F 32
  c : Vector F 32
deriving ProvableStruct

def main (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var (fields 32) (F p)) := do
  let bigsigma0 ← BigSigma.circuit 2 13 22 input.a
  let maj ← Maj_t.circuit 32 { a := input.a, b := input.b, c := input.c }
  let sum ← BinSum.circuit 32 2 hp #v[bigsigma0, maj]
  return Vector.mapFinRange 32 fun i => sum[i.val]'(Nat.lt_of_lt_of_le i.isLt (by rw [nbits_32_2]; omega))

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBool input.a ∧ AllBool input.b ∧ AllBool input.c

def Spec (input : Inputs (F p)) (output : Vector (F p) 32) : Prop :=
  AllBool output
  ∧ bitsVal output =
      add32 (Specs.SHA256.upperSigma0 (bitsVal input.a))
            (Specs.SHA256.Maj (bitsVal input.a) (bitsVal input.b) (bitsVal input.c))

@[reducible]
instance elaborated (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) :
    ElaboratedCircuit (F p) Inputs (fields 32) (main hp) := by
  elaborate_circuit_with { localLength _ := 257 } using by
    simp only [circuit_norm, nbits_32_2]

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) :
    Soundness (F p) (main hp) Assumptions Spec := by
  circuit_proof_start [BigSigma.circuit, Maj_t.circuit, BinSum.circuit]
  obtain ⟨ha, hb, hc⟩ := h_assumptions
  obtain ⟨hbs, hmaj, hsum⟩ := h_holds
  have hbs' := hbs ha
  have hmaj' := hmaj ⟨ha, hb, hc⟩
  have h_bin_in : ∀ j k (hj : j < 2) (hk' : k < 32),
      IsBool (#v[Vector.mapRange 32 fun i => env.get (i₀ + 32 + 32 + 32 + 32 + i),
        Vector.mapRange 32 fun i => env.get (i₀ + 160 + 32 + i)])[j][k] := by
    intro j k hj hk'
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hbs'.1 k hk'
    · exact hmaj'.1 k hk'
  obtain ⟨hsum_bool, hsum_eq⟩ := hsum h_bin_in
  have hsum_all : AllBool (Vector.mapRange (nbits ((2 ^ 32 - 1) * 2)) fun i => env.get (i₀ + 160 + 64 + i)) := by
    intro i hi
    simp only [Vector.getElem_mapRange]
    exact hsum_bool i hi
  have hall : AllBool (Vector.mapFinRange 32 fun i => env.get (i₀ + 160 + 64 + i.val)) := by
    intro i hi
    simp only [Vector.getElem_mapFinRange]
    exact hsum_bool i (Nat.lt_of_lt_of_le hi (by rw [nbits_32_2]; omega))
  refine ⟨hall, ?_⟩
  have htake := bitsVal_take32_of_fieldFromBits (show 32 ≤ nbits ((2 ^ 32 - 1) * 2) by rw [nbits_32_2]; omega) hsum_all
  have hbv := bitsVal_of_binSum_mod hp h_bin_in hsum_all hsum_eq
  simp only [Vector.getElem_mapRange] at htake
  rw [htake, hbv]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    hbs'.2, hmaj'.2]
  rfl

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) :
    Completeness (F p) (main hp) Assumptions := by
  circuit_proof_start [BigSigma.circuit, Maj_t.circuit]
  obtain ⟨ha, hb, hc⟩ := h_assumptions
  obtain ⟨hbs, hmaj, _⟩ := h_env
  refine ⟨ha, ⟨ha, hb, hc⟩, ?_⟩
  simp only [BinSum.circuit, circuit_norm]
  intro j k hj hk'
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact (hbs ha).1 k hk'
  · exact (hmaj ⟨ha, hb, hc⟩).1 k hk'

def circuit (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) : FormalCircuit (F p) Inputs (fields 32) where
  main := main hp
  elaborated := elaborated hp
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp

end T2

end Sha256
end Circomlib
