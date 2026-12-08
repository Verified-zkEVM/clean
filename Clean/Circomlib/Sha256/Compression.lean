module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Utils.Bitwise
public import Clean.Utils.Fin
public import Clean.Gadgets.Boolean
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.BinSum
public import Clean.Circomlib.Sha256.Primitives
public import Clean.Specs.SHA256

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/sha256/
  - sha256compression.circom
  - sha256.circom
  - sha256_2.circom
-/

namespace Circomlib
open Utils.Bits

namespace Sha256

variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

/-! ## Word-packing helpers and bit-level SHA-256 specification -/

abbrev StateWords := ProvableVector (fields 32) 8
abbrev BlockWords := ProvableVector (fields 32) 16
abbrev ScheduleWords := ProvableVector (fields 32) 64

def AllBoolWords {n : ℕ} (w : Vector (Vector (F p) 32) n) : Prop :=
  ∀ i : Fin n, AllBool w[i]

def wordsToNat {n : ℕ} (w : Vector (Vector (F p) 32) n) : Vector ℕ n :=
  w.map bitsVal

def unpackWordsLE {α : Type} (n : ℕ) (v : Vector α (n * 32)) : Vector (Vector α 32) n :=
  Vector.mapFinRange n fun i =>
    Vector.mapFinRange 32 fun k => v[i.val * 32 + k.val]'(by omega)

def unpackWordsBE {α : Type} (n : ℕ) (v : Vector α (n * 32)) : Vector (Vector α 32) n :=
  Vector.mapFinRange n fun i =>
    Vector.mapFinRange 32 fun k => v[i.val * 32 + 31 - k.val]'(by omega)

def packWordsBE {α : Type} (n : ℕ) (w : Vector (Vector α 32) n) : Vector α (n * 32) :=
  Vector.mapFinRange (n * 32) fun j =>
    (w[j.val / 32]'(by omega))[31 - j.val % 32]'(by omega)

def packWordsLE {α : Type} (n : ℕ) (w : Vector (Vector α 32) n) : Vector α (n * 32) :=
  Vector.mapFinRange (n * 32) fun j =>
    (w[j.val / 32]'(by omega))[j.val % 32]'(by omega)

def reverseWords32 {α : Type} (n : ℕ) (v : Vector α (n * 32)) : Vector α (n * 32) :=
  Vector.mapFinRange (n * 32) fun j =>
    v[(j.val / 32) * 32 + (31 - j.val % 32)]'(by omega)

/-- Number of 512-bit SHA-256 blocks for an `nBits`-bit message (FIPS 180-4). -/
def numBlocks (nBits : ℕ) : ℕ :=
  ((nBits + 64) / 512) + 1

/-- FIPS 180-4 bit-level padding into `numBlocks nBits` 512-bit blocks of 16 32-bit words. -/
def padBits (nBits : ℕ) (bits : Vector ℕ nBits) : Vector (Vector ℕ 16) (numBlocks nBits) :=
  let nBlocks := numBlocks nBits
  let totalBits := nBlocks * 512
  let padded : Vector ℕ totalBits := Vector.mapFinRange totalBits fun k =>
    if h : k.val < nBits then bits[k.val]'h
    else if k.val = nBits then 1
    else if k.val < totalBits - 64 then 0
    else (nBits >>> (totalBits - 1 - k.val)) &&& 1
  Vector.mapFinRange nBlocks fun b =>
    Vector.mapFinRange 16 fun w =>
      fromBits (Vector.mapFinRange 32 fun k =>
        padded[b.val * 512 + w.val * 32 + 31 - k.val]'(by omega))

/-- Bit-level SHA-256 specification over arbitrary-length bit vectors (matches `sha256.circom`). -/
def sha256Bits (nBits : ℕ) (bits : Vector ℕ nBits) : Vector ℕ 8 :=
  Fin.foldl (numBlocks nBits)
    (fun state i => Specs.SHA256.compressBlock state (padBits nBits bits)[i])
    Specs.SHA256.H0

/-- Interpret 8 big-endian 32-bit SHA-256 digest words as a 256-bit natural number. -/
def digestWordsToNat (words : Vector ℕ 8) : ℕ :=
  ∑ i : Fin 8, words[i] * 2 ^ (32 * (7 - i.val))

lemma hp2_of_hp35 {q : ℕ} (hp : 2 ^ 35 < q) : 2 ^ nbits ((2 ^ 32 - 1) * 2) < q := by
  rw [nbits_32_2]; exact lt_of_le_of_lt (by norm_num) hp

lemma hp4_of_hp35 {q : ℕ} (hp : 2 ^ 35 < q) : 2 ^ nbits ((2 ^ 32 - 1) * 4) < q := by
  rw [nbits_32_4]; exact lt_of_le_of_lt (by norm_num) hp

lemma hp5_of_hp35 {q : ℕ} (hp : 2 ^ 35 < q) : 2 ^ nbits ((2 ^ 32 - 1) * 5) < q := by
  rw [nbits_32_5]; exact hp

omit [Fact (p > 2)] in
lemma allBoolWords_unpackWordsLE {n : ℕ} {v : Vector (F p) (n * 32)} (hv : AllBool v) :
    AllBoolWords (unpackWordsLE n v) := by
  intro i k hk
  simp only [unpackWordsLE, Vector.getElem_mapFinRange, Fin.getElem_fin]
  exact hv _ (by have := i.isLt; omega)

omit [Fact (p > 2)] in
lemma allBoolWords_unpackWordsBE {n : ℕ} {v : Vector (F p) (n * 32)} (hv : AllBool v) :
    AllBoolWords (unpackWordsBE n v) := by
  intro i k hk
  simp only [unpackWordsBE, Vector.getElem_mapFinRange, Fin.getElem_fin]
  exact hv _ (by have := i.isLt; omega)

omit [Fact (p > 2)] in
lemma allBool_packWordsBE {n : ℕ} {w : Vector (Vector (F p) 32) n} (hw : AllBoolWords w) :
    AllBool (packWordsBE n w) := by
  intro j hj
  simp only [packWordsBE, Vector.getElem_mapFinRange]
  exact hw ⟨j / 32, by omega⟩ (31 - j % 32) (by omega)

omit [Fact (p > 2)] in
lemma allBool_packWordsLE {n : ℕ} {w : Vector (Vector (F p) 32) n} (hw : AllBoolWords w) :
    AllBool (packWordsLE n w) := by
  intro j hj
  simp only [packWordsLE, Vector.getElem_mapFinRange]
  exact hw ⟨j / 32, by omega⟩ (j % 32) (by omega)

lemma unpackWordsBE_packWordsBE {α : Type} {n : ℕ} (w : Vector (Vector α 32) n) :
    unpackWordsBE n (packWordsBE n w) = w := by
  ext i hi k hk
  simp only [unpackWordsBE, packWordsBE, Vector.getElem_mapFinRange]
  have hdiv : (i * 32 + 31 - k) / 32 = i := by omega
  have hmod : 31 - (i * 32 + 31 - k) % 32 = k := by omega
  simp only [hdiv, hmod]

lemma unpackWordsLE_packWordsLE {α : Type} {n : ℕ} (w : Vector (Vector α 32) n) :
    unpackWordsLE n (packWordsLE n w) = w := by
  ext i hi k hk
  simp only [unpackWordsLE, packWordsLE, Vector.getElem_mapFinRange]
  have hdiv : (i * 32 + k) / 32 = i := by omega
  have hmod : (i * 32 + k) % 32 = k := by omega
  simp only [hdiv, hmod]

lemma unpackWordsLE_reverseWords32 {α : Type} {n : ℕ} (v : Vector α (n * 32)) :
    unpackWordsLE n (reverseWords32 n v) = unpackWordsBE n v := by
  ext i hi k hk
  simp only [unpackWordsLE, reverseWords32, unpackWordsBE, Vector.getElem_mapFinRange]
  have hdiv : (i * 32 + k) / 32 = i := by omega
  have hmod : (i * 32 + k) % 32 = k := by omega
  have hidx : i * 32 + (31 - k) = i * 32 + 31 - k := by omega
  simp only [hdiv, hmod, hidx]

omit [Fact (p > 2)] in
lemma eval_unpackWordsLE {n : ℕ} (env : Environment (F p))
    (v : fields (n * 32) (Expression (F p))) :
    Eval.eval (Var := ProvableVector (fields 32) n (Expression (F p))) env (unpackWordsLE n v) =
      unpackWordsLE n (Eval.eval env v) := by
  rw [eval_vector (α := fields 32), eval_fields]
  apply Vector.ext; intro i hi
  simp only [unpackWordsLE, Vector.getElem_map, Vector.getElem_mapFinRange, eval_fields]
  apply Vector.ext; intro k hk
  simp only [Vector.getElem_map, Vector.getElem_mapFinRange]

omit [Fact (p > 2)] in
lemma eval_unpackWordsBE {n : ℕ} (env : Environment (F p))
    (v : fields (n * 32) (Expression (F p))) :
    Eval.eval (Var := ProvableVector (fields 32) n (Expression (F p))) env (unpackWordsBE n v) =
      unpackWordsBE n (Eval.eval env v) := by
  rw [eval_vector (α := fields 32), eval_fields]
  apply Vector.ext; intro i hi
  simp only [unpackWordsBE, Vector.getElem_map, Vector.getElem_mapFinRange, eval_fields]
  apply Vector.ext; intro k hk
  simp only [Vector.getElem_map, Vector.getElem_mapFinRange]

omit [Fact (p > 2)] in
lemma eval_packWordsBE {n : ℕ} (env : Environment (F p))
    (w : ProvableVector (fields 32) n (Expression (F p))) :
    eval env (packWordsBE n w : fields (n * 32) (Expression (F p))) =
      packWordsBE n (eval env w) := by
  rw [eval_fields, eval_vector (α := fields 32)]
  apply Vector.ext; intro j hj
  simp only [packWordsBE, Vector.getElem_map, Vector.getElem_mapFinRange, eval_fields]

omit [Fact (p > 2)] in
lemma eval_packWordsLE {n : ℕ} (env : Environment (F p))
    (w : ProvableVector (fields 32) n (Expression (F p))) :
    eval env (packWordsLE n w : fields (n * 32) (Expression (F p))) =
      packWordsLE n (eval env w) := by
  rw [eval_fields, eval_vector (α := fields 32)]
  apply Vector.ext; intro j hj
  simp only [packWordsLE, Vector.getElem_map, Vector.getElem_mapFinRange, eval_fields]

omit [Fact (p > 2)] in
lemma eval_reverseWords32 {n : ℕ} (env : Environment (F p))
    (v : Vector (Expression (F p)) (n * 32)) :
    eval (Var := Var (fields (n * 32)) (F p)) env (reverseWords32 n v) =
      reverseWords32 n (eval (Var := Var (fields (n * 32)) (F p)) env v) := by
  apply Vector.ext; intro j hj
  simp [reverseWords32, circuit_norm]

/-! ## Add32Mod (2-input modular 32-bit adder via `BinSum(32, 2)`) -/

namespace Add32Mod

structure Inputs (F : Type) where
  a : Vector F 32
  b : Vector F 32
deriving ProvableStruct

def main (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var (fields 32) (F p)) := do
  let sum ← BinSum.circuit 32 2 hp #v[input.a, input.b]
  return Vector.mapFinRange 32 fun i => sum[i.val]'(Nat.lt_of_lt_of_le i.isLt (by rw [nbits_32_2]; omega))

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBool input.a ∧ AllBool input.b

def Spec (input : Inputs (F p)) (output : fields 32 (F p)) : Prop :=
  AllBool output ∧ bitsVal output = add32 (bitsVal input.a) (bitsVal input.b)

@[reducible]
instance elaborated (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) :
    ElaboratedCircuit (F p) Inputs (fields 32) (main hp) := by
  elaborate_circuit_with {
    localLength _ := 33
    output _ i₀ := Vector.mapFinRange 32 fun i => var { index := i₀ + i.val }
  } using by
    simp only [circuit_norm, nbits_32_2]

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) :
    Soundness (F p) (main hp) Assumptions Spec := by
  circuit_proof_start [BinSum.circuit]
  obtain ⟨ha, hb⟩ := h_assumptions
  have h_bin_in : ∀ j k (hj : j < 2) (hk : k < 32), IsBool (#v[input_a, input_b])[j][k] := by
    intro j k hj hk
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact ha k hk
    · exact hb k hk
  obtain ⟨hsum_bool, hsum_eq⟩ := h_holds h_bin_in
  have hsum_all : AllBool (Vector.mapRange (nbits ((2 ^ 32 - 1) * 2)) fun i => env.get (i₀ + i)) := by
    intro i hi
    simp only [Vector.getElem_mapRange]
    exact hsum_bool i hi
  have hall : AllBool (Vector.mapFinRange 32 fun i => env.get (i₀ + i.val)) := by
    intro i hi
    simp only [Vector.getElem_mapFinRange]
    exact hsum_bool i (Nat.lt_of_lt_of_le hi (by rw [nbits_32_2]; omega))
  refine ⟨hall, ?_⟩
  have htake := bitsVal_take32_of_fieldFromBits (show 32 ≤ nbits ((2 ^ 32 - 1) * 2) by rw [nbits_32_2]; omega) hsum_all
  have hbv := bitsVal_of_binSum_mod hp h_bin_in hsum_all hsum_eq
  simp only [Vector.getElem_mapRange] at htake
  rw [htake, hbv]
  simp only [Fin.sum_univ_two, Fin.isValue, Fin.getElem_fin, Fin.val_zero, Fin.val_one,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rfl

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) :
    Completeness (F p) (main hp) Assumptions := by
  circuit_proof_start
  obtain ⟨ha, hb⟩ := h_assumptions
  simp only [BinSum.circuit, circuit_norm]
  intro j k hj hk
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact ha k hk
  · exact hb k hk

def circuit (hp : 2 ^ nbits ((2 ^ 32 - 1) * 2) < p) : FormalCircuit (F p) Inputs (fields 32) where
  main := main hp
  elaborated := elaborated hp
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp

end Add32Mod

/-! ## MessageSchedule (48 iterations of `SigmaPlus`) -/

namespace MessageSchedule

def step (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p)
    (w : ScheduleWords (Expression (F p))) (i : Fin 48) :
    Circuit (F p) (ScheduleWords (Expression (F p))) := do
  let j := i.val + 16
  let wj ← SigmaPlus.circuit hp4 {
    in2 := w.get ⟨j - 2, by omega⟩
    in7 := w.get ⟨j - 7, by omega⟩
    in15 := w.get ⟨j - 15, by omega⟩
    in16 := w.get ⟨j - 16, by omega⟩
  }
  return w.set (⟨j, by omega⟩ : Fin 64) wj

@[implicit_reducible]
def stepConstantLength (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    Circuit.ConstantLength (fun (x : ScheduleWords (Expression (F p)) × Fin 48) => step hp4 x.1 x.2) where
  localLength := 354
  localLength_eq _ _ := by
    simp only [step, circuit_norm, SigmaPlus.circuit]

def main (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) (block : Var BlockWords (F p)) :
    Circuit (F p) (Var ScheduleWords (F p)) := do
  let zero32 : Vector (Expression (F p)) 32 := Vector.replicate 32 (0 : Expression (F p))
  let init : ScheduleWords (Expression (F p)) := block.append (Vector.replicate 48 zero32)
  Circuit.foldlRangeDynamic 48 init (fun w i => step hp4 w i) (stepConstantLength hp4)

def varSchedule (i₀ : ℕ) (block : BlockWords (Expression (F p))) :
    ℕ → ScheduleWords (Expression (F p))
  | 0 => block.append (Vector.replicate 48 (Vector.replicate 32 (0 : Expression (F p))))
  | k + 1 =>
    if h : k < 48 then
      (varSchedule i₀ block k).set (k + 16)
        (Vector.mapFinRange 32 fun j => var { index := i₀ + k * 354 + 160 + 160 + j.val }) (by omega)
    else
      varSchedule i₀ block k

private def valSchedule (block : Vector ℕ 16) : ℕ → Vector ℕ 64
  | 0 => Vector.mapFinRange 64 fun i => if h : i.val < 16 then block.get ⟨i.val, h⟩ else 0
  | k + 1 =>
    if h : k < 48 then
      let prev := valSchedule block k
      let wj := add32 (add32 (Specs.SHA256.lowerSigma1 prev[k + 16 - 2]) prev[k + 16 - 7])
                      (add32 (Specs.SHA256.lowerSigma0 prev[k + 16 - 15]) prev[k + 16 - 16])
      prev.set (k + 16) wj (by omega)
    else
      valSchedule block k

private lemma messageSchedule_eq_valSchedule (block : Vector ℕ 16) :
    Specs.SHA256.messageSchedule block = valSchedule block 48 := by
  simp only [Specs.SHA256.messageSchedule]
  set init : Vector ℕ 64 :=
    Vector.mapFinRange 64 fun i => if h : i.val < 16 then block.get ⟨i.val, h⟩ else 0
  set body : Vector ℕ 64 → ℕ → Vector ℕ 64 := fun w n =>
    if h : n < 48 then
      let wj := add32 (add32 (Specs.SHA256.lowerSigma1 (w[n + 16 - 2]'(by omega)))
                             (w[n + 16 - 7]'(by omega)))
                      (add32 (Specs.SHA256.lowerSigma0 (w[n + 16 - 15]'(by omega)))
                             (w[n + 16 - 16]'(by omega)))
      w.set (n + 16) wj (by omega)
    else w with hbody_def
  have hspec : Fin.foldl 48 (fun w (i : Fin 48) =>
      w.set (i.val + 16)
        (add32 (add32 (Specs.SHA256.lowerSigma1 w[i.val + 16 - 2]) w[i.val + 16 - 7])
               (add32 (Specs.SHA256.lowerSigma0 w[i.val + 16 - 15]) w[i.val + 16 - 16]))
        (by have := i.isLt; omega)) init =
      Fin.foldl 48 (fun w (i : Fin 48) => body w i.val) init := by
    congr 1; funext w i
    simp only [hbody_def, dite_eq_left i.isLt]
  rw [hspec]
  suffices h : ∀ k (hk : k ≤ 48),
      Fin.foldl k (fun w (i : Fin k) => body w i.val) init = valSchedule block k from
    h 48 (le_refl 48)
  intro k hk
  induction k with
  | zero => simp [valSchedule, Fin.foldl_zero, init]
  | succ k ih =>
    rw [Fin.foldl_succ_last, valSchedule]
    specialize ih (by omega)
    rw [show (fun w (i : Fin k) => body w i.castSucc.val) = (fun w (i : Fin k) => body w i.val) from rfl, ih]
    simp only [Fin.val_last, hbody_def, dite_eq_left (show k < 48 from by omega)]

omit [Fact (p > 2)] in
private lemma step_output (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p)
    (w : ScheduleWords (Expression (F p))) (i : Fin 48) (n : ℕ) :
    (step hp4 w i).output n =
      w.set (i.val + 16)
        (Vector.mapFinRange 32 fun j => var { index := n + 160 + 160 + j.val }) (by omega) := by
  simp only [step, circuit_norm, SigmaPlus.circuit]

omit [Fact (p > 2)] in
private lemma step_localLength (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p)
    (w : ScheduleWords (Expression (F p))) (i : Fin 48) :
    (step hp4 w i).localLength = 354 :=
  (stepConstantLength hp4).localLength_eq (w, i) 0

omit [Fact (p > 2)] in
private lemma foldlAcc_eq_varSchedule (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p)
    (i₀ : ℕ) (block : BlockWords (Expression (F p))) (k : ℕ) (hk : k < 48) :
    Circuit.FoldlM.foldlAcc i₀ (Vector.finRange 48)
      (fun w (i : Fin 48) => step hp4 w i)
      (block.append (Vector.replicate 48 (Vector.replicate 32 (0 : Expression (F p)))))
      ⟨k, hk⟩ =
    varSchedule i₀ block k := by
  simp only [Circuit.FoldlM.foldlAcc, Vector.getElem_finRange]
  induction k with
  | zero => simp [varSchedule, Fin.foldl_zero]
  | succ k ih =>
    have hk' : k < 48 := by omega
    specialize ih hk'
    rw [Fin.foldl_succ_last, varSchedule, dite_eq_left hk']
    rw [show Fin.foldl k (fun acc (i : Fin k) =>
          (step hp4 acc ⟨i.castSucc.val, by omega⟩).output
            (i₀ + i.castSucc.val * (step hp4 acc ⟨i.castSucc.val, by omega⟩).localLength)) _ =
        Fin.foldl k (fun acc (i : Fin k) =>
          (step hp4 acc ⟨i.val, by omega⟩).output
            (i₀ + i.val * (step hp4 acc ⟨i.val, by omega⟩).localLength)) _ from rfl, ih]
    simp only [Fin.val_last]
    rw [step_output, step_localLength]

omit [Fact (p > 2)] in
private lemma finFoldl_eq_varSchedule_48 (i₀ : ℕ) (block : BlockWords (Expression (F p))) :
    Fin.foldl 48
      (fun (acc : ScheduleWords (Expression (F p))) (i : Fin 48) =>
        acc.set (i.val + 16)
          (Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 354 + 160 + 160 + j.val })
          (by omega))
      (block.append (Vector.replicate 48 (Vector.replicate 32 (0 : Expression (F p))))) =
    varSchedule i₀ block 48 := by
  suffices h : ∀ k (hk : k ≤ 48),
      Fin.foldl k
        (fun (acc : ScheduleWords (Expression (F p))) (i : Fin k) =>
          acc.set (i.val + 16)
            (Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 354 + 160 + 160 + j.val })
            (by omega))
        (block.append (Vector.replicate 48 (Vector.replicate 32 (0 : Expression (F p))))) =
      varSchedule i₀ block k from h 48 (le_refl 48)
  intro k hk
  induction k with
  | zero => simp [varSchedule, Fin.foldl_zero]
  | succ k ih =>
    have hk' : k < 48 := by omega
    specialize ih (by omega)
    rw [Fin.foldl_succ_last, varSchedule, dite_eq_left hk']
    rw [show Fin.foldl k (fun (acc : ScheduleWords (Expression (F p))) (i : Fin k) =>
          acc.set (i.castSucc.val + 16)
            (Vector.mapFinRange 32 fun j => var { index := i₀ + i.castSucc.val * 354 + 160 + 160 + j.val })
            (by omega)) _ =
        Fin.foldl k (fun (acc : ScheduleWords (Expression (F p))) (i : Fin k) =>
          acc.set (i.val + 16)
            (Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 354 + 160 + 160 + j.val })
            (by omega)) _ from rfl, ih]
    simp [Fin.val_last]

def finalScheduleVar (i₀ : ℕ) (block : BlockWords (Expression (F p))) :
    ScheduleWords (Expression (F p)) :=
  Vector.mapFinRange 64 fun k =>
    if hk : k.val < 16 then block[k.val]'hk
    else Vector.mapFinRange 32 fun j => var { index := i₀ + (k.val - 16) * 354 + 160 + 160 + j.val }

omit [Fact (p > 2)] in
private lemma varSchedule_48_eq_finalScheduleVar (i₀ : ℕ) (block : BlockWords (Expression (F p))) :
    varSchedule i₀ block 48 = finalScheduleVar i₀ block := by
  have h : ∀ (k : ℕ) (hk : k ≤ 48) (j : ℕ) (hj : j < 16 + k),
      (varSchedule i₀ block k)[j]'(by omega) =
        if h16 : j < 16 then block[j]'h16
        else Vector.mapFinRange 32 fun t => var { index := i₀ + (j - 16) * 354 + 160 + 160 + t.val } := by
    intro k hk
    induction k with
    | zero =>
      intro j hj
      simp only [varSchedule, hj, ↓reduceDIte]
      exact Vector.getElem_append_left hj
    | succ k ih =>
      intro j hj
      have hk_lt : k < 48 := by omega
      simp only [varSchedule, dite_eq_left hk_lt]
      by_cases hjk : j = k + 16
      · subst hjk
        simp only [Vector.getElem_set_self, show ¬(k + 16 < 16) by omega, ↓reduceDIte,
          show k + 16 - 16 = k by omega]
      · rw [Vector.getElem_set_ne (by omega) (by omega) (Ne.symm hjk)]
        exact ih (by omega) j (by omega)
  apply Vector.ext; intro j hj
  rw [h 48 (le_refl 48) j (by omega)]
  simp only [finalScheduleVar, Vector.getElem_mapFinRange]

def Assumptions (block : BlockWords (F p)) : Prop :=
  AllBoolWords block

def Spec (block : BlockWords (F p)) (sched : ScheduleWords (F p)) : Prop :=
  AllBoolWords sched ∧ wordsToNat sched = Specs.SHA256.messageSchedule (wordsToNat block)

@[reducible]
instance elaborated (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    ElaboratedCircuit (F p) BlockWords ScheduleWords (main hp4) := by
  elaborate_circuit_with {
    output input i₀ := finalScheduleVar i₀ input
  } using by
    simp only [circuit_norm]
    intro input i₀
    rw [finFoldl_eq_varSchedule_48, varSchedule_48_eq_finalScheduleVar]

omit [Fact (p > 2)] in
theorem soundness (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    Soundness (F p) (main hp4) Assumptions Spec := by
  circuit_proof_start
  rw [messageSchedule_eq_valSchedule]
  have h_inv : ∀ (k : ℕ) (_ : k ≤ 48),
      (∀ (j : ℕ) (hj : j < 16 + k),
        AllBool (eval env ((varSchedule i₀ input_var k)[j]'(by omega))) ∧
        bitsVal (eval env ((varSchedule i₀ input_var k)[j]'(by omega))) =
          (valSchedule (wordsToNat input) k)[j]'(by omega)) := by
    intro k hk
    induction k with
    | zero =>
      intro j hj
      simp only [varSchedule, valSchedule, Vector.getElem_mapFinRange, hj, ↓reduceDIte, Vector.get_eq_getElem]
      have h_app : (input_var.append (Vector.replicate 48 (Vector.replicate 32 (0 : Expression (F p)))))[j]'(by omega) =
          input_var[j]'hj := Vector.getElem_append_left hj
      rw [h_app]
      have h_ev : eval env (input_var[j]'hj) = input[j]'hj := by
        rw [← h_input]; exact getElem_eval_vector env input_var j hj
      rw [h_ev]
      exact ⟨h_assumptions ⟨j, hj⟩, by simp [wordsToNat]⟩
    | succ k ih =>
      have hk_lt : k < 48 := by omega
      have hih := ih (by omega)
      specialize h_holds ⟨k, hk_lt⟩
      rw [foldlAcc_eq_varSchedule hp4 i₀ input_var k hk_lt] at h_holds
      simp only [step, circuit_norm, SigmaPlus.circuit, SigmaPlus.Assumptions, SigmaPlus.Spec,
        Vector.get_eq_getElem] at h_holds
      have h2 := hih (k + 16 - 2) (by omega)
      have h7 := hih (k + 16 - 7) (by omega)
      have h15 := hih (k + 16 - 15) (by omega)
      have h16 := hih (k + 16 - 16) (by omega)
      have hsp := h_holds ⟨h2.1, h7.1, h15.1, h16.1⟩
      intro j hj
      simp only [varSchedule, valSchedule, dite_eq_left hk_lt]
      by_cases hjk : j = k + 16
      · subst hjk
        simp only [circuit_norm]
        refine ⟨hsp.1, ?_⟩
        rw [hsp.2, h2.2, h7.2, h15.2, h16.2]
      · simp only [Vector.getElem_set_ne (by omega : k + 16 < 64) (by omega : j < 64) (Ne.symm hjk)]
        exact hih j (by omega)
  have h48 := h_inv 48 (le_refl 48)
  rw [← varSchedule_48_eq_finalScheduleVar]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    have h := (h48 i.val (by omega)).1
    have hget := getElem_eval_vector (α := fields 32) env (varSchedule i₀ input_var 48) i.val i.isLt
    rwa [hget] at h
  · apply Vector.ext; intro i hi
    simp only [wordsToNat, Vector.getElem_map]
    have h := (h48 i (by omega)).2
    have hget := getElem_eval_vector (α := fields 32) env (varSchedule i₀ input_var 48) i hi
    rwa [hget] at h
  · intro _
    simp [step, circuit_norm, SigmaPlus.circuit]

omit [Fact (p > 2)] in
theorem completeness (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    Completeness (F p) (main hp4) Assumptions := by
  circuit_proof_start
  have h_inv : ∀ (k : ℕ) (_ : k ≤ 48),
      ∀ (j : ℕ) (hj : j < 16 + k),
        AllBool (eval env.toEnvironment ((varSchedule i₀ input_var k)[j]'(by omega))) := by
    intro k hk
    induction k with
    | zero =>
      intro j hj
      simp only [varSchedule]
      have h_app : (input_var.append (Vector.replicate 48 (Vector.replicate 32 (0 : Expression (F p)))))[j]'(by omega) =
          input_var[j]'hj := Vector.getElem_append_left hj
      rw [h_app]
      have h_ev : eval env.toEnvironment (input_var[j]'hj) = input[j]'hj := by
        rw [← h_input]; exact getElem_eval_vector env.toEnvironment input_var j hj
      rw [h_ev]
      exact h_assumptions ⟨j, hj⟩
    | succ k ih =>
      have hk_lt : k < 48 := by omega
      have hih := ih (by omega)
      specialize h_env ⟨k, hk_lt⟩
      rw [foldlAcc_eq_varSchedule hp4 i₀ input_var k hk_lt] at h_env
      simp only [step, circuit_norm, SigmaPlus.circuit, SigmaPlus.Assumptions, SigmaPlus.Spec,
        Vector.get_eq_getElem] at h_env
      have hsp := h_env ⟨hih (k + 16 - 2) (by omega), hih (k + 16 - 7) (by omega),
        hih (k + 16 - 15) (by omega), hih (k + 16 - 16) (by omega)⟩
      intro j hj
      simp only [varSchedule, dite_eq_left hk_lt]
      by_cases hjk : j = k + 16
      · subst hjk
        simp only [circuit_norm]
        exact hsp.1
      · simp only [Vector.getElem_set_ne (by omega : k + 16 < 64) (by omega : j < 64) (Ne.symm hjk)]
        exact hih j (by omega)
  intro k
  rw [foldlAcc_eq_varSchedule hp4 i₀ input_var k.val k.isLt]
  simp only [step, circuit_norm, SigmaPlus.circuit]
  have hih := h_inv k.val (by omega)
  exact ⟨hih (k.val + 16 - 2) (by omega), hih (k.val + 16 - 7) (by omega),
    hih (k.val + 16 - 15) (by omega), hih (k.val + 16 - 16) (by omega)⟩

def circuit (hp4 : 2 ^ nbits ((2 ^ 32 - 1) * 4) < p) :
    FormalCircuit (F p) BlockWords ScheduleWords where
  main := main hp4
  elaborated := elaborated hp4
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp4
  completeness := completeness hp4

end MessageSchedule

/-! ## Round (single SHA-256 compression round) -/

namespace Round

structure Inputs (F : Type) where
  state : StateWords F
  w : fields 32 F
deriving ProvableStruct

def main (hp : 2 ^ 35 < p) (t : Fin 64) (input : Var Inputs (F p)) :
    Circuit (F p) (Var StateWords (F p)) := do
  let kt ← K.circuit t ()
  let t1 ← T1.circuit (hp5_of_hp35 hp) {
    h := input.state[7]
    e := input.state[4]
    f := input.state[5]
    g := input.state[6]
    k := kt
    w := input.w
  }
  let t2 ← T2.circuit (hp2_of_hp35 hp) {
    a := input.state[0]
    b := input.state[1]
    c := input.state[2]
  }
  let sume ← Add32Mod.circuit (hp2_of_hp35 hp) { a := input.state[3], b := t1 }
  let suma ← Add32Mod.circuit (hp2_of_hp35 hp) { a := t1, b := t2 }
  return #v[suma, input.state[0], input.state[1], input.state[2],
            sume, input.state[4], input.state[5], input.state[6]]

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBoolWords input.state ∧ AllBool input.w

def Spec (t : Fin 64) (input : Inputs (F p)) (output : StateWords (F p)) : Prop :=
  AllBoolWords output ∧
  wordsToNat output =
    Specs.SHA256.sha256Round (wordsToNat input.state) Specs.SHA256.K[t].toNat (bitsVal input.w)

@[reducible]
instance elaborated (hp : 2 ^ 35 < p) (t : Fin 64) :
    ElaboratedCircuit (F p) Inputs StateWords (main hp t) := by
  elaborate_circuit_with {
    localLength _ := 582
    output input i₀ :=
      #v[Vector.mapFinRange 32 fun j => var { index := i₀ + 549 + j.val },
         input.state[0], input.state[1], input.state[2],
         Vector.mapFinRange 32 fun j => var { index := i₀ + 516 + j.val },
         input.state[4], input.state[5], input.state[6]]
  } using by
    have hk32 : ElaboratedCircuit.localLength (Input := unit) (Output := fields 32)
        (ConstWord.main (p := p) Specs.SHA256.K[t].toNat) () = 32 := rfl
    simp only [circuit_norm, ConstWord.circuit]
    change ElaboratedCircuit.localLength (Input := unit) (Output := fields 32)
        (ConstWord.main (p := p) Specs.SHA256.K[t].toNat) () + 550 = 582 ∧ _
    constructor
    · rw [hk32]
    · intro a n
      change #[Vector.mapFinRange 32 fun i => var { index := n + (ElaboratedCircuit.localLength (Input := unit) (Output := fields 32)
          (ConstWord.main (p := p) Specs.SHA256.K[t].toNat) ()) + 227 + 257 + 33 + i.val },
        a.state[0], a.state[1], a.state[2],
        Vector.mapFinRange 32 fun i => var { index := n + (ElaboratedCircuit.localLength (Input := unit) (Output := fields 32)
          (ConstWord.main (p := p) Specs.SHA256.K[t].toNat) ()) + 227 + 257 + i.val },
        a.state[4], a.state[5], a.state[6]] = _
      rw [hk32]

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma round_wordsToNat_eq {state : StateWords (F p)} {w sume suma : Vector (F p) 32}
    {k t1 t2 : ℕ}
    (ht1 : t1 = add32 (add32 (add32 (add32 (bitsVal state[7]) (Specs.SHA256.upperSigma1 (bitsVal state[4])))
      (Specs.SHA256.Ch (bitsVal state[4]) (bitsVal state[5]) (bitsVal state[6]))) k) (bitsVal w))
    (ht2 : t2 = add32 (Specs.SHA256.upperSigma0 (bitsVal state[0]))
      (Specs.SHA256.Maj (bitsVal state[0]) (bitsVal state[1]) (bitsVal state[2])))
    (hsume : bitsVal sume = add32 (bitsVal state[3]) t1)
    (hsuma : bitsVal suma = add32 t1 t2) :
    wordsToNat #v[suma, state[0], state[1], state[2], sume, state[4], state[5], state[6]] =
      Specs.SHA256.sha256Round (wordsToNat state) k (bitsVal w) := by
  subst ht1 ht2
  unfold wordsToNat Specs.SHA256.sha256Round
  simp only [Vector.map_mk, List.map_toArray, List.map_cons, List.map_nil, Vector.getElem_map]
  simp only [Vector.mk.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and]
  exact ⟨hsuma, hsume⟩

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ 35 < p) (t : Fin 64) :
    Soundness (F p) (main hp t) Assumptions (Spec t) := by
  circuit_proof_start [K.circuit, ConstWord.circuit, ConstWord.Spec,
    T1.circuit, T1.Assumptions, T1.Spec, T2.circuit, T2.Assumptions, T2.Spec,
    Add32Mod.circuit, Add32Mod.Assumptions, Add32Mod.Spec]
  obtain ⟨hstate, hw⟩ := h_assumptions
  obtain ⟨hk, ht1, ht2, hsume, hsuma⟩ := h_holds
  simp only [add_assoc, Nat.reduceAdd] at hk ht1 ht2 hsume hsuma
  have ht1' := ht1 ⟨hstate 7, hstate 4, hstate 5, hstate 6, hk.1, hw⟩
  have ht2' := ht2 ⟨hstate 0, hstate 1, hstate 2⟩
  have hsume' := hsume ⟨hstate 3, ht1'.1⟩
  have hsuma' := hsuma ⟨ht1'.1, ht2'.1⟩
  simp only [add_assoc]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact hsuma'.1
    · exact hstate 0
    · exact hstate 1
    · exact hstate 2
    · exact hsume'.1
    · exact hstate 4
    · exact hstate 5
    · exact hstate 6
  · exact round_wordsToNat_eq (ht1'.2.trans (by rw [hk.2])) ht2'.2 hsume'.2 hsuma'.2

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ 35 < p) (t : Fin 64) :
    Completeness (F p) (main hp t) Assumptions := by
  circuit_proof_start [K.circuit, ConstWord.circuit, ConstWord.Spec,
    T1.circuit, T1.Assumptions, T1.Spec, T2.circuit, T2.Assumptions, T2.Spec,
    Add32Mod.circuit, Add32Mod.Assumptions, Add32Mod.Spec]
  obtain ⟨hstate, hw⟩ := h_assumptions
  obtain ⟨hk, ht1, ht2, _, _⟩ := h_env
  simp only [add_assoc, Nat.reduceAdd] at hk ht1 ht2 ⊢
  have ht1' := ht1 ⟨hstate 7, hstate 4, hstate 5, hstate 6, hk.1, hw⟩
  have ht2' := ht2 ⟨hstate 0, hstate 1, hstate 2⟩
  exact ⟨⟨hstate 7, hstate 4, hstate 5, hstate 6, hk.1, hw⟩,
    ⟨hstate 0, hstate 1, hstate 2⟩,
    ⟨hstate 3, ht1'.1⟩,
    ⟨ht1'.1, ht2'.1⟩⟩

def circuit (hp : 2 ^ 35 < p) (t : Fin 64) : FormalCircuit (F p) Inputs StateWords where
  main := main hp t
  elaborated := elaborated hp t
  Assumptions := Assumptions
  Spec := Spec t
  soundness := soundness hp t
  completeness := completeness hp t

end Round

/-! ## Rounds (64-round compression loop) -/

namespace Rounds

structure Inputs (F : Type) where
  state : StateWords F
  schedule : ScheduleWords F
deriving ProvableStruct

omit [Fact (p > 2)] in
private lemma Inputs.eval_mk (env : Environment (F p)) (s : StateWords (Expression (F p)))
    (w : ScheduleWords (Expression (F p))) :
    ProvableStruct.Clean.eval env (Inputs.mk s w) = Inputs.mk (eval env s) (eval env w) := rfl

def step (hp : 2 ^ 35 < p) (schedule : ScheduleWords (Expression (F p)))
    (s : StateWords (Expression (F p))) (t : Fin 64) : Circuit (F p) (Var StateWords (F p)) :=
  Round.circuit hp t { state := s, w := schedule[t.val] }

@[implicit_reducible]
def roundConstantLength (hp : 2 ^ 35 < p) (schedule : ScheduleWords (Expression (F p))) :
    Circuit.ConstantLength (fun (x : StateWords (Expression (F p)) × Fin 64) =>
      step hp schedule x.1 x.2) where
  localLength := 582
  localLength_eq _ _ := by
    simp only [step, circuit_norm, Round.circuit]

def main (hp : 2 ^ 35 < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var StateWords (F p)) :=
  Circuit.foldlRangeDynamic 64 input.state (step hp input.schedule)
    (roundConstantLength hp input.schedule)

def stateVar (i₀ : ℕ) (initState : StateWords (Expression (F p))) :
    ℕ → StateWords (Expression (F p))
  | 0 => initState
  | k + 1 =>
    let prev := stateVar i₀ initState k
    #v[Vector.mapFinRange 32 fun j => var { index := i₀ + k * 582 + 549 + j.val },
       prev[0], prev[1], prev[2],
       Vector.mapFinRange 32 fun j => var { index := i₀ + k * 582 + 516 + j.val },
       prev[4], prev[5], prev[6]]

def finalStateVar (i₀ : ℕ) : StateWords (Expression (F p)) :=
  #v[Vector.mapFinRange 32 fun j => var { index := i₀ + 63 * 582 + 549 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 62 * 582 + 549 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 61 * 582 + 549 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 60 * 582 + 549 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 63 * 582 + 516 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 62 * 582 + 516 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 61 * 582 + 516 + j.val },
     Vector.mapFinRange 32 fun j => var { index := i₀ + 60 * 582 + 516 + j.val }]

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma stateVar_64_eq_finalStateVar (i₀ : ℕ) (initState : StateWords (Expression (F p))) :
    stateVar i₀ initState 64 = finalStateVar i₀ := by
  have h4 : ∀ m, stateVar i₀ initState (m + 4) =
      #v[Vector.mapFinRange 32 fun j => var { index := i₀ + (m + 3) * 582 + 549 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + (m + 2) * 582 + 549 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + (m + 1) * 582 + 549 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + m * 582 + 549 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + (m + 3) * 582 + 516 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + (m + 2) * 582 + 516 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + (m + 1) * 582 + 516 + j.val },
         Vector.mapFinRange 32 fun j => var { index := i₀ + m * 582 + 516 + j.val }] := by
    intro m
    simp only [stateVar, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ]
  exact h4 60

private def valState (initState : Vector ℕ 8) (schedule : Vector ℕ 64) : ℕ → Vector ℕ 8
  | 0 => initState
  | k + 1 =>
    if h : k < 64 then
      Specs.SHA256.sha256Round (valState initState schedule k)
        (Specs.SHA256.K[k]'h).toNat (schedule[k]'h)
    else
      valState initState schedule k

private lemma sha256Compress_eq_valState (initState : Vector ℕ 8) (schedule : Vector ℕ 64) :
    Specs.SHA256.sha256Compress initState schedule = valState initState schedule 64 := by
  simp only [Specs.SHA256.sha256Compress]
  suffices h : ∀ k (hk : k ≤ 64),
      Fin.foldl k
        (fun s (i : Fin k) =>
          Specs.SHA256.sha256Round s
            (Specs.SHA256.K[i.val]'(by omega)).toNat (schedule[i.val]'(by omega)))
        initState = valState initState schedule k from h 64 (le_refl 64)
  intro k hk
  induction k with
  | zero => simp [valState, Fin.foldl_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, valState, dite_eq_left (by omega : k < 64)]
    specialize ih (by omega)
    rw [show Fin.foldl k
        (fun s (i : Fin k) =>
          Specs.SHA256.sha256Round s
            (Specs.SHA256.K[i.castSucc.val]'(by omega)).toNat (schedule[i.castSucc.val]'(by omega)))
        initState =
      Fin.foldl k
        (fun s (i : Fin k) =>
          Specs.SHA256.sha256Round s
            (Specs.SHA256.K[i.val]'(by omega)).toNat (schedule[i.val]'(by omega)))
        initState from rfl, ih]
    simp [Fin.val_last]

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma fin_foldl_eq_stateVar (i₀ : ℕ) (initState : StateWords (Expression (F p))) (k : ℕ) :
    Fin.foldl k
      (fun (acc : StateWords (Expression (F p))) (i : Fin k) =>
        #v[Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 582 + 549 + j.val },
           acc[0], acc[1], acc[2],
           Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 582 + 516 + j.val },
           acc[4], acc[5], acc[6]])
      initState = stateVar i₀ initState k := by
  induction k with
  | zero => simp [stateVar, Fin.foldl_zero]
  | succ k ih =>
    rw [Fin.foldl_succ_last, stateVar]
    rw [show Fin.foldl k
        (fun (acc : StateWords (Expression (F p))) (i : Fin k) =>
          #v[Vector.mapFinRange 32 fun j => var { index := i₀ + i.castSucc.val * 582 + 549 + j.val },
             acc[0], acc[1], acc[2],
             Vector.mapFinRange 32 fun j => var { index := i₀ + i.castSucc.val * 582 + 516 + j.val },
             acc[4], acc[5], acc[6]])
        initState =
      Fin.foldl k
        (fun (acc : StateWords (Expression (F p))) (i : Fin k) =>
          #v[Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 582 + 549 + j.val },
             acc[0], acc[1], acc[2],
             Vector.mapFinRange 32 fun j => var { index := i₀ + i.val * 582 + 516 + j.val },
             acc[4], acc[5], acc[6]])
        initState from rfl, ih]
    simp [Fin.val_last]

omit [Fact (p > 2)] in
private lemma foldlAcc_eq_stateVar (hp : 2 ^ 35 < p)
    (i₀ : ℕ) (initState : StateWords (Expression (F p)))
    (schedule : ScheduleWords (Expression (F p))) (k : ℕ) (hk : k < 64) :
    Circuit.FoldlM.foldlAcc i₀ (Vector.finRange 64) (step hp schedule) initState ⟨k, hk⟩ =
    stateVar i₀ initState k := by
  simp only [Circuit.FoldlM.foldlAcc, step, Vector.getElem_finRange, circuit_norm, Round.circuit]
  exact fin_foldl_eq_stateVar i₀ initState k

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBoolWords input.state ∧ AllBoolWords input.schedule

def Spec (input : Inputs (F p)) (output : StateWords (F p)) : Prop :=
  AllBoolWords output ∧
  wordsToNat output = Specs.SHA256.sha256Compress (wordsToNat input.state) (wordsToNat input.schedule)

@[reducible]
instance elaborated (hp : 2 ^ 35 < p) :
    ElaboratedCircuit (F p) Inputs StateWords (main hp) := by
  elaborate_circuit_with {
    localLength _ := 64 * 582
    output _ i₀ := finalStateVar i₀
  } using by
    simp only [circuit_norm]
    intros
    rw [fin_foldl_eq_stateVar, stateVar_64_eq_finalStateVar]

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ 35 < p) :
    Soundness (F p) (main hp) Assumptions Spec := by
  circuit_proof_start
  obtain ⟨hstate, hsched⟩ := h_assumptions
  obtain ⟨h_in_state, h_in_sched⟩ := h_input
  rw [sha256Compress_eq_valState]
  have h_inv : ∀ (k : ℕ) (_ : k ≤ 64),
      AllBoolWords (eval env (stateVar i₀ input_var_state k)) ∧
      wordsToNat (eval env (stateVar i₀ input_var_state k)) =
        valState (wordsToNat input_state) (wordsToNat input_schedule) k := by
    intro k hk
    induction k with
    | zero =>
      simp only [stateVar, valState, h_in_state]
      exact ⟨hstate, trivial⟩
    | succ k ih =>
      have hk_lt : k < 64 := by omega
      obtain ⟨ih_bool, ih_val⟩ := ih (by omega)
      specialize h_holds ⟨k, hk_lt⟩
      rw [foldlAcc_eq_stateVar hp i₀ input_var_state input_var_schedule k hk_lt] at h_holds
      simp only [step, circuit_norm] at h_holds
      rw [h_in_sched] at h_holds
      have hr : Round.Spec ⟨k, hk_lt⟩
          { state := eval env (stateVar i₀ input_var_state k), w := input_schedule[k] }
          (eval env (stateVar i₀ input_var_state (k + 1))) :=
        h_holds ⟨ih_bool, hsched ⟨k, hk_lt⟩⟩
      refine ⟨hr.1, ?_⟩
      rw [valState, dite_eq_left hk_lt, ← ih_val, hr.2]
      simp only [wordsToNat, Vector.getElem_map, Fin.getElem_fin]
  have h64 := h_inv 64 (le_refl 64)
  rw [stateVar_64_eq_finalStateVar] at h64
  exact ⟨h64, fun _ => by simp [step, circuit_norm, Round.circuit]⟩

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ 35 < p) :
    Completeness (F p) (main hp) Assumptions := by
  circuit_proof_start
  obtain ⟨hstate, hsched⟩ := h_assumptions
  obtain ⟨h_in_state, h_in_sched⟩ := h_input
  have h_inv : ∀ (k : ℕ) (_ : k ≤ 64),
      AllBoolWords (eval env.toEnvironment (stateVar i₀ input_var_state k)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [stateVar, h_in_state]
      exact hstate
    | succ k ih =>
      have hk_lt : k < 64 := by omega
      have ih_bool := ih (by omega)
      specialize h_env ⟨k, hk_lt⟩
      rw [foldlAcc_eq_stateVar hp i₀ input_var_state input_var_schedule k hk_lt] at h_env
      simp only [step, circuit_norm] at h_env
      rw [h_in_sched] at h_env
      exact (h_env ⟨ih_bool, hsched ⟨k, hk_lt⟩⟩).1
  intro k
  rw [foldlAcc_eq_stateVar hp i₀ input_var_state input_var_schedule k.val k.isLt]
  simp only [step, circuit_norm]
  rw [h_in_sched]
  exact ⟨h_inv k.val (by omega), hsched k⟩

def circuit (hp : 2 ^ 35 < p) : FormalCircuit (F p) Inputs StateWords where
  main := main hp
  elaborated := elaborated hp
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp

end Rounds

/-! ## Sha256compression (`sha256/sha256compression.circom`) -/

namespace Sha256compression

structure Inputs (F : Type) where
  hin : Vector F 256
  inp : Vector F 512
deriving ProvableStruct

omit [Fact (p > 2)] in
private lemma Inputs.eval_mk (env : Environment (F p))
    (hin : Vector (Expression (F p)) 256) (inp : Vector (Expression (F p)) 512) :
    ProvableStruct.Clean.eval env (Inputs.mk hin inp) = Inputs.mk (eval env hin) (eval env inp) := rfl

def finalWordsExpr (i₀ : ℕ) : StateWords (Expression (F p)) :=
  #v[Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + 33 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + 33 + 33 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + 33 + 33 + 33 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + 33 + 33 + 33 + 33 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + 33 + 33 + 33 + 33 + 33 + i.val },
     Vector.mapFinRange 32 fun i => var { index := i₀ + 16992 + 37248 + 33 + 33 + 33 + 33 + 33 + 33 + 33 + i.val }]

def main (hp : 2 ^ 35 < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var (fields 256) (F p)) := do
  let hinWords := unpackWordsLE 8 input.hin
  let blockWords := unpackWordsBE 16 input.inp
  let w ← MessageSchedule.circuit (hp4_of_hp35 hp) blockWords
  let finalState ← Rounds.circuit hp { state := hinWords, schedule := w }
  let f0 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[0], b := finalState[0] }
  let f1 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[1], b := finalState[1] }
  let f2 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[2], b := finalState[2] }
  let f3 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[3], b := finalState[3] }
  let f4 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[4], b := finalState[4] }
  let f5 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[5], b := finalState[5] }
  let f6 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[6], b := finalState[6] }
  let f7 ← Add32Mod.circuit (hp2_of_hp35 hp) { a := hinWords[7], b := finalState[7] }
  return packWordsBE 8 #v[f0, f1, f2, f3, f4, f5, f6, f7]

def Assumptions (input : Inputs (F p)) : Prop :=
  AllBool input.hin ∧ AllBool input.inp

def Spec (input : Inputs (F p)) (output : fields 256 (F p)) : Prop :=
  AllBool output ∧
  wordsToNat (unpackWordsBE 8 output) =
    Specs.SHA256.compressBlock
      (wordsToNat (unpackWordsLE 8 input.hin))
      (wordsToNat (unpackWordsBE 16 input.inp))

@[reducible]
instance elaborated (hp : 2 ^ 35 < p) :
    ElaboratedCircuit (F p) Inputs (fields 256) (main hp) := by
  elaborate_circuit_with {
    localLength _ := 54504
    output _ i₀ := packWordsBE 8 (finalWordsExpr i₀)
  } using by
    simp only [circuit_norm, finalWordsExpr]

omit [Fact (p > 2)] in
private lemma eval_packWordsBE_8 (env : Environment (F p)) (v : StateWords (Expression (F p))) :
    eval (Var := Var (fields 256) (F p)) env (packWordsBE 8 v) =
      packWordsBE 8 (eval (Var := StateWords (Expression (F p))) env v) :=
  eval_packWordsBE env v

omit [Fact (p > 2)] in
private lemma eval_stateWords_getElem (env : Environment (F p))
    (v : StateWords (Expression (F p))) (j : ℕ) (hj : j < 8) :
    eval env (v[j]'hj) = (eval (Var := StateWords (Expression (F p))) env v)[j]'hj :=
  getElem_eval_vector (α := fields 32) env v j hj

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ 35 < p) :
    Soundness (F p) (main hp) Assumptions Spec := by
  circuit_proof_start [MessageSchedule.circuit, MessageSchedule.Assumptions, MessageSchedule.Spec,
    Rounds.circuit, Rounds.Assumptions, Rounds.Spec, Add32Mod.circuit,
    Add32Mod.Assumptions, Add32Mod.Spec]
  obtain ⟨hhin, hinp⟩ := h_assumptions
  obtain ⟨h_in_hin, h_in_inp⟩ := h_input
  obtain ⟨hsched, hrounds, hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩ := h_holds
  have hhin_ev : eval (Var := Var StateWords (F p)) env (unpackWordsLE 8 input_var_hin) =
      unpackWordsLE 8 input_hin := by
    rw [eval_unpackWordsLE, h_in_hin]
  have hinp_ev : eval (Var := Var BlockWords (F p)) env (unpackWordsBE 16 input_var_inp) =
      unpackWordsBE 16 input_inp := by
    rw [eval_unpackWordsBE, h_in_inp]
  rw [hinp_ev] at hsched
  obtain ⟨hw_bool, hw_val⟩ := hsched (allBoolWords_unpackWordsBE (n := 16) hinp)
  rw [Rounds.Inputs.eval_mk, hhin_ev] at hrounds
  obtain ⟨hr_bool, hr_val⟩ := hrounds ⟨allBoolWords_unpackWordsLE (n := 8) hhin, hw_bool⟩
  have hhin_w := allBoolWords_unpackWordsLE (n := 8) hhin
  have hget : ∀ (j : ℕ) (hj : j < 8), eval env ((unpackWordsLE 8 input_var_hin)[j]'hj) = (unpackWordsLE 8 input_hin)[j]'hj := fun j hj => by
    rw [← hhin_ev]; exact eval_stateWords_getElem env (unpackWordsLE 8 input_var_hin) j hj
  have hget_r := eval_stateWords_getElem env (Rounds.finalStateVar (i₀ + 16992))
  rw [hget 0 (by omega), hget_r 0 (by omega)] at hf0
  rw [hget 1 (by omega), hget_r 1 (by omega)] at hf1
  rw [hget 2 (by omega), hget_r 2 (by omega)] at hf2
  rw [hget 3 (by omega), hget_r 3 (by omega)] at hf3
  rw [hget 4 (by omega), hget_r 4 (by omega)] at hf4
  rw [hget 5 (by omega), hget_r 5 (by omega)] at hf5
  rw [hget 6 (by omega), hget_r 6 (by omega)] at hf6
  rw [hget 7 (by omega), hget_r 7 (by omega)] at hf7
  have hf0' := hf0 ⟨hhin_w 0, hr_bool 0⟩
  have hf1' := hf1 ⟨hhin_w 1, hr_bool 1⟩
  have hf2' := hf2 ⟨hhin_w 2, hr_bool 2⟩
  have hf3' := hf3 ⟨hhin_w 3, hr_bool 3⟩
  have hf4' := hf4 ⟨hhin_w 4, hr_bool 4⟩
  have hf5' := hf5 ⟨hhin_w 5, hr_bool 5⟩
  have hf6' := hf6 ⟨hhin_w 6, hr_bool 6⟩
  have hf7' := hf7 ⟨hhin_w 7, hr_bool 7⟩
  have hf_all : AllBoolWords (eval (Var := StateWords (Expression (F p))) env (finalWordsExpr i₀)) := by
    intro j
    rw [Fin.getElem_fin, ← eval_stateWords_getElem]
    fin_cases j
    · simp [finalWordsExpr, circuit_norm]; exact hf0'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf1'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf2'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf3'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf4'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf5'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf6'.1
    · simp [finalWordsExpr, circuit_norm]; exact hf7'.1
  rw [eval_packWordsBE]
  refine ⟨allBool_packWordsBE hf_all, ?_⟩
  rw [unpackWordsBE_packWordsBE]
  unfold Specs.SHA256.compressBlock
  dsimp only at hr_val ⊢
  rw [← hw_val, ← hr_val]
  apply Vector.ext; intro i hi
  simp only [wordsToNat, Vector.getElem_map, Vector.getElem_mapFinRange, Fin.getElem_fin]
  rw [← eval_stateWords_getElem]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [finalWordsExpr, circuit_norm]; exact hf0'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf1'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf2'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf3'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf4'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf5'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf6'.2
  · simp [finalWordsExpr, circuit_norm]; exact hf7'.2

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ 35 < p) :
    Completeness (F p) (main hp) Assumptions := by
  circuit_proof_start [MessageSchedule.circuit, MessageSchedule.Assumptions, MessageSchedule.Spec,
    Rounds.circuit, Rounds.Assumptions, Rounds.Spec, Add32Mod.circuit,
    Add32Mod.Assumptions, Add32Mod.Spec]
  obtain ⟨hhin, hinp⟩ := h_assumptions
  obtain ⟨h_in_hin, h_in_inp⟩ := h_input
  obtain ⟨hsched, hrounds, _⟩ := h_env
  have hhin_ev : eval (Var := Var StateWords (F p)) env.toEnvironment (unpackWordsLE 8 input_var_hin) =
      unpackWordsLE 8 input_hin := by
    rw [eval_unpackWordsLE, h_in_hin]
  have hinp_ev : eval (Var := Var BlockWords (F p)) env.toEnvironment (unpackWordsBE 16 input_var_inp) =
      unpackWordsBE 16 input_inp := by
    rw [eval_unpackWordsBE, h_in_inp]
  have hhin_w := allBoolWords_unpackWordsLE (n := 8) hhin
  have hinp_w := allBoolWords_unpackWordsBE (n := 16) hinp
  rw [hinp_ev] at hsched
  have hw_bool := (hsched hinp_w).1
  rw [Rounds.Inputs.eval_mk, hhin_ev] at hrounds
  have hr_bool := (hrounds ⟨hhin_w, hw_bool⟩).1
  have hget : ∀ (j : ℕ) (hj : j < 8), eval env.toEnvironment ((unpackWordsLE 8 input_var_hin)[j]'hj) = (unpackWordsLE 8 input_hin)[j]'hj := fun j hj => by
    rw [← hhin_ev]; exact eval_stateWords_getElem env.toEnvironment (unpackWordsLE 8 input_var_hin) j hj
  have hget_r := eval_stateWords_getElem env.toEnvironment (Rounds.finalStateVar (i₀ + 16992))
  rw [hinp_ev, Rounds.Inputs.eval_mk, hhin_ev,
    hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
    hget_r 0 (by omega), hget_r 1 (by omega), hget_r 2 (by omega), hget_r 3 (by omega),
    hget_r 4 (by omega), hget_r 5 (by omega), hget_r 6 (by omega), hget_r 7 (by omega)]
  exact ⟨hinp_w, ⟨hhin_w, hw_bool⟩,
    ⟨hhin_w 0, hr_bool 0⟩, ⟨hhin_w 1, hr_bool 1⟩, ⟨hhin_w 2, hr_bool 2⟩, ⟨hhin_w 3, hr_bool 3⟩,
    ⟨hhin_w 4, hr_bool 4⟩, ⟨hhin_w 5, hr_bool 5⟩, ⟨hhin_w 6, hr_bool 6⟩, ⟨hhin_w 7, hr_bool 7⟩⟩

omit [Fact (p > 2)] in
@[computable_witnesses_law]
lemma eval_packWordsBE_8_congr {env env' : ProverEnvironment (F p)}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Vector (Expression (F p)) 32}
    (h0 : eval env.toEnvironment w0 = eval env'.toEnvironment w0)
    (h1 : eval env.toEnvironment w1 = eval env'.toEnvironment w1)
    (h2 : eval env.toEnvironment w2 = eval env'.toEnvironment w2)
    (h3 : eval env.toEnvironment w3 = eval env'.toEnvironment w3)
    (h4 : eval env.toEnvironment w4 = eval env'.toEnvironment w4)
    (h5 : eval env.toEnvironment w5 = eval env'.toEnvironment w5)
    (h6 : eval env.toEnvironment w6 = eval env'.toEnvironment w6)
    (h7 : eval env.toEnvironment w7 = eval env'.toEnvironment w7) :
    ∀ i (hi : i < 256),
      (eval env.toEnvironment (packWordsBE 8 #v[w0, w1, w2, w3, w4, w5, w6, w7]))[i]'hi =
      (eval env'.toEnvironment (packWordsBE 8 #v[w0, w1, w2, w3, w4, w5, w6, w7]))[i]'hi := by
  intro i hi
  simp only [eval_fields, packWordsBE, Vector.getElem_map, Vector.getElem_mapFinRange]
  rcases (by omega : i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 ∨
      i / 32 = 4 ∨ i / 32 = 5 ∨ i / 32 = 6 ∨ i / 32 = 7) with
    h | h | h | h | h | h | h | h <;>
    simp only [h, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ]
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h0; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h1; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h2; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h3; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h4; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h5; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h6; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[31 - i % 32]'(by omega)) h7; simp only [eval_fields, Vector.getElem_map] at this; exact this

omit [Fact (p > 2)] in
@[computable_witnesses_law]
lemma eval_packWordsBE_8_eq {env env' : ProverEnvironment (F p)}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Vector (Expression (F p)) 32}
    (h0 : eval env.toEnvironment w0 = eval env'.toEnvironment w0)
    (h1 : eval env.toEnvironment w1 = eval env'.toEnvironment w1)
    (h2 : eval env.toEnvironment w2 = eval env'.toEnvironment w2)
    (h3 : eval env.toEnvironment w3 = eval env'.toEnvironment w3)
    (h4 : eval env.toEnvironment w4 = eval env'.toEnvironment w4)
    (h5 : eval env.toEnvironment w5 = eval env'.toEnvironment w5)
    (h6 : eval env.toEnvironment w6 = eval env'.toEnvironment w6)
    (h7 : eval env.toEnvironment w7 = eval env'.toEnvironment w7) :
    eval env.toEnvironment (packWordsBE 8 #v[w0, w1, w2, w3, w4, w5, w6, w7]) =
    eval env'.toEnvironment (packWordsBE 8 #v[w0, w1, w2, w3, w4, w5, w6, w7]) := by
  apply Vector.ext
  exact eval_packWordsBE_8_congr h0 h1 h2 h3 h4 h5 h6 h7

def circuit (hp : 2 ^ 35 < p) : FormalCircuit (F p) Inputs (fields 256) where
  main := main hp
  elaborated := elaborated hp
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp
  computableWitnesses := by
    computable_witnesses [eval_unpackWordsLE, eval_unpackWordsBE,
      Rounds.Inputs.eval_mk, eval_stateWords_getElem]

end Sha256compression

end Sha256
end Circomlib
