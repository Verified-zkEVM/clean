module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Specs.TwistedEdwards
public import Clean.Circomlib.Mux4
public import Clean.Circomlib.BabyJub

@[expose] public section

open Clean
open Utils.Bits
open Specs.TwistedEdwards

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/escalarmul.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/escalarmulw4table.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## EscalarMulW4Table (`escalarmulw4table.circom`) -/

/-- Precomputed 16-entry window table `[j * 16^k] base` for `j = 0, ..., 15`
(`EscalarMulW4Table` in `escalarmulw4table.circom`). -/
def escalarMulW4Table (c : CurveParams (F p)) (base : F p × F p) (k : ℕ) :
    Vector (F p × F p) 16 :=
  let dbl := Nat.iterate c.edDbl (4 * k) base
  Vector.ofFn fun (j : Fin 16) => c.edSMul dbl j.val

private lemma iterate_edDbl (c : CompleteCurveParams (F p))
    {P : F p × F p} (hP : c.onCurve P) (m : ℕ) :
    Nat.iterate c.edDbl m P = c.edSMul P (2 ^ m) := by
  induction m with
  | zero =>
    simp [c.edSMul_one]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', c.edSMul_two_mul hP]

lemma escalarMulW4Table_getElem (c : CompleteCurveParams (F p))
    {base : F p × F p} (hbase : c.onCurve base) (k : ℕ) (j : ℕ) (hj : j < 16) :
    (escalarMulW4Table c.toCurveParams base k)[j] = c.edSMul base (j * 16 ^ k) := by
  simp only [escalarMulW4Table, Vector.getElem_ofFn]
  rw [iterate_edDbl c hbase (4 * k), ← c.edSMul_mul hbase]
  congr 1
  rw [show (16 : ℕ) ^ k = 2 ^ (4 * k) by rw [pow_mul]; norm_num, mul_comm]

/-! ## EscalarMulWindow (`escalarmul.circom`) -/

namespace EscalarMulWindow

structure Inputs (F : Type) where
  inpX : F
  inpY : F
  sel : Vector F 4
deriving ProvableStruct

def tableMatrixOf (tbl : Vector (F p × F p) 16) :
    ProvableVector (fields 16) 2 (Expression (F p)) :=
  #v[tbl.map (fun P => Expression.const P.1), tbl.map (fun P => Expression.const P.2)]

def tableMatrixValOf (tbl : Vector (F p × F p) 16) :
    ProvableVector (fields 16) 2 (F p) :=
  #v[tbl.map Prod.fst, tbl.map Prod.snd]

@[local computable_witnesses_law]
private lemma eval_tableMatrixOf (tbl : Vector (F p × F p) 16) (env : Environment (F p)) :
    (eval env (tableMatrixOf tbl) : ProvableVector (fields 16) 2 (F p)) =
      tableMatrixValOf tbl := by
  apply Vector.ext
  intro i hi
  rw [← getElem_eval_vector env (tableMatrixOf tbl) i hi]
  match i with
  | 0 =>
    apply Vector.ext; intro j hj
    simp [tableMatrixOf, tableMatrixValOf, eval_fields, Expression.eval]
  | 1 =>
    apply Vector.ext; intro j hj
    simp [tableMatrixOf, tableMatrixValOf, eval_fields, Expression.eval]

private lemma eval_tableMatrixOf_0 (tbl : Vector (F p × F p) 16) (env : Environment (F p))
    (j : ℕ) (hj : j < 16) :
    ((eval env (tableMatrixOf tbl) : ProvableVector (fields 16) 2 (F p))[0])[j] = tbl[j].1 := by
  rw [eval_tableMatrixOf]
  simp [tableMatrixValOf, Vector.getElem_mk]

private lemma eval_tableMatrixOf_1 (tbl : Vector (F p × F p) 16) (env : Environment (F p))
    (j : ℕ) (hj : j < 16) :
    ((eval env (tableMatrixOf tbl) : ProvableVector (fields 16) 2 (F p))[1])[j] = tbl[j].2 := by
  rw [eval_tableMatrixOf]
  simp [tableMatrixValOf, Vector.getElem_mk]

private def idx4 (s : Vector (F p) 4) : ℕ :=
  8 * (if s[3] = 0 then 0 else 1) + 4 * (if s[2] = 0 then 0 else 1) +
    2 * (if s[1] = 0 then 0 else 1) + (if s[0] = 0 then 0 else 1)

private lemma idx4_lt (s : Vector (F p) 4) : idx4 s < 16 := by
  simp only [idx4]; split <;> split <;> split <;> split <;> decide

private lemma idx4_eq_fromBits (s : Vector (F p) 4)
    (hs : ∀ i (_ : i < 4), IsBool s[i]) :
    idx4 s = fromBits (s.map ZMod.val) := by
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  have h3 := hs 3 (by decide)
  have hfb : fromBits (s.map ZMod.val) =
      s[0].val + 2 * s[1].val + 4 * s[2].val + 8 * s[3].val := by
    simp [fromBits, Fin.foldl]
    ring
  rw [idx4, hfb]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    simp [h0, h1, h2, h3, ZMod.val_one]

def main (c : CompleteCurveParams (F p)) (base : F p × F p) (_hbase : c.onCurve base) (k : ℕ)
    (input : Var Inputs (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let selected ← MultiMux4.circuit 2 ⟨tableMatrixOf (escalarMulW4Table c.toCurveParams base k), input.sel⟩
  BabyAdd.circuit c ⟨(input.inpX, input.inpY), (selected[0], selected[1])⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : Inputs (F p)) : Prop :=
  c.onCurve (input.inpX, input.inpY) ∧
  ∀ i (_ : i < 4), IsBool input.sel[i]

def Spec (c : CompleteCurveParams (F p)) (base : F p × F p) (k : ℕ)
    (input : Inputs (F p)) (output : F p × F p) : Prop :=
  output = c.edAdd (input.inpX, input.inpY)
    (c.edSMul base (fromBits (input.sel.map ZMod.val) * 16 ^ k))

instance elaborated (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base)
    (k : ℕ) : ElaboratedCircuit (F p) Inputs fieldPair (main c base hbase k) := by
  elaborate_circuit_with {
    localLength _ := 12
    output _ i₀ := (var { index := i₀ + 10 }, var { index := i₀ + 11 })
  }

private lemma mux4_pair_eq (env : Environment (F p)) (tbl : Vector (F p × F p) 16)
    (sel : Vector (F p) 4) (x y : F p)
    (hmux : ∀ i (hi : i < 2),
      (if i = 0 then x else y) =
        ((eval env (tableMatrixOf tbl) : ProvableVector (fields 16) 2 (F p))[i])[idx4 sel]'(idx4_lt sel)) :
    (x, y) = tbl[idx4 sel]'(idx4_lt sel) := by
  have h0 := hmux 0 (by decide)
  have h1 := hmux 1 (by decide)
  simp only [↓reduceIte, one_ne_zero] at h0 h1
  rw [eval_tableMatrixOf_0 tbl env (idx4 sel) (idx4_lt sel)] at h0
  rw [eval_tableMatrixOf_1 tbl env (idx4 sel) (idx4_lt sel)] at h1
  exact Prod.ext h0 h1

theorem soundness (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base)
    (k : ℕ) : Soundness (F p) (main c base hbase k) (Assumptions c) (Spec c base k) := by
  circuit_proof_start [MultiMux4.circuit, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  obtain ⟨hcurve, hbool⟩ := h_assumptions
  obtain ⟨hmux, hadd⟩ := h_holds
  have hmux_assump : IsBool input_sel[0] ∧ IsBool input_sel[1] ∧
      IsBool input_sel[2] ∧ IsBool input_sel[3] :=
    ⟨hbool 0 (by decide), hbool 1 (by decide), hbool 2 (by decide), hbool 3 (by decide)⟩
  specialize hmux hmux_assump
  have hsel_tbl : (env.get (i₀ + 1 + 1 + 1 + 1), env.get (i₀ + 1 + 1 + 1 + 1 + 1)) =
      (escalarMulW4Table c.toCurveParams base k)[idx4 input_sel]'(idx4_lt input_sel) := by
    apply mux4_pair_eq env (escalarMulW4Table c.toCurveParams base k) input_sel
    intro i hi
    have hi' := hmux i hi
    match i with
    | 0 => exact hi'
    | 1 => exact hi'
  have hsel_eq : (env.get (i₀ + 1 + 1 + 1 + 1), env.get (i₀ + 1 + 1 + 1 + 1 + 1)) =
      c.edSMul base (fromBits (input_sel.map ZMod.val) * 16 ^ k) := by
    rw [hsel_tbl, escalarMulW4Table_getElem c hbase k (idx4 input_sel) (idx4_lt input_sel),
      idx4_eq_fromBits input_sel hbool]
  have hsel_curve : c.onCurve (env.get (i₀ + 1 + 1 + 1 + 1), env.get (i₀ + 1 + 1 + 1 + 1 + 1)) := by
    rw [hsel_eq]
    exact c.edSMul_onCurve hbase _
  have hres := (hadd ⟨hcurve, hsel_curve⟩).1
  have hidx1 : i₀ + 6 + 1 + 1 + 1 + 1 = i₀ + 10 := by omega
  have hidx2 : i₀ + 6 + 5 = i₀ + 11 := by omega
  rw [hidx1, hidx2, hsel_eq] at hres
  exact hres

theorem completeness (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base)
    (k : ℕ) : Completeness (F p) (main c base hbase k) (Assumptions c) := by
  circuit_proof_start [MultiMux4.circuit, BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  obtain ⟨hcurve, hbool⟩ := h_assumptions
  obtain ⟨hmux, _⟩ := h_env
  have hmux_assump : IsBool input_sel[0] ∧ IsBool input_sel[1] ∧
      IsBool input_sel[2] ∧ IsBool input_sel[3] :=
    ⟨hbool 0 (by decide), hbool 1 (by decide), hbool 2 (by decide), hbool 3 (by decide)⟩
  specialize hmux hmux_assump
  have hsel_tbl : (env.get (i₀ + 1 + 1 + 1 + 1), env.get (i₀ + 1 + 1 + 1 + 1 + 1)) =
      (escalarMulW4Table c.toCurveParams base k)[idx4 input_sel]'(idx4_lt input_sel) := by
    apply mux4_pair_eq env.toEnvironment (escalarMulW4Table c.toCurveParams base k) input_sel
    intro i hi
    have hi' := hmux i hi
    match i with
    | 0 => exact hi'
    | 1 => exact hi'
  have hsel_curve : c.onCurve (env.get (i₀ + 1 + 1 + 1 + 1), env.get (i₀ + 1 + 1 + 1 + 1 + 1)) := by
    rw [hsel_tbl, escalarMulW4Table_getElem c hbase k (idx4 input_sel) (idx4_lt input_sel)]
    exact c.edSMul_onCurve hbase _
  exact ⟨hmux_assump, hcurve, hsel_curve⟩

def circuit (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base) (k : ℕ) :
    FormalCircuit (F p) Inputs fieldPair where
  main := main c base hbase k
  elaborated := elaborated c base hbase k
  Assumptions := Assumptions c
  Spec := Spec c base k
  soundness := soundness c base hbase k
  completeness := completeness c base hbase k
  computableWitnesses := by
    computable_witnesses [MultiMux4.circuit, BabyAdd.circuit]

end EscalarMulWindow

/-! ## EscalarMul (`escalarmul.circom`) -/

namespace EscalarMul

structure Inputs (n : ℕ) (F : Type) where
  e : Vector F n
  inpX : F
  inpY : F
deriving ProvableStruct

/-- Number of 4-bit windows needed for an `n`-bit scalar (`((n - 1) >> 2) + 1`, always `≥ 1`). -/
def nBlocks (n : ℕ) : ℕ := (n - 1) / 4 + 1

instance (n : ℕ) : NeZero (nBlocks n) := ⟨Nat.succ_ne_zero _⟩

/-- Extract the `i`-th 4-bit window of `e`, zero-padding past index `n`. -/
def windowBits (n : ℕ) (e : Vector (Expression (F p)) n) (i : ℕ) :
    Vector (Expression (F p)) 4 :=
  Vector.ofFn fun (j : Fin 4) =>
    if h : 4 * i + j.val < n then e[4 * i + j.val]'h else 0

/-- Pure 4-bit window slice on field values. -/
def windowBitsVal (n : ℕ) (e : Vector (F p) n) (i : ℕ) : Vector (F p) 4 :=
  Vector.ofFn fun (j : Fin 4) =>
    if h : 4 * i + j.val < n then e[4 * i + j.val]'h else 0

@[local computable_witnesses_law]
private lemma eval_windowBits (n : ℕ) (e : Vector (Expression (F p)) n) (i : ℕ)
    (env : Environment (F p)) :
    eval env (windowBits n e i) = windowBitsVal n (eval env e) i := by
  apply Vector.ext
  intro j hj
  simp only [windowBits, windowBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · simp
  · simp [Expression.eval]

private lemma windowBitsVal_isBool (n : ℕ) (e : Vector (F p) n)
    (he : ∀ idx (_ : idx < n), IsBool e[idx]) (i : ℕ) :
    ∀ j (_ : j < 4), IsBool (windowBitsVal n e i)[j] := by
  intro j hj
  simp only [windowBitsVal, Vector.getElem_ofFn]
  split_ifs with h
  · exact he (4 * i + j) h
  · exact Or.inl rfl

/-- Partial scalar value assembled from the first `k` 4-bit windows of `e`. -/
def partialScalar (n : ℕ) (e : Vector (F p) n) : ℕ → ℕ
  | 0 => 0
  | k + 1 => partialScalar n e k + fromBits ((windowBitsVal n e k).map ZMod.val) * 16 ^ k

private lemma fin_foldl_add_eq_sum (m : ℕ) (f : ℕ → ℕ) :
    Fin.foldl m (fun acc (i : Fin m) => acc + f i.val) 0 = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.foldl_succ_last, Finset.sum_range_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

private lemma partialScalar_eq_sum (n : ℕ) (e : Vector (F p) n) (k : ℕ) :
    partialScalar n e k =
      ∑ i ∈ Finset.range (4 * k), (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
  induction k with
  | zero => simp [partialScalar]
  | succ k ih =>
    rw [partialScalar, ih, show 4 * (k + 1) = 4 * k + 4 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hfb : fromBits ((windowBitsVal n e k).map ZMod.val) =
        (windowBitsVal n e k)[0].val + 2 * (windowBitsVal n e k)[1].val +
          4 * (windowBitsVal n e k)[2].val + 8 * (windowBitsVal n e k)[3].val := by
      simp [fromBits, Fin.foldl]
      ring
    rw [hfb]
    have hw : ∀ (j : ℕ) (hj : j < 4),
        (windowBitsVal n e k)[j].val = if h : 4 * k + j < n then (e[4 * k + j]'h).val else 0 := by
      intro j hj
      simp only [windowBitsVal, Vector.getElem_ofFn]
      split_ifs <;> simp
    rw [hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
    have h16 : (16 : ℕ) ^ k = 2 ^ (4 * k) := by rw [pow_mul]; norm_num
    rw [h16]
    simp only [Nat.add_zero, pow_succ]
    ring

private lemma partialScalar_nBlocks (n : ℕ) (e : Vector (F p) n) :
    partialScalar n e (nBlocks n) = fromBits (e.map ZMod.val) := by
  rw [partialScalar_eq_sum]
  have hge : n ≤ 4 * nBlocks n := by simp only [nBlocks]; omega
  have hsum : ∑ i ∈ Finset.range (4 * nBlocks n),
      (if h : i < n then (e[i]'h).val else 0) * 2 ^ i =
      ∑ i ∈ Finset.range n, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    symm
    apply Finset.sum_subset (Finset.range_mono hge)
    intro i _ hni
    simp only [Finset.mem_range] at hni
    simp [hni]
  rw [hsum, fromBits]
  have hfb : Fin.foldl n (fun acc (i : Fin n) => acc + (e.map ZMod.val)[i.val] * 2 ^ i.val) 0 =
      Fin.foldl n (fun acc (i : Fin n) =>
        acc + (if h : i.val < n then (e[i.val]'h).val else 0) * 2 ^ i.val) 0 := by
    congr 1
    funext acc i
    simp [i.isLt]
  rw [hfb, fin_foldl_add_eq_sum n (fun i => (if h : i < n then (e[i]'h).val else 0) * 2 ^ i)]

def main (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base) (n : ℕ)
    (input : Var (Inputs n) (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  Circuit.foldlRange (nBlocks n) (input.inpX, input.inpY)
    (fun acc i => EscalarMulWindow.circuit c base hbase i.val ⟨acc.1, acc.2, windowBits n input.e i.val⟩)
    (by intro pair offset; simp only [circuit_norm, EscalarMulWindow.circuit])
    ⟨12, by
      intro pair offset; simp only [circuit_norm, EscalarMulWindow.circuit]⟩

def Assumptions (c : CompleteCurveParams (F p)) (n : ℕ) (input : Inputs n (F p)) : Prop :=
  c.onCurve (input.inpX, input.inpY) ∧
  ∀ i (_ : i < n), IsBool input.e[i]

def Spec (c : CompleteCurveParams (F p)) (base : F p × F p) (n : ℕ)
    (input : Inputs n (F p)) (output : F p × F p) : Prop :=
  output = c.edAdd (input.inpX, input.inpY) (c.edSMul base (fromBits (input.e.map ZMod.val)))

instance elaborated (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base)
    (n : ℕ) : ElaboratedCircuit (F p) (Inputs n) fieldPair (main c base hbase n) := by
  elaborate_circuit_with {
    localLength _ := nBlocks n * 12
    output _ i₀ := (var { index := i₀ + (nBlocks n - 1) * 12 + 10 },
      var { index := i₀ + (nBlocks n - 1) * 12 + 11 })
  } using by
    simp only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base)
    (n : ℕ) : Soundness (F p) (main c base hbase n) (Assumptions c n) (Spec c base n) := by
  circuit_proof_start [EscalarMulWindow.circuit, EscalarMulWindow.Assumptions,
    EscalarMulWindow.Spec]
  obtain ⟨hcurve, hbool⟩ := h_assumptions
  obtain ⟨h0, hSucc⟩ := h_holds
  simp only [Nat.zero_mod] at h0
  let stepOut (k : ℕ) : F p × F p :=
    match k with
    | 0 => (input_inpX, input_inpY)
    | k + 1 => (env.get (i₀ + k * 12 + 10), env.get (i₀ + k * 12 + 11))
  have hinv : ∀ k (_ : k ≤ nBlocks n),
      stepOut k = c.edAdd (input_inpX, input_inpY) (c.edSMul base (partialScalar n input_e k)) := by
    intro k hk
    induction k with
    | zero =>
      simp [stepOut, partialScalar, c.edSMul_zero, c.edAdd_id_right]
    | succ k ih =>
      have hk_lt : k < nBlocks n := by omega
      have hih := ih (by omega)
      have hprev_curve : c.onCurve (stepOut k) := by
        rw [hih]
        exact c.edAdd_onCurve hcurve (c.edSMul_onCurve hbase _)
      have hw_eval : eval env (windowBits n input_var_e k) = windowBitsVal n input_e k := by
        rw [eval_windowBits, h_input.1]
      have hw_bool : ∀ j (_ : j < 4), IsBool (eval env (windowBits n input_var_e k))[j] := by
        rw [hw_eval]
        exact windowBitsVal_isBool n input_e hbool k
      cases k with
      | zero =>
        simp only [stepOut] at hih hprev_curve ⊢
        have hres := h0 ⟨hcurve, hw_bool⟩
        simp only [Nat.zero_mul, add_zero]
        rw [hres, hw_eval]
        simp only [partialScalar, zero_add]
      | succ k' =>
        simp only [stepOut] at hih hprev_curve ⊢
        have hres := hSucc k' hk_lt ⟨hprev_curve, hw_bool⟩
        rw [hres, hih, hw_eval,
          c.edAdd_assoc hcurve (c.edSMul_onCurve hbase _) (c.edSMul_onCurve hbase _),
          ← c.edSMul_add hbase]
        rfl
  have hfinal := hinv (nBlocks n) (le_refl _)
  rw [partialScalar_nBlocks] at hfinal
  simp only [stepOut, nBlocks, Nat.add_sub_cancel] at hfinal ⊢
  exact hfinal

theorem completeness (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base)
    (n : ℕ) : Completeness (F p) (main c base hbase n) (Assumptions c n) := by
  circuit_proof_start [EscalarMulWindow.circuit, EscalarMulWindow.Assumptions,
    EscalarMulWindow.Spec]
  obtain ⟨hcurve, hbool⟩ := h_assumptions
  obtain ⟨h0, hSucc⟩ := h_env
  simp only [Nat.zero_mod] at h0 ⊢
  let stepOut (k : ℕ) : F p × F p :=
    match k with
    | 0 => (input_inpX, input_inpY)
    | k + 1 => (env.get (i₀ + k * 12 + 10), env.get (i₀ + k * 12 + 11))
  have hinv : ∀ k (_ : k ≤ nBlocks n),
      stepOut k = c.edAdd (input_inpX, input_inpY) (c.edSMul base (partialScalar n input_e k)) := by
    intro k hk
    induction k with
    | zero =>
      simp [stepOut, partialScalar, c.edSMul_zero, c.edAdd_id_right]
    | succ k ih =>
      have hk_lt : k < nBlocks n := by omega
      have hih := ih (by omega)
      have hprev_curve : c.onCurve (stepOut k) := by
        rw [hih]
        exact c.edAdd_onCurve hcurve (c.edSMul_onCurve hbase _)
      have hw_eval : eval env.toEnvironment (windowBits n input_var_e k) = windowBitsVal n input_e k := by
        rw [eval_windowBits, h_input.1]
      have hw_bool : ∀ j (_ : j < 4),
          IsBool (eval env.toEnvironment (windowBits n input_var_e k))[j] := by
        rw [hw_eval]
        exact windowBitsVal_isBool n input_e hbool k
      cases k with
      | zero =>
        simp only [stepOut] at hih hprev_curve ⊢
        have hres := h0 ⟨hcurve, hw_bool⟩
        simp only [Nat.zero_mul, add_zero]
        rw [hres, hw_eval]
        simp only [partialScalar, zero_add]
      | succ k' =>
        simp only [stepOut] at hih hprev_curve ⊢
        have hres := hSucc k' hk_lt ⟨hprev_curve, hw_bool⟩
        rw [hres, hih, hw_eval,
          c.edAdd_assoc hcurve (c.edSMul_onCurve hbase _) (c.edSMul_onCurve hbase _),
          ← c.edSMul_add hbase]
        rfl
  refine ⟨⟨hcurve, ?_⟩, fun i hi => ⟨?_, ?_⟩⟩
  · intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_windowBits n input_var_e 0 env.toEnvironment).trans (congrArg (windowBitsVal n · 0) h_input.1))
    rw [hw]
    exact windowBitsVal_isBool n input_e hbool 0 j hj
  · have := hinv (i + 1) (by omega)
    simp only [stepOut] at this
    rw [this]
    exact c.edAdd_onCurve hcurve (c.edSMul_onCurve hbase _)
  · intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_windowBits n input_var_e (i + 1) env.toEnvironment).trans
        (congrArg (windowBitsVal n · (i + 1)) h_input.1))
    rw [hw]
    exact windowBitsVal_isBool n input_e hbool (i + 1) j hj

def circuit (c : CompleteCurveParams (F p)) (base : F p × F p) (hbase : c.onCurve base) (n : ℕ) :
    FormalCircuit (F p) (Inputs n) fieldPair where
  main := main c base hbase n
  elaborated := elaborated c base hbase n
  Assumptions := Assumptions c n
  Spec := Spec c base n
  soundness := soundness c base hbase n
  completeness := completeness c base hbase n
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 12 (NeZero.pos (nBlocks n))
    computable_witnesses [EscalarMulWindow.circuit, windowBits, add_one_mul, Nat.sub_one_mul]

/-- BN254 BabyJubjub 4-bit-window fixed-base scalar multiplication with additive offset. -/
def circuitBN254 (base : F pBN254 × F pBN254) (hbase : babyJubjub.onCurve base) (n : ℕ) :
    FormalCircuit (F pBN254) (Inputs n) fieldPair :=
  circuit babyJubjub base hbase n

/-- BLS12-381 Jubjub 4-bit-window fixed-base scalar multiplication with additive offset. -/
def circuitBLS12_381 (base : F pBLS12_381 × F pBLS12_381) (hbase : jubjub.onCurve base) (n : ℕ) :
    FormalCircuit (F pBLS12_381) (Inputs n) fieldPair :=
  circuit jubjub base hbase n

end EscalarMul

end Circomlib
