module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Fin
public import Clean.Gadgets.Boolean

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/multiplexer.circom
-/

namespace Circomlib
open Circuit
variable {p : ℕ} [Fact p.Prime]

namespace EscalarProduct

structure Inputs (w : ℕ) (F : Type) where
  in1 : Vector F w
  in2 : Vector F w
deriving ProvableStruct

/-
template EscalarProduct(w) {
    signal input in1[w];
    signal input in2[w];
    signal output out;
    signal aux[w];
    var lc = 0;
    for (var i=0; i<w; i++) {
        aux[i] <== in1[i]*in2[i];
        lc = lc + aux[i];
    }
    out <== lc;
}
-/
def main (w : ℕ) (input : Var (Inputs w) (F p)) : Circuit (F p) (Expression (F p)) := do
  let aux <== Vector.mapFinRange w fun i => input.in1[i] * input.in2[i]
  let lc := Fin.foldl w (fun acc i => acc + aux[i]) 0
  let out <== lc
  return out

lemma eval_foldl_sum {w : ℕ} (env : Environment (F p)) (f : Fin w → Expression (F p)) :
    Expression.eval env (Fin.foldl w (fun acc i => acc + f i) 0) =
      ∑ i : Fin w, Expression.eval env (f i) := by
  rw [← Fin.foldl_to_sum]
  induction w with
  | zero => simp [Fin.foldl_zero, circuit_norm]
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    simp only [Expression.eval]
    congr 1
    exact ih (fun i => f i.castSucc)

def circuit (w : ℕ) : FormalCircuit (F p) (Inputs w) field where
  main := main w

  Spec input output :=
    output = ∑ i : Fin w, input.in1[i] * input.in2[i]

  soundness := by
    circuit_proof_start
    obtain ⟨h_aux, h_out⟩ := h_holds
    have h_sum := eval_foldl_sum env (fun i : Fin w => (var (F := F p) { index := i₀ + i.val }))
    rw [h_out]
    change Expression.eval env
      (Fin.foldl w (fun acc i => acc + (var (F := F p) { index := i₀ + i.val })) 0) = _
    rw [h_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h_i := congrArg (fun v => v[i.val]) h_aux
    simp only [circuit_norm, Vector.getElem_mapFinRange, Vector.getElem_mapRange] at h_i ⊢
    exact h_i

  completeness := by
    circuit_proof_start
    obtain ⟨h_aux, h_out⟩ := h_env
    refine ⟨?_, h_out⟩
    ext i hi
    simp only [Vector.getElem_mapRange, circuit_norm]
    rw [h_aux ⟨i, hi⟩]

end EscalarProduct

namespace Decoder

structure Outputs (w : ℕ) (F : Type) where
  out : Vector F w
  success : F
deriving ProvableStruct

/-
template Decoder(w) {
    signal input inp;
    signal output out[w];
    signal output success;
    var lc=0;

    for (var i=0; i<w; i++) {
        out[i] <-- (inp == i) ? 1 : 0;
        out[i] * (inp-i) === 0;
        lc = lc + out[i];
    }

    lc ==> success;
    success * (success -1) === 0;
}
-/
def main (w : ℕ) (inp : Expression (F p)) : Circuit (F p) (Var (Outputs w) (F p)) := do
  let out ← witnessVector w (.lit (Vector.ofFn fun (i : Fin w) =>
    FExpr.ite (BExpr.feq (FExpr.expr inp) (FExpr.const (i.val : F p))) 1 0))
  let lc ← Circuit.foldlRangeDynamic w (0 : Expression (F p)) fun lc i => do
    out[i] * (inp - (i.val : F p)) === 0
    return lc + out[i]
  let success <== lc
  assertBool success
  return { out, success }

def circuit (w : ℕ) (hw : w ≤ p) : GeneralFormalCircuit (F p) field (Outputs w) where
  main := main w

  Spec input output _ :=
    IsBool output.success
    ∧ (output.success = 1 → input.val < w)
    ∧ ∀ i (_ : i < w), output.out[i] = if input = (i : F p) then output.success else 0

  ProverSpec input output _ :=
    output.success = if input.val < w then 1 else 0

  soundness := by
    circuit_proof_start
    simp only [mul_zero, dite_eq_ite, ite_self, add_zero] at h_holds ⊢
    obtain ⟨h_zero, h_succ, h_bool⟩ := h_holds
    have h_zero' : ∀ i : Fin w, env.get (i₀ + i.val) * (input - (i.val : F p)) = 0 := by
      intro i
      have hi := h_zero i
      simp [circuit_norm] at hi ⊢
      exact hi
    have h_off : ∀ i : Fin w, input ≠ (i.val : F p) → env.get (i₀ + i.val) = 0 := by
      intro i hne
      have hmul := h_zero' i
      rcases mul_eq_zero.mp hmul with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hne
    have h_sum : env.get (i₀ + w) = ∑ i : Fin w, env.get (i₀ + i.val) := by
      have hs := EscalarProduct.eval_foldl_sum env (fun i : Fin w => (var (F := F p) { index := i₀ + i.val }))
      simp only [circuit_norm] at hs
      rw [h_succ]
      exact hs
    have h_entry : ∀ i (hi : i < w),
        env.get (i₀ + i) = if input = (i : F p) then env.get (i₀ + w) else 0 := by
      intro i hi
      split_ifs with heq
      · rw [h_sum, Finset.sum_eq_single ⟨i, hi⟩]
        · intro j _ hji
          apply h_off j
          intro hjeq
          apply hji
          ext
          have hcast : ((j.val : F p)) = ((i : F p)) := hjeq.symm.trans heq
          have hj_lt : j.val < p := lt_of_lt_of_le j.isLt hw
          have hi_lt : i < p := lt_of_lt_of_le hi hw
          have := congrArg ZMod.val hcast
          rwa [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hi_lt] at this
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · exact h_off ⟨i, hi⟩ heq
    refine ⟨h_bool, ?_, ?_⟩
    · intro h1
      by_contra hge
      push Not at hge
      have hall : ∀ i : Fin w, env.get (i₀ + i.val) = 0 := by
        intro i
        apply h_off i
        intro heq
        have hi_lt : i.val < p := lt_of_lt_of_le i.isLt hw
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hi_lt] at this
        omega
      rw [h_sum, Finset.sum_eq_zero (fun i _ => hall i)] at h1
      exact zero_ne_one h1
    · intro i hi
      exact h_entry i hi

  completeness := by
    circuit_proof_start
    simp only [mul_zero, dite_eq_ite, ite_self, add_zero] at h_env ⊢
    obtain ⟨h_out, h_succ⟩ := h_env
    have h_out' : ∀ i : Fin w, env.get (i₀ + i.val) = if input = (i.val : F p) then 1 else 0 := by
      intro i
      exact h_out i
    have h_sum_val : (∑ i : Fin w, env.get (i₀ + i.val)) = if input.val < w then 1 else 0 := by
      split_ifs with hlt
      · rw [Finset.sum_eq_single ⟨input.val, hlt⟩]
        · rw [h_out' ⟨input.val, hlt⟩]
          simp
        · intro j _ hne
          rw [h_out' j]
          split_ifs with heq
          · exfalso
            apply hne
            ext
            have hj_lt : j.val < p := lt_of_lt_of_le j.isLt hw
            have := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt hj_lt] at this
            exact this.symm
          · rfl
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · apply Finset.sum_eq_zero
        intro j _
        rw [h_out' j]
        split_ifs with heq
        · exfalso
          have hj_lt : j.val < p := lt_of_lt_of_le j.isLt hw
          have := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt hj_lt] at this
          omega
        · rfl
    have h_succ_val : env.get (i₀ + w) = if input.val < w then 1 else 0 := by
      have hs := EscalarProduct.eval_foldl_sum env.toEnvironment
        (fun i : Fin w => (var (F := F p) { index := i₀ + i.val }))
      simp only [circuit_norm] at hs
      rw [h_succ, hs, h_sum_val]
    refine ⟨⟨?_, h_succ, ?_⟩, h_succ_val⟩
    · intro i
      rw [h_out' i]
      split_ifs with h
      · rw [h, sub_self, mul_zero]
      · rw [zero_mul]
    · rw [h_succ_val]
      split_ifs <;> simp [IsBool]

end Decoder

namespace Multiplexer

structure Inputs (wIn nIn : ℕ) (F : Type) where
  inp : ProvableVector (fields wIn) nIn F
  sel : F
deriving ProvableStruct

/-
template Multiplexer(wIn, nIn) {
    signal input inp[nIn][wIn];
    signal input sel;
    signal output out[wIn];
    component dec = Decoder(nIn);
    component ep[wIn];

    for (var k=0; k<wIn; k++) {
        ep[k] = EscalarProduct(nIn);
    }

    sel ==> dec.inp;
    for (var j=0; j<wIn; j++) {
        for (var k=0; k<nIn; k++) {
            inp[k][j] ==> ep[j].in1[k];
            dec.out[k] ==> ep[j].in2[k];
        }
        ep[j].out ==> out[j];
    }
    dec.success === 1;
}
-/
def main (wIn nIn : ℕ) (hn : nIn ≤ p) (input : Var (Inputs wIn nIn) (F p)) :
    Circuit (F p) (Vector (Expression (F p)) wIn) := do
  let dec ← Decoder.circuit nIn hn input.sel
  let cols : Vector (Vector (Expression (F p)) nIn) wIn :=
    Vector.mapFinRange wIn fun j => Vector.mapFinRange nIn fun k => input.inp[k][j]
  let out ← Circuit.map cols fun col =>
    EscalarProduct.circuit nIn { in1 := col, in2 := dec.out }
  assertZero (dec.success - 1)
  return out

def circuit (wIn nIn : ℕ) (hn : nIn ≤ p) :
    GeneralFormalCircuit (F p) (Inputs wIn nIn) (fields wIn) where
  main := main wIn nIn hn

  ProverAssumptions input _ _ := input.sel.val < nIn

  Spec input output _ :=
    ∃ (hsel : input.sel.val < nIn), output = input.inp[input.sel.val]'hsel

  computableWitnesses := by
    rintro n ⟨input_inp, input_sel⟩ env env'
    constructor
    · simp only [main, circuit_norm]
      refine ⟨?_, ?_⟩
      · intro h_in
        apply GeneralFormalCircuit.toSubcircuit_computableWitnesses _ rfl
        intro _
        have h2 := h_in.2
        simp [circuit_norm] at h2 ⊢
        exact h2
      · intro i h_in
        apply FormalCircuit.toSubcircuit_computableWitnesses _ (by simp [EscalarProduct.circuit, circuit_norm])
        intro h_agrees
        have h_dec_out : ProvableStruct.Clean.eval env.toEnvironment ((Decoder.circuit nIn hn).output input_sel n) =
            ProvableStruct.Clean.eval env'.toEnvironment ((Decoder.circuit nIn hn).output input_sel n) :=
          FormalCircuitBase.eval_output_congr_struct (Decoder.circuit nIn hn).base
            ⟨fun j hj => h_agrees.1 j (by omega), h_agrees.2⟩
            (by have h2 := h_in.2; simp [circuit_norm] at h2 ⊢; exact h2)
        simp only [circuit_norm]
        constructor
        · ext k hk
          have hk_eq := congrArg (fun v => (v[k]'hk)[i.val]'i.isLt) h_in.1
          simp [circuit_norm] at hk_eq ⊢
          exact hk_eq
        · exact congrArg Decoder.Outputs.out h_dec_out
    · intro _ h_agrees
      simp only [main, Decoder.circuit, EscalarProduct.circuit, circuit_norm] at h_agrees ⊢
      ext i hi
      simp only [Vector.getElem_mapIdx, circuit_norm]
      exact h_agrees.1 _ (by nlinarith)

  soundness := by
    circuit_proof_start [Decoder.circuit, EscalarProduct.circuit]
    obtain ⟨h_dec, h_ep, h_succ⟩ := h_holds
    have h_succ : env.get (i₀ + nIn) = 1 := sub_eq_zero.mp h_succ
    obtain ⟨_, h_sel_lt, h_dec_out⟩ := h_dec
    have hsel : input_sel.val < nIn := h_sel_lt h_succ
    refine ⟨hsel, ?_⟩
    ext j hj
    have hj_ep := h_ep ⟨j, hj⟩
    simp only [circuit_norm, Vector.getElem_mapIdx] at hj_ep ⊢
    rw [hj_ep, Finset.sum_eq_single ⟨input_sel.val, hsel⟩]
    · have h1 := h_dec_out input_sel.val hsel
      simp only [ZMod.natCast_zmod_val, ↓reduceIte, h_succ] at h1
      rw [h1, mul_one]
    · intro k _ hne
      have hk := h_dec_out k.val k.isLt
      rw [hk]
      split_ifs with heq
      · exfalso
        apply hne
        ext
        have hk_lt : k.val < p := lt_of_lt_of_le k.isLt hn
        have := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hk_lt] at this
        exact this.symm
      · rw [mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

  completeness := by
    circuit_proof_start [Decoder.circuit, EscalarProduct.circuit]
    simp_all

end Multiplexer

end Circomlib
