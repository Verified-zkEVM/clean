module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Specs.MiMC

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/mimc.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## MiMC7 (`mimc.circom`) -/

namespace MiMC7

/- Single round of `MiMC7`: computes `(k + state + ci)^7` (with `+ k` on the final round). -/
namespace Round

structure Inputs (F : Type) where
  state : F
  k : F
deriving ProvableStruct

def main (isFirst : Bool) (ci : F p) (addK : Bool)
    (input : Var Inputs (F p)) : Circuit (F p) (Var field (F p)) := do
  let t := if isFirst then input.k + input.state else input.k + input.state + Expression.const ci
  let t2 <== t * t
  let t4 <== t2 * t2
  let t6 <== t4 * t2
  let out <== if addK then t6 * t + input.k else t6 * t
  return out

def Spec (isFirst : Bool) (ci : F p) (addK : Bool) (input : Inputs (F p)) (output : F p) : Prop :=
  let t := input.k + input.state + (if isFirst then 0 else ci)
  output = if addK then t ^ 7 + input.k else t ^ 7

instance elaborated (isFirst : Bool) (ci : F p) (addK : Bool) :
    ElaboratedCircuit (F p) Inputs field (main isFirst ci addK) := by
  elaborate_circuit_with {
    localLength _ := 4
    output _ i₀ := var { index := i₀ + 3 }
  } using by
    cases isFirst <;> cases addK <;> simp only [circuit_norm]

theorem soundness (isFirst : Bool) (ci : F p) (addK : Bool) :
    Soundness (F p) (main isFirst ci addK) (fun _ => True) (Spec isFirst ci addK) := by
  cases isFirst <;> cases addK <;> (
    circuit_proof_start
    obtain ⟨ht2, ht4, ht6, hout⟩ := h_holds
    rw [hout, ht6, ht4, ht2]
    ring)

theorem completeness (isFirst : Bool) (ci : F p) (addK : Bool) :
    Completeness (F p) (main isFirst ci addK) (fun _ => True) := by
  cases isFirst <;> cases addK <;> (circuit_proof_start; exact h_env)

def circuit (isFirst : Bool) (ci : F p) (addK : Bool) :
    FormalCircuit (F p) Inputs field where
  main := main isFirst ci addK
  elaborated := elaborated isFirst ci addK
  Spec := Spec isFirst ci addK
  soundness := soundness isFirst ci addK
  completeness := completeness isFirst ci addK
  computableWitnesses := by
    cases isFirst <;> cases addK <;> computable_witnesses

end Round

structure Inputs (F : Type) where
  xIn : F
  k : F
deriving ProvableStruct

def main {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (input : Var Inputs (F p)) : Circuit (F p) (Var field (F p)) :=
  Circuit.foldlRange nRounds input.xIn
    (fun state i =>
      Round.circuit (i.val == 0) c[i] (i.val + 1 == nRounds)
        { state := state, k := input.k })
    (by
      intro pair n
      simp only [circuit_norm, Round.circuit])
    ⟨4, by
      intro pair n
      simp only [circuit_norm, Round.circuit]⟩

def Spec {nRounds : ℕ} (c : Vector (F p) nRounds) (input : Inputs (F p)) (output : F p) : Prop :=
  output = Specs.MiMC.mimc7 c input.xIn input.k

instance elaborated {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    ElaboratedCircuit (F p) Inputs field (main c) := by
  elaborate_circuit_with {
    localLength _ := nRounds * 4
    output _ i₀ := var { index := i₀ + (nRounds - 1) * 4 + 3 }
  } using by
    simp only [circuit_norm]

theorem soundness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    Soundness (F p) (main c) (fun _ => True) (Spec c) := by
  circuit_proof_start [Round.circuit, Round.Spec]
  obtain ⟨h0, hSucc⟩ := h_holds
  let envState : ℕ → F p := fun m =>
    if m = 0 then input_xIn else env.get (i₀ + (m - 1) * 4 + 3)
  have h_inv : ∀ (m : ℕ) (_hm : m ≤ nRounds),
      envState m =
        (if m < nRounds then
          Fin.foldl m (fun s (i : Fin m) =>
            (input_k + s + if i.val = 0 then 0 else c[i.val]'(by omega)) ^ 7) input_xIn
        else
          Fin.foldl m (fun s (i : Fin m) =>
            (input_k + s + if i.val = 0 then 0 else c[i.val]'(by omega)) ^ 7) input_xIn + input_k) := by
    intro m hm
    induction m with
    | zero =>
      have hn : 0 < nRounds := NeZero.pos nRounds
      simp only [envState, ↓reduceIte, hn, Fin.foldl_zero]
    | succ m ih =>
      have hm_lt : m < nRounds := by omega
      have ih' := ih (by omega)
      simp only [hm_lt, ↓reduceIte] at ih'
      have hstep : envState (m + 1) =
          if m + 1 == nRounds then
            (input_k + envState m + if (m == 0) = true then 0 else c[m]'hm_lt) ^ 7 + input_k
          else
            (input_k + envState m + if (m == 0) = true then 0 else c[m]'hm_lt) ^ 7 := by
        cases m with
        | zero =>
          simp only [envState, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, Nat.add_zero]
          simpa [circuit_norm] using h0
        | succ m' =>
          have hs := hSucc m' hm_lt
          simp only [envState, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs ⊢
          simpa [circuit_norm] using hs
      rw [hstep, ih', Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last, beq_iff_eq]
      split_ifs <;> first | omega | rfl
  have hfinal := h_inv nRounds (le_refl _)
  simp only [lt_self_iff_false, ↓reduceIte, envState, NeZero.ne nRounds] at hfinal
  simpa [Specs.MiMC.mimc7, circuit_norm] using hfinal

theorem completeness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    Completeness (F p) (main c) (fun _ => True) := by
  circuit_proof_start [Round.circuit]

def circuit {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    FormalCircuit (F p) Inputs field where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
    computable_witnesses [Round.circuit, add_one_mul, Nat.sub_one_mul]

/-- Standard 91-round `MiMC7` circuit using Keccak-derived constants reduced modulo `p`
(matches `MiMC7(91)` in circomlib for BN254 and supports BLS12-381). -/
def circuit91 : FormalCircuit (F p) Inputs field :=
  circuit (Specs.MiMC.mimc7Constants p)

end MiMC7

/-! ## MultiMiMC7 (`mimc.circom`) -/

namespace MultiMiMC7

/- Single Miyaguchi-Preneel step of `MultiMiMC7`: updates `r ↦ r + xIn + MiMC7(xIn, r)`. -/
namespace Step

structure Inputs (F : Type) where
  xIn : F
  r : F
deriving ProvableStruct

def main {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (input : Var Inputs (F p)) : Circuit (F p) (Var field (F p)) := do
  let m ← MiMC7.circuit c { xIn := input.xIn, k := input.r }
  let rNext <== input.r + input.xIn + m
  return rNext

def Spec {nRounds : ℕ} (c : Vector (F p) nRounds) (input : Inputs (F p)) (output : F p) : Prop :=
  output = input.r + input.xIn + Specs.MiMC.mimc7 c input.xIn input.r

instance elaborated {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    ElaboratedCircuit (F p) Inputs field (main c) := by
  elaborate_circuit_with {
    localLength _ := nRounds * 4 + 1
    output _ i₀ := var { index := i₀ + nRounds * 4 }
  } using by
    simp only [circuit_norm]

theorem soundness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    Soundness (F p) (main c) (fun _ => True) (Spec c) := by
  circuit_proof_start [MiMC7.circuit, MiMC7.Spec]
  obtain ⟨hm, hr⟩ := h_holds
  rw [hr, hm]

theorem completeness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    Completeness (F p) (main c) (fun _ => True) := by
  circuit_proof_start [MiMC7.circuit]
  exact h_env.2

def circuit {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    FormalCircuit (F p) Inputs field where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    have hmul : nRounds.mul 3 + nRounds + 0 = nRounds * 4 := by
      change nRounds * 3 + nRounds + 0 = nRounds * 4; omega
    have := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
    computable_witnesses [MiMC7.circuit, hmul, Nat.sub_one_mul]

end Step

structure Inputs (nInputs : ℕ) (F : Type) where
  ins : fields nInputs F
  k : F
deriving ProvableStruct

def main {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds] (c : Vector (F p) nRounds)
    (input : Var (Inputs nInputs) (F p)) : Circuit (F p) (Var field (F p)) :=
  Circuit.foldlRange nInputs input.k
    (fun r i => Step.circuit c { xIn := input.ins[i], r := r })
    (by
      intro pair n
      simp only [circuit_norm, Step.circuit])
    ⟨nRounds * 4 + 1, by
      intro pair n
      simp only [circuit_norm, Step.circuit]⟩

def Spec {nInputs nRounds : ℕ} (c : Vector (F p) nRounds)
    (input : Inputs nInputs (F p)) (output : F p) : Prop :=
  output = Specs.MiMC.multiMiMC7 c input.ins input.k

instance elaborated {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    ElaboratedCircuit (F p) (Inputs nInputs) field (main (nInputs := nInputs) c) := by
  elaborate_circuit_with {
    localLength _ := nInputs * (nRounds * 4 + 1)
    output _ i₀ := var { index := i₀ + (nInputs - 1) * (nRounds * 4 + 1) + nRounds * 4 }
  } using by
    simp only [circuit_norm]

theorem soundness {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    Soundness (F p) (main (nInputs := nInputs) c) (fun _ => True) (Spec c) := by
  circuit_proof_start [Step.circuit, Step.Spec]
  obtain ⟨h0, hSucc⟩ := h_holds
  let envR : ℕ → F p := fun m =>
    if m = 0 then input_k
    else env.get (i₀ + (m - 1) * (nRounds * 4 + 1) + nRounds * 4)
  have h_in_eval : ∀ (m : ℕ) (hm : m < nInputs),
      input_var_ins[m].eval env = input_ins[m] := by
    intro m hm
    have h := congrArg (fun v => v[m]'hm) h_input.1
    simp only [eval_fields, Vector.getElem_map] at h
    exact h
  have h_inv : ∀ (m : ℕ) (_hm : m ≤ nInputs),
      envR m =
        Fin.foldl m (fun r (i : Fin m) =>
          r + input_ins[i.val]'(by omega) + Specs.MiMC.mimc7 c (input_ins[i.val]'(by omega)) r) input_k := by
    intro m hm
    induction m with
    | zero =>
      simp only [envR, ↓reduceIte, Fin.foldl_zero]
    | succ m ih =>
      have hm_lt : m < nInputs := by omega
      have ih' := ih (by omega)
      have hstep : envR (m + 1) =
          envR m + input_ins[m] + Specs.MiMC.mimc7 c input_ins[m] (envR m) := by
        cases m with
        | zero =>
          simp only [envR, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, Nat.add_zero]
          simpa [h_in_eval 0 hm_lt, circuit_norm] using h0
        | succ m' =>
          have hs := hSucc m' hm_lt
          simp only [envR, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs ⊢
          simpa [h_in_eval (m' + 1) hm_lt, circuit_norm] using hs
      rw [hstep, ih', Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
  have hfinal := h_inv nInputs (le_refl _)
  simp only [envR, NeZero.ne nInputs, ↓reduceIte] at hfinal
  simpa [Specs.MiMC.multiMiMC7, circuit_norm] using hfinal

theorem completeness {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    Completeness (F p) (main (nInputs := nInputs) c) (fun _ => True) := by
  circuit_proof_start [Step.circuit]

def circuit {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    FormalCircuit (F p) (Inputs nInputs) field where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    have hmul : nRounds.mul 3 + nRounds + 0 = nRounds * 4 := by
      change nRounds * 3 + nRounds + 0 = nRounds * 4; omega
    have := Nat.le_mul_of_pos_left (nRounds * 4 + 1) (NeZero.pos nInputs)
    computable_witnesses [Step.circuit, hmul, add_one_mul, Nat.sub_one_mul]

/-- Standard 91-round `MultiMiMC7` circuit using Keccak-derived constants reduced modulo `p`
(matches `MultiMiMC7(nInputs, 91)` in circomlib for BN254 and supports BLS12-381). -/
def circuit91 (nInputs : ℕ) [NeZero nInputs] : FormalCircuit (F p) (Inputs nInputs) field :=
  circuit (Specs.MiMC.mimc7Constants p)

end MultiMiMC7

end Circomlib
