module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Gadgets.Equality
public import Clean.Gadgets.Boolean

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/mux4.circom
-/

namespace Circomlib
open Circuit
variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

namespace MultiMux4

structure Inputs (n : ℕ) (F : Type) where
  c : ProvableVector (fields 16) n F  -- n vectors of 16 constants each
  s : Vector F 4                       -- 4-bit selector
deriving ProvableStruct

/-
template MultiMux4(n) {
    signal input c[n][16];  // Constants
    signal input s[4];   // Selector
    signal output out[n];

    signal s10;
    s10 <== s[1] * s[0];
    signal s20;
    s20 <== s[2] * s[0];
    signal s21;
    s21 <== s[2] * s[1];
    signal s210;
    s210 <== s21 * s[0];

    for (var i=0; i<n; i++) {
        ...
    }
}
-/
def main (n : ℕ) (input : Var (Inputs n) (F p)) := do
  let s10 <== input.s[1] * input.s[0]
  let s20 <== input.s[2] * input.s[0]
  let s21 <== input.s[2] * input.s[1]
  let s210 <== s21 * input.s[0]

  let out <== input.c.map fun ci =>
    let a3210 := (ci[15] - ci[14] - ci[13] + ci[12] - ci[11] + ci[10] + ci[9] - ci[8]
                 - ci[7] + ci[6] + ci[5] - ci[4] + ci[3] - ci[2] - ci[1] + ci[0]) * s210
    let a321 := (ci[14] - ci[12] - ci[10] + ci[8] - ci[6] + ci[4] + ci[2] - ci[0]) * s21
    let a320 := (ci[13] - ci[12] - ci[9] + ci[8] - ci[5] + ci[4] + ci[1] - ci[0]) * s20
    let a310 := (ci[11] - ci[10] - ci[9] + ci[8] - ci[3] + ci[2] + ci[1] - ci[0]) * s10
    let a32 := (ci[12] - ci[8] - ci[4] + ci[0]) * input.s[2]
    let a31 := (ci[10] - ci[8] - ci[2] + ci[0]) * input.s[1]
    let a30 := (ci[9] - ci[8] - ci[1] + ci[0]) * input.s[0]
    let a3 := ci[8] - ci[0]

    let a210 := (ci[7] - ci[6] - ci[5] + ci[4] - ci[3] + ci[2] + ci[1] - ci[0]) * s210
    let a21 := (ci[6] - ci[4] - ci[2] + ci[0]) * s21
    let a20 := (ci[5] - ci[4] - ci[1] + ci[0]) * s20
    let a10 := (ci[3] - ci[2] - ci[1] + ci[0]) * s10
    let a2 := (ci[4] - ci[0]) * input.s[2]
    let a1 := (ci[2] - ci[0]) * input.s[1]
    let a0 := (ci[1] - ci[0]) * input.s[0]
    let a := ci[0]

    (a3210 + a321 + a320 + a310 + a32 + a31 + a30 + a3) * input.s[3] +
    (a210 + a21 + a20 + a10 + a2 + a1 + a0 + a)

  return out

def circuit (n : ℕ) : FormalCircuit (F p) (Inputs n) (fields n) where
  main := main n

  Assumptions input :=
    let ⟨_, s⟩ := input
    IsBool s[0] ∧ IsBool s[1] ∧ IsBool s[2] ∧ IsBool s[3]

  Spec input output :=
    let ⟨c, s⟩ := input
    ∀ i (_ : i < n),
      let s0 := (if s[0] = 0 then 0 else 1)
      let s1 := (if s[1] = 0 then 0 else 1)
      let s2 := (if s[2] = 0 then 0 else 1)
      let s3 := (if s[3] = 0 then 0 else 1)
      let idx := 8 * s3 + 4 * s2 + 2 * s1 + s0
      have : idx < 16 := by
        simp only [idx, s0, s1, s2, s3]
        split <;> split <;> split <;> split <;> decide
      output[i] = (c[i])[idx]

  soundness := by
    circuit_proof_start
    obtain ⟨h_s10, h_s20, h_s21, h_s210, h_out⟩ := h_holds
    intro i hi
    have h_holds_i := congrArg (fun v => v[i]) h_out
    simp only [circuit_norm, h_s210, h_s21, h_s20, h_s10, h_input.1] at h_holds_i
    rw [h_holds_i]
    rcases h_assumptions with ⟨h0 | h0, h1 | h1, h2 | h2, h3 | h3⟩ <;> simp [h0, h1, h2, h3]
    all_goals ring

  completeness := by
    circuit_proof_start
    obtain ⟨h_s10, h_s20, h_s21, h_s210, h_env⟩ := h_env
    refine ⟨h_s10, h_s20, h_s21, h_s210, ?_⟩
    ext i hi
    simp only [Vector.getElem_map, Vector.getElem_mapRange, circuit_norm]
    have h_env_i := h_env ⟨i, hi⟩
    rw [h_env_i]
    simp only [h_input.1]

end MultiMux4

namespace Mux4

structure Inputs (F : Type) where
  c : Vector F 16  -- 16 constants
  s : Vector F 4   -- 4-bit selector
deriving ProvableStruct

/-
template Mux4() {
    var i;
    signal input c[16];  // Constants
    signal input s[4];   // Selector
    signal output out;

    component mux = MultiMux4(1);

    for (i=0; i<16; i++) {
        mux.c[0][i] <== c[i];
    }

    for (i=0; i<4; i++) {
      s[i] ==> mux.s[i];
    }

    mux.out[0] ==> out;
}
-/
def main (input : Var Inputs (F p)) := do
  let mux_out ← MultiMux4.circuit 1 { c := #v[input.c], s := input.s }
  return mux_out[0]

def circuit : FormalCircuit (F p) Inputs field where
  main := main

  Assumptions input :=
    let ⟨_, s⟩ := input
    IsBool s[0] ∧ IsBool s[1] ∧ IsBool s[2] ∧ IsBool s[3]

  Spec input output :=
    let ⟨c, s⟩ := input
    let s0 := (if s[0] = 0 then 0 else 1)
    let s1 := (if s[1] = 0 then 0 else 1)
    let s2 := (if s[2] = 0 then 0 else 1)
    let s3 := (if s[3] = 0 then 0 else 1)
    let idx := 8 * s3 + 4 * s2 + 2 * s1 + s0
    have : idx < 16 := by
      simp only [idx, s0, s1, s2, s3]
      split <;> split <;> split <;> split <;> decide
    output = c[idx]

  soundness := by
    circuit_proof_start [MultiMux4.circuit]
    specialize h_holds h_assumptions 0 (by omega)
    simp only [circuit_norm] at h_holds
    exact h_holds

  completeness := by
    circuit_proof_start [MultiMux4.circuit]
    exact h_assumptions

end Mux4

end Circomlib
