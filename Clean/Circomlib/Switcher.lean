module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Gadgets.Boolean

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/switcher.circom
-/

namespace Circomlib
open Circuit
variable {p : ℕ} [Fact p.Prime]

namespace Switcher

structure Inputs (F : Type) where
  sel : F
  L : F
  R : F
deriving ProvableStruct

structure Outputs (F : Type) where
  outL : F
  outR : F
deriving ProvableStruct

/-
template Switcher() {
    signal input sel;
    signal input L;
    signal input R;
    signal output outL;
    signal output outR;

    signal aux;

    aux <== (R-L)*sel;    // We create aux in order to have only one multiplication
    outL <==  aux + L;
    outR <== -aux + R;
}
-/
def main (input : Var Inputs (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let aux <== (input.R - input.L) * input.sel
  let outL <== aux + input.L
  let outR <== -aux + input.R
  return { outL, outR }

def circuit : FormalCircuit (F p) Inputs Outputs where
  main

  Assumptions input := IsBool input.sel

  Spec input output :=
    output.outL = (if input.sel = 0 then input.L else input.R)
    ∧ output.outR = (if input.sel = 0 then input.R else input.L)

  soundness := by
    circuit_proof_start
    obtain ⟨h_aux, h_outL, h_outR⟩ := h_holds
    rcases h_assumptions with h0 | h1 <;> simp_all

  completeness := by
    circuit_proof_start
    simp_all

end Switcher

end Circomlib
