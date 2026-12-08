module

public import Clean.Circuit
public import Clean.Specs.Poseidon

open Clean

@[expose] public section

namespace Circomlib.Poseidon.Sigma

variable {p : ℕ} [Fact p.Prime]

/-- The Poseidon S-box circuit, computing `x ^ 5` with three witnesses. -/
def main (input : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let in2 <== input * input
  let in4 <== in2 * in2
  let out <== in4 * input
  return out

def circuit : FormalCircuit (F p) field field where
  main := main

  Assumptions _ := True
  Spec (input : F p) (output : F p) := output = input ^ 5

  soundness := by
    intro offset env input_var input h_input h_assumptions h_constraints
    simp only [circuit_norm, main] at *
    obtain ⟨h_in2, h_in4, h_out⟩ := h_constraints
    rw [h_input] at *
    rw [h_out, h_in4, h_in2]
    ring

  completeness := by
    simp_all only [circuit_norm, main]

end Circomlib.Poseidon.Sigma
