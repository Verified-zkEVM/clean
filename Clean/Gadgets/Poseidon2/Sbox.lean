module

public import Clean.Circuit
public import Clean.Specs.Poseidon2
public import Clean.Utils.Tactics.CircuitProofStart

open Clean

@[expose] public section

namespace Gadgets.Poseidon2

open Specs.Poseidon2 (SboxDegree sbox)

variable {p : ℕ} [Fact p.Prime]

namespace Sbox3

/-- Cubic S-box circuit computing `x ^ 3` with two quadratic witnesses (KoalaBear). -/
def main (input : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let x2 <== input * input
  let out <== x2 * input
  return out

def Spec (input output : F p) : Prop :=
  output = sbox .d3 input

def circuit : FormalCircuit (F p) field field where
  main := main
  Spec := Spec
  soundness := by
    circuit_proof_start [sbox, SboxDegree.nat]
    obtain ⟨h_x2, h_out⟩ := h_holds
    rw [h_out, h_x2]
    ring
  completeness := by
    circuit_proof_start
    exact h_env

end Sbox3

namespace Sbox5

/-- Quintic S-box circuit computing `x ^ 5` with three quadratic witnesses (Mersenne31). -/
def main (input : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let x2 <== input * input
  let x4 <== x2 * x2
  let out <== x4 * input
  return out

def Spec (input output : F p) : Prop :=
  output = sbox .d5 input

def circuit : FormalCircuit (F p) field field where
  main := main
  Spec := Spec
  soundness := by
    circuit_proof_start [sbox, SboxDegree.nat]
    obtain ⟨h_x2, h_x4, h_out⟩ := h_holds
    rw [h_out, h_x4, h_x2]
    ring
  completeness := by
    circuit_proof_start
    exact h_env

end Sbox5

namespace Sbox7

/-- Septic S-box circuit computing `x ^ 7` with four quadratic witnesses (BabyBear). -/
def main (input : Expression (F p)) : Circuit (F p) (Expression (F p)) := do
  let x2 <== input * input
  let x4 <== x2 * x2
  let x6 <== x4 * x2
  let out <== x6 * input
  return out

def Spec (input output : F p) : Prop :=
  output = sbox .d7 input

def circuit : FormalCircuit (F p) field field where
  main := main
  Spec := Spec
  soundness := by
    circuit_proof_start [sbox, SboxDegree.nat]
    obtain ⟨h_x2, h_x4, h_x6, h_out⟩ := h_holds
    rw [h_out, h_x6, h_x4, h_x2]
    ring
  completeness := by
    circuit_proof_start
    exact h_env

end Sbox7

namespace Sbox

/-- Degree-parametric Poseidon2 S-box circuit computing `x ^ deg.nat`. -/
def main (deg : SboxDegree) (input : Expression (F p)) : Circuit (F p) (Expression (F p)) :=
  match deg with
  | .d3 => Sbox3.main input
  | .d5 => Sbox5.main input
  | .d7 => Sbox7.main input

def Spec (deg : SboxDegree) (input output : F p) : Prop :=
  output = sbox deg input

instance elaborated (deg : SboxDegree) :
    ElaboratedCircuit (F p) field field (main deg) where
  localLength _ := deg.witnessCount
  output _ offset := var { index := offset + (deg.witnessCount - 1) }
  localLength_eq input offset := by
    cases deg
    · exact Sbox3.circuit.elaborated.localLength_eq input offset
    · exact Sbox5.circuit.elaborated.localLength_eq input offset
    · exact Sbox7.circuit.elaborated.localLength_eq input offset
  output_eq input offset := by
    cases deg
    · exact Sbox3.circuit.elaborated.output_eq input offset
    · exact Sbox5.circuit.elaborated.output_eq input offset
    · exact Sbox7.circuit.elaborated.output_eq input offset
  subcircuitsConsistent input offset := by
    cases deg
    · exact Sbox3.circuit.elaborated.subcircuitsConsistent input offset
    · exact Sbox5.circuit.elaborated.subcircuitsConsistent input offset
    · exact Sbox7.circuit.elaborated.subcircuitsConsistent input offset
  channelsWithGuarantees := []
  channelsLawful input offset := by
    cases deg
    · exact Sbox3.circuit.elaborated.channelsLawful input offset
    · exact Sbox5.circuit.elaborated.channelsLawful input offset
    · exact Sbox7.circuit.elaborated.channelsLawful input offset

theorem soundness (deg : SboxDegree) :
    Soundness (F p) (Input := field) (Output := field)
      (main deg) (fun _ => True) (Spec deg) := by
  cases deg
  · exact Sbox3.circuit.soundness
  · exact Sbox5.circuit.soundness
  · exact Sbox7.circuit.soundness

theorem completeness (deg : SboxDegree) :
    Completeness (F p) (Input := field) (Output := field)
      (main deg) (fun _ => True) := by
  cases deg
  · exact Sbox3.circuit.completeness
  · exact Sbox5.circuit.completeness
  · exact Sbox7.circuit.completeness

def circuit (deg : SboxDegree) : FormalCircuit (F p) field field where
  main := main deg
  elaborated := elaborated deg
  Spec := Spec deg
  soundness := soundness deg
  completeness := completeness deg
  exposedChannels_eq input offset := by
    cases deg
    · exact Sbox3.circuit.exposedChannels_eq input offset
    · exact Sbox5.circuit.exposedChannels_eq input offset
    · exact Sbox7.circuit.exposedChannels_eq input offset
  requirementsChannelsLawful input offset := by
    cases deg
    · exact Sbox3.circuit.requirementsChannelsLawful input offset
    · exact Sbox5.circuit.requirementsChannelsLawful input offset
    · exact Sbox7.circuit.requirementsChannelsLawful input offset
  computableWitnesses := by
    cases deg
    · exact Sbox3.circuit.computableWitnesses
    · exact Sbox5.circuit.computableWitnesses
    · exact Sbox7.circuit.computableWitnesses

end Sbox

end Gadgets.Poseidon2
