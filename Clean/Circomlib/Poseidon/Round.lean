module

public import Clean.Circuit.Loops
public import Clean.Circomlib.Poseidon.Linear
public import Clean.Circomlib.Poseidon.Sigma

open Clean

@[expose] public section

namespace Circomlib.Poseidon

open Specs.PoseidonOptimized (Params)

variable {p : ℕ} [Fact p.Prime]

namespace FullRound

def main {t : ℕ} (params : Params p t) (matrix : Vector (Vector ℕ t) t) (offset : ℕ)
    (hOffset : offset + t ≤ 8 * t + params.nPartial)
    (input : Vector (Expression (F p)) t) : Circuit (F p) (Vector (Expression (F p)) t) := do
  let sboxed ← Circuit.map input fun x => Sigma.circuit x
  let arked := Vector.ofFn fun i =>
    sboxed[i.val] + Expression.const
      (params.C[offset + i.val]'(by omega) : F p)
  Mix.circuit matrix arked

def Spec {t : ℕ} (params : Params p t) (matrix : Vector (Vector ℕ t) t) (offset : ℕ)
    (input output : Vector (F p) t) : Prop :=
  output = Specs.PoseidonOptimized.denseRound params matrix offset input

instance elaborated {t : ℕ} (params : Params p t) (matrix : Vector (Vector ℕ t) t) (offset : ℕ)
    (hOffset : offset + t ≤ 8 * t + params.nPartial) :
    ElaboratedCircuit (F p) (fields t) (fields t) (main params matrix offset hOffset) := by
  elaborate_circuit

theorem soundness {t : ℕ} (params : Params p t) (matrix : Vector (Vector ℕ t) t) (offset : ℕ)
    (hOffset : offset + t ≤ 8 * t + params.nPartial) :
    Soundness (F p) (Input := fields t) (Output := fields t)
      (main params matrix offset hOffset) (fun _ => True) (Spec params matrix offset) := by
  circuit_proof_start [Sigma.circuit, Mix.circuit, Mix.Spec]
  rw [h_holds.2]
  unfold Specs.PoseidonOptimized.denseRound
  apply congrArg (Specs.Poseidon.mix matrix)
  ext i hi
  have hc : offset + i < 8 * t + params.nPartial := by omega
  simp [Specs.Poseidon.ark, Specs.Poseidon.sboxFull, Specs.Poseidon.sigma,
    h_holds.1 ⟨i, hi⟩, hc, circuit_norm]

theorem completeness {t : ℕ} (params : Params p t) (matrix : Vector (Vector ℕ t) t) (offset : ℕ)
    (hOffset : offset + t ≤ 8 * t + params.nPartial) :
    Completeness (F p) (Input := fields t) (Output := fields t)
      (main params matrix offset hOffset) (fun _ => True) := by
  circuit_proof_start [Sigma.circuit, Mix.circuit]

def circuit {t : ℕ} (params : Params p t) (matrix : Vector (Vector ℕ t) t) (offset : ℕ)
    (hOffset : offset + t ≤ 8 * t + params.nPartial) :
    FormalCircuit (F p) (fields t) (fields t) where
  main := main params matrix offset hOffset
  elaborated := elaborated params matrix offset hOffset
  Spec := Spec params matrix offset
  soundness := soundness params matrix offset hOffset
  completeness := completeness params matrix offset hOffset

end FullRound

namespace PartialRound

def main {t : ℕ} (params : Params p t) (cOffset : ℕ)
    (hOffset : cOffset < 8 * t + params.nPartial)
    (round : Fin params.nPartial) (input : Vector (Expression (F p)) t) :
    Circuit (F p) (Vector (Expression (F p)) t) := do
  let sbox0 ← Sigma.circuit (input[0]'(by
    have := params.two_le_width
    omega))
  let ark0 <== sbox0 + Expression.const (params.C[cOffset]'hOffset : F p)
  let arked := Vector.ofFn fun i =>
    if hi : i.val = 0 then
      ark0
    else
      input[i.val]
  MixS.circuit params round arked

def Spec {t : ℕ} (params : Params p t) (cOffset : ℕ)
    (round : Fin params.nPartial) (input output : Vector (F p) t) : Prop :=
  output = Specs.PoseidonOptimized.partialRound params cOffset round.val input round.isLt

instance elaborated {t : ℕ} (params : Params p t) (cOffset : ℕ)
    (hOffset : cOffset < 8 * t + params.nPartial) (round : Fin params.nPartial) :
    ElaboratedCircuit (F p) (fields t) (fields t) (main params cOffset hOffset round) := by
  elaborate_circuit

theorem soundness {t : ℕ} (params : Params p t) (cOffset : ℕ)
    (hOffset : cOffset < 8 * t + params.nPartial) (round : Fin params.nPartial) :
    Soundness (F p) (Input := fields t) (Output := fields t)
      (main params cOffset hOffset round) (fun _ => True) (Spec params cOffset round) := by
  circuit_proof_start [Sigma.circuit, MixS.circuit, MixS.Spec]
  obtain ⟨hSigma, hArk, hMix⟩ := h_holds
  rw [hMix]
  unfold Specs.PoseidonOptimized.partialRound
  simp only [dite_eq_left hOffset]
  apply congrArg (Specs.PoseidonOptimized.mixS params round)
  ext i hi
  by_cases hi0 : i = 0
  · simp [hi0, Specs.Poseidon.sigma, hSigma, hArk, circuit_norm]
  · simp [hi0, h_input, circuit_norm]

theorem completeness {t : ℕ} (params : Params p t) (cOffset : ℕ)
    (hOffset : cOffset < 8 * t + params.nPartial) (round : Fin params.nPartial) :
    Completeness (F p) (Input := fields t) (Output := fields t)
      (main params cOffset hOffset round) (fun _ => True) := by
  circuit_proof_start [Sigma.circuit, MixS.circuit]
  exact h_env.2.1

def circuit {t : ℕ} (params : Params p t) (cOffset : ℕ)
    (hOffset : cOffset < 8 * t + params.nPartial) (round : Fin params.nPartial) :
    FormalCircuit (F p) (fields t) (fields t) where
  main := main params cOffset hOffset round
  elaborated := elaborated params cOffset hOffset round
  Spec := Spec params cOffset round
  soundness := soundness params cOffset hOffset round
  completeness := completeness params cOffset hOffset round

end PartialRound

namespace FinalRound

/-- Apply the final full S-box layer and compute only the first coordinate of
the dense mix, which is the Poseidon hash output. -/
def main {t : ℕ} (params : Params p t) (input : Vector (Expression (F p)) t) :
    Circuit (F p) (Expression (F p)) := do
  let sboxed ← Circuit.map input fun x => Sigma.circuit x
  MixLast.circuit params sboxed

def Spec {t : ℕ} (params : Params p t) (input : Vector (F p) t) (output : F p) : Prop :=
  output = (Specs.Poseidon.mix params.M (Specs.Poseidon.sboxFull input))[0]'(by
    have := params.two_le_width
    omega)

instance elaborated {t : ℕ} (params : Params p t) :
    ElaboratedCircuit (F p) (fields t) field (main params) := by
  elaborate_circuit

theorem soundness {t : ℕ} (params : Params p t) :
    Soundness (F p) (Input := fields t) (Output := field)
      (main params) (fun _ => True) (Spec params) := by
  circuit_proof_start [Sigma.circuit, MixLast.circuit, MixLast.Spec]
  rw [h_holds.2]
  apply congrArg fun state => (Specs.Poseidon.mix params.M state)[0]'(by
    have := params.two_le_width
    omega)
  ext i hi
  simp [Specs.Poseidon.sboxFull, Specs.Poseidon.sigma,
    h_holds.1 ⟨i, hi⟩, circuit_norm]

theorem completeness {t : ℕ} (params : Params p t) :
    Completeness (F p) (Input := fields t) (Output := field)
      (main params) (fun _ => True) := by
  circuit_proof_start [Sigma.circuit, MixLast.circuit]

def circuit {t : ℕ} (params : Params p t) :
    FormalCircuit (F p) (fields t) field where
  main := main params
  elaborated := elaborated params
  Spec := Spec params
  soundness := soundness params
  completeness := completeness params

end FinalRound

end Circomlib.Poseidon
