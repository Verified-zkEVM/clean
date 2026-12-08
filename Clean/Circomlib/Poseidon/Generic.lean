module

public import Clean.Circomlib.Poseidon.Repeat

open Clean

@[expose] public section

namespace Circomlib.Poseidon

open Specs.PoseidonOptimized (Params)

variable {p : ℕ} [Fact p.Prime]

/-- The optimized circomlib Poseidon circuit at arbitrary supported state
width and prime field `F p`. Its input arity is `t - 1`, with a zero capacity element. -/
def main {t : ℕ} (params : Params p t)
    (input : Vector (Expression (F p)) (t - 1)) : Circuit (F p) (Expression (F p)) := do
  let state ← InitialArk.circuit params input
  let state ← ApplyFullRounds.circuit params params.M 3 t (by omega) state
  let state ← FullRound.circuit params params.P (4 * t) (by omega) state
  let state ← ApplyPartialRounds.circuit params params.nPartial (5 * t) 0
    (by omega) (by omega) state
  let state ← ApplyFullRounds.circuit params params.M 3 (5 * t + params.nPartial)
    (by omega) state
  FinalRound.circuit params state

def Spec {t : ℕ} (params : Params p t)
    (input : Vector (F p) (t - 1)) (output : F p) : Prop :=
  output = Specs.PoseidonOptimized.poseidon params input

instance elaborated {t : ℕ} (params : Params p t) :
    ElaboratedCircuit (F p) (fields (t - 1)) field (main params) := by
  elaborate_circuit

theorem soundness {t : ℕ} (params : Params p t) :
    Soundness (F p) (Input := fields (t - 1)) (Output := field)
      (main params) (fun _ => True) (Spec params) := by
  circuit_proof_start [InitialArk.circuit, InitialArk.Spec,
    ApplyFullRounds.circuit, ApplyFullRounds.Spec,
    FullRound.circuit, FullRound.Spec,
    ApplyPartialRounds.circuit, ApplyPartialRounds.Spec,
    FinalRound.circuit, FinalRound.Spec]
  simp only [Specs.PoseidonOptimized.poseidon,
    Specs.PoseidonOptimized.permutation] at h_holds ⊢
  simp +arith only [circuit_norm, Specs.PoseidonOptimized.fullRounds] at h_holds ⊢
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h_holds
  rw [h5]
  simp only [h4, h3, h2, h1, h0]

theorem completeness {t : ℕ} (params : Params p t) :
    Completeness (F p) (Input := fields (t - 1)) (Output := field)
      (main params) (fun _ => True) := by
  circuit_proof_start [InitialArk.circuit, ApplyFullRounds.circuit,
    FullRound.circuit, ApplyPartialRounds.circuit, FinalRound.circuit]

/-- A single verified Poseidon circuit covers every prime field `F p` and every
arity represented by a valid optimized parameter bundle. -/
def circuit {t : ℕ} (params : Params p t) :
    FormalCircuit (F p) (fields (t - 1)) field where
  main := main params
  elaborated := elaborated params
  Spec := Spec params
  soundness := soundness params
  completeness := completeness params

end Circomlib.Poseidon
