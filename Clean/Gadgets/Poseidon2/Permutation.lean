module

public import Clean.Gadgets.Poseidon2.Repeat
public import Clean.Specs.Poseidon2Constants

open Clean

@[expose] public section

namespace Gadgets.Poseidon2

open Specs.Poseidon2 (Params permutation)

variable {p : ℕ} [Fact p.Prime]

namespace Permutation

/-- Generic Poseidon2 permutation circuit for any prime field `F p`, width `4 * k`,
S-box degree `d ∈ {3, 5, 7}`, and valid parameter bundle `params`. -/
def main {k : ℕ} (params : Params p k)
    (input : Vector (Expression (F p)) (4 * k)) :
    Circuit (F p) (Vector (Expression (F p)) (4 * k)) :=
  haveI : NeZero params.halfFullRounds := ⟨Nat.ne_of_gt params.halfFullRounds_pos⟩
  haveI : NeZero params.nPartial := ⟨Nat.ne_of_gt params.nPartial_pos⟩
  do
    let state := ExternalLinear.externalLinearExpr input
    let state ← ApplyExternalRounds.circuit params.deg params.externalInitConstants state
    let state ← ApplyInternalRounds.circuit params.deg params.internalDiag params.internalConstants
      params.blocks_pos state
    ApplyExternalRounds.circuit params.deg params.externalFinalConstants state

def Spec {k : ℕ} (params : Params p k)
    (input output : Vector (F p) (4 * k)) : Prop :=
  output = permutation params input

instance elaborated {k : ℕ} (params : Params p k) :
    ElaboratedCircuit (F p) (fields (4 * k)) (fields (4 * k)) (main params) := by
  elaborate_circuit

theorem soundness {k : ℕ} (params : Params p k) :
    Soundness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main params) (fun _ => True) (Spec params) := by
  circuit_proof_start [ApplyExternalRounds.circuit, ApplyExternalRounds.Spec,
    ApplyInternalRounds.circuit, ApplyInternalRounds.Spec]
  obtain ⟨h1, h2, h3⟩ := h_holds
  simp only [permutation, h3, h2, h1]

theorem completeness {k : ℕ} (params : Params p k) :
    Completeness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main params) (fun _ => True) := by
  circuit_proof_start [ApplyExternalRounds.circuit, ApplyInternalRounds.circuit]

/-- Formally verified generic Poseidon2 permutation circuit. -/
def circuit {k : ℕ} (params : Params p k) :
    FormalCircuit (F p) (fields (4 * k)) (fields (4 * k)) where
  main := main params
  elaborated := elaborated params
  Spec := Spec params
  soundness := soundness params
  completeness := completeness params

end Permutation

/-- Formally verified Plonky3 BabyBear width-16 Poseidon2 permutation (`d = 7`, `R_F = 8`, `R_P = 13`). -/
def babyBear16 : FormalCircuit (F pBabybear) (fields 16) (fields 16) :=
  Permutation.circuit Specs.Poseidon2.BabyBear16.params

/-- Formally verified Plonky3 KoalaBear width-16 Poseidon2 permutation (`d = 3`, `R_F = 8`, `R_P = 20`). -/
def koalaBear16 : FormalCircuit (F pKoalabear) (fields 16) (fields 16) :=
  Permutation.circuit Specs.Poseidon2.KoalaBear16.params

end Gadgets.Poseidon2
