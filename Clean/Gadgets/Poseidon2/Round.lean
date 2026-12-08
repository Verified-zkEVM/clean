module

public import Clean.Circuit.Loops
public import Clean.Gadgets.Poseidon2.Linear
public import Clean.Gadgets.Poseidon2.Sbox

open Clean

@[expose] public section

namespace Gadgets.Poseidon2

open Specs.Poseidon2 (SboxDegree externalLinear internalLinear addRoundConstants
  externalRound internalRound)

variable {p : ℕ} [Fact p.Prime]

namespace ExternalRound

/-- One Poseidon2 external (full) round: add round constants, apply S-box to all lanes,
and apply the zero-witness external linear layer `M_E`. -/
def main {k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k))
    (input : Vector (Expression (F p)) (4 * k)) :
    Circuit (F p) (Vector (Expression (F p)) (4 * k)) := do
  let arked : Vector (Expression (F p)) (4 * k) := Vector.ofFn fun i =>
    input[i.val] + Expression.const (rc[i.val] : F p)
  let sboxed ← Circuit.map arked fun x => Sbox.circuit deg x
  return ExternalLinear.externalLinearExpr sboxed

def Spec {k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k))
    (input output : Vector (F p) (4 * k)) : Prop :=
  output = externalRound deg rc input

/-- Output expressions of one external round starting at offset `offset`, independent of `input`
and `rc` (enabling `ConstantOutput` in `ApplyExternalRounds`). -/
def outputExpr {k : ℕ} (deg : SboxDegree) (offset : ℕ) :
    Vector (Expression (F p)) (4 * k) :=
  ExternalLinear.externalLinearExpr <| Vector.ofFn fun (i : Fin (4 * k)) =>
    var { index := offset + i.val * deg.witnessCount + (deg.witnessCount - 1) }

instance elaborated {k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k)) :
    ElaboratedCircuit (F p) (fields (4 * k)) (fields (4 * k)) (main (p := p) deg rc) := by
  elaborate_circuit_with {
    localLength _ := 4 * k * deg.witnessCount
    output _ offset := outputExpr deg offset
  } using by
    simp only [outputExpr, circuit_norm]
    intro input offset
    congr 1
    ext i hi
    simp only [Vector.getElem_mapIdx, Vector.getElem_ofFn]

theorem soundness {k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k)) :
    Soundness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg rc) (fun _ => True) (Spec deg rc) := by
  circuit_proof_start [Sbox.circuit, Sbox.Spec, outputExpr]
  unfold externalRound
  apply congrArg externalLinear
  ext i hi
  simp only [addRoundConstants, Vector.getElem_map, Vector.getElem_ofFn,
    h_holds ⟨i, hi⟩, circuit_norm]

theorem completeness {k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k)) :
    Completeness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg rc) (fun _ => True) := by
  circuit_proof_start [Sbox.circuit]

def circuit {k : ℕ} (deg : SboxDegree) (rc : Vector ℕ (4 * k)) :
    FormalCircuit (F p) (fields (4 * k)) (fields (4 * k)) where
  main := main deg rc
  elaborated := elaborated deg rc
  Spec := Spec deg rc
  soundness := soundness deg rc
  completeness := completeness deg rc
  computableWitnesses := by
    cases deg <;> computable_witnesses [Sbox.circuit, SboxDegree.witnessCount]

end ExternalRound

namespace InternalRound

/-- One Poseidon2 internal (partial) round: add round constant and apply S-box to lane 0,
then apply the 1-witness internal linear layer `M_I`. -/
def main {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ) (hk : 0 < k)
    (input : Vector (Expression (F p)) (4 * k)) :
    Circuit (F p) (Vector (Expression (F p)) (4 * k)) := do
  let sbox0 ← Sbox.circuit deg (input[0]'(by omega) + Expression.const (rc : F p))
  let sboxed : Vector (Expression (F p)) (4 * k) := Vector.ofFn fun i =>
    if i.val = 0 then sbox0
    else input[i.val]
  InternalLinear.circuit diag sboxed

def Spec {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ) (hk : 0 < k)
    (input output : Vector (F p) (4 * k)) : Prop :=
  output = internalRound deg diag rc hk input

instance elaborated {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ) (hk : 0 < k) :
    ElaboratedCircuit (F p) (fields (4 * k)) (fields (4 * k)) (main (p := p) deg diag rc hk) := by
  elaborate_circuit_with {
    localLength _ := deg.witnessCount + 1
  } using by
    simp only [circuit_norm]

theorem soundness {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ) (hk : 0 < k) :
    Soundness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg diag rc hk) (fun _ => True) (Spec deg diag rc hk) := by
  circuit_proof_start [Sbox.circuit, Sbox.Spec, InternalLinear.circuit, InternalLinear.Spec]
  obtain ⟨hSbox, hLinear⟩ := h_holds
  rw [hLinear]
  unfold internalRound
  apply congrArg (internalLinear diag)
  ext i hi
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte, Vector.getElem_ofFn, hSbox, circuit_norm]
  · simp only [hi0, ↓reduceIte, Vector.getElem_ofFn, h_input, circuit_norm]

theorem completeness {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ) (hk : 0 < k) :
    Completeness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg diag rc hk) (fun _ => True) := by
  circuit_proof_start [Sbox.circuit, InternalLinear.circuit]

def circuit {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k)) (rc : ℕ) (hk : 0 < k) :
    FormalCircuit (F p) (fields (4 * k)) (fields (4 * k)) where
  main := main deg diag rc hk
  elaborated := elaborated deg diag rc hk
  Spec := Spec deg diag rc hk
  soundness := soundness deg diag rc hk
  completeness := completeness deg diag rc hk

end InternalRound

end Gadgets.Poseidon2
