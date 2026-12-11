module

public import Clean.Gadgets.Poseidon2.Round

open Clean

@[expose] public section

namespace Gadgets.Poseidon2

open Specs.Poseidon2 (SboxDegree externalRound internalRound externalRounds internalRounds)

variable {p : ℕ} [Fact p.Prime]

private theorem eq_foldl_of_succ {α : Type} {n : ℕ} (f : α → Fin n → α)
    (states : ℕ → α)
    (hStep : ∀ (i : ℕ) (hi : i < n), states (i + 1) = f (states i) ⟨i, hi⟩) :
    states n = Fin.foldl n f (states 0) := by
  suffices ∀ (m : ℕ) (hm : m ≤ n),
      states m = Fin.foldl m (fun a i => f a ⟨i.val, by omega⟩) (states 0) by
    exact this n (le_refl n)
  intro m hm
  induction m with
  | zero => simp only [Fin.foldl_zero]
  | succ m ih =>
    rw [Fin.foldl_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih (by omega)]
    exact hStep m (by omega)

namespace ApplyExternalRounds

/-- Apply `nRounds` consecutive external (full) rounds via `Circuit.foldlRange`. -/
def main {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds)
    (input : Vector (Expression (F p)) (4 * k)) :
    Circuit (F p) (Vector (Expression (F p)) (4 * k)) :=
  Circuit.foldlRange nRounds input
    (fun state round => ExternalRound.circuit deg rcs[round.val] state)
    (by
      intro pair n
      simp only [circuit_norm, ExternalRound.circuit])
    ⟨4 * k * deg.witnessCount, by
      intro pair n
      simp only [circuit_norm, ExternalRound.circuit]⟩

def Spec {k nRounds : ℕ} (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds)
    (input output : Vector (F p) (4 * k)) : Prop :=
  output = externalRounds deg rcs input

instance elaborated {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds) :
    ElaboratedCircuit (F p) (fields (4 * k)) (fields (4 * k)) (main (p := p) deg rcs) := by
  elaborate_circuit

/-- Value of the external-round state after `r` rounds starting at witness offset `base`. -/
private def extState {k : ℕ} (env : Environment (F p)) (deg : SboxDegree)
    (input : Vector (F p) (4 * k)) (base r : ℕ) : Vector (F p) (4 * k) :=
  if r = 0 then input
  else eval env (ExternalRound.outputExpr (p := p) deg (base + (r - 1) * (4 * k * deg.witnessCount)))

theorem soundness {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds) :
    Soundness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg rcs) (fun _ => True) (Spec deg rcs) := by
  circuit_proof_start [ExternalRound.circuit, ExternalRound.Spec]
  obtain ⟨h0, hSucc⟩ := h_holds
  let state := extState env deg input i₀
  have hRound : ∀ (r : ℕ) (hr : r < nRounds),
      state (r + 1) = externalRound deg rcs[r] (state r) := by
    intro r hr
    rcases r with _ | j
    · simp only [state, extState, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one,
        zero_mul, Nat.add_zero]
      simp only [Nat.zero_mod] at h0
      exact h0
    · simp only [state, extState, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      exact hSucc j hr
  have hFinal := eq_foldl_of_succ (fun s (r : Fin nRounds) => externalRound deg rcs[r.val] s)
    state hRound
  simp only [externalRounds]
  simp only [state, extState, NeZero.ne nRounds, ↓reduceIte] at hFinal
  exact hFinal

theorem completeness {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds) :
    Completeness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg rcs) (fun _ => True) := by
  circuit_proof_start [ExternalRound.circuit]

def circuit {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (rcs : Vector (Vector ℕ (4 * k)) nRounds) :
    FormalCircuit (F p) (fields (4 * k)) (fields (4 * k)) where
  main := main deg rcs
  elaborated := elaborated deg rcs
  Spec := Spec deg rcs
  soundness := soundness deg rcs
  completeness := completeness deg rcs
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left (4 * k * deg.witnessCount) (NeZero.pos nRounds)
    computable_witnesses [Nat.mul_eq, add_one_mul, Nat.sub_one_mul]

end ApplyExternalRounds

namespace ApplyInternalRounds

/-- Apply `nRounds` consecutive internal (partial) rounds via `Circuit.foldlRangeDynamic`.
Each round witnesses only the S-box on lane 0 and the scalar state sum (`deg.witnessCount + 1`
witness cells total instead of `deg.witnessCount + 4 * k`). -/
def main {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k)
    (input : Vector (Expression (F p)) (4 * k)) :
    Circuit (F p) (Vector (Expression (F p)) (4 * k)) :=
  Circuit.foldlRangeDynamic nRounds input
    (fun state round => InternalRound.circuit deg diag rcs[round.val] hk state)
    ⟨deg.witnessCount + 1, by
      intro pair n
      simp only [circuit_norm, InternalRound.circuit]⟩

/-- Single internal-round output expression transformation at witness offset `roundOff`. -/
def stateVarStep {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k))
    (roundOff : ℕ) (prev : Vector (Expression (F p)) (4 * k)) :
    Vector (Expression (F p)) (4 * k) :=
  Vector.ofFn fun i =>
    Expression.const (diag[i.val] : F p) *
      (if i.val = 0 then var { index := roundOff + (deg.witnessCount - 1) } else prev[i.val]) +
      var { index := roundOff + deg.witnessCount }

/-- Circuit-level state expressions after `r` internal rounds starting at witness offset `i₀`. -/
def stateVar {k : ℕ} (deg : SboxDegree) (diag : Vector ℕ (4 * k))
    (i₀ : ℕ) (input : Vector (Expression (F p)) (4 * k)) :
    ℕ → Vector (Expression (F p)) (4 * k)
  | 0 => input
  | r + 1 => stateVarStep deg diag (i₀ + r * (deg.witnessCount + 1)) (stateVar deg diag i₀ input r)

private lemma foldl_eq_stateVar {k : ℕ} (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (i₀ : ℕ)
    (input : Vector (Expression (F p)) (4 * k)) (m : ℕ) :
    Fin.foldl m (fun acc (i : Fin m) =>
      stateVarStep deg diag (i₀ + i.val * (deg.witnessCount + 1)) acc) input =
      stateVar deg diag i₀ input m := by
  induction m with
  | zero => simp only [Fin.foldl_zero, stateVar]
  | succ m ih =>
    rw [Fin.foldl_succ_last, stateVar]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]

private lemma foldlAcc_eq_stateVar {k nRounds : ℕ} (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k)
    (i₀ : ℕ) (input : Vector (Expression (F p)) (4 * k)) (r : Fin nRounds) :
    Circuit.FoldlM.foldlAcc (β := Vector (Expression (F p)) (4 * k))
      i₀ (Vector.finRange nRounds)
      (fun state (round : Fin nRounds) =>
        subcircuit (InternalRound.circuit (p := p) deg diag rcs[round.val] hk) state)
      input r = stateVar deg diag i₀ input r.val := by
  simp only [Circuit.FoldlM.foldlAcc, Vector.getElem_finRange, circuit_norm, InternalRound.circuit]
  exact foldl_eq_stateVar deg diag i₀ input r.val

def Spec {k nRounds : ℕ} (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k)
    (input output : Vector (F p) (4 * k)) : Prop :=
  output = internalRounds deg diag rcs hk input

instance elaborated {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k) :
    ElaboratedCircuit (F p) (fields (4 * k)) (fields (4 * k))
      (main (p := p) deg diag rcs hk) := by
  elaborate_circuit_with {
    localLength _ := nRounds * (deg.witnessCount + 1)
    output input i₀ := stateVar deg diag i₀ input nRounds
  } using by
    have hpos : nRounds > 0 := NeZero.pos nRounds
    simp only [circuit_norm, hpos]
    intro input i₀
    exact foldl_eq_stateVar deg diag i₀ input nRounds

theorem soundness {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k) :
    Soundness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg diag rcs hk) (fun _ => True) (Spec deg diag rcs hk) := by
  circuit_proof_start [InternalRound.Spec]
  let states : ℕ → Vector (F p) (4 * k) := fun r =>
    eval env (stateVar deg diag i₀ input_var r)
  have hRound : ∀ (r : ℕ) (hr : r < nRounds),
      states (r + 1) = internalRound deg diag rcs[r] hk (states r) := by
    intro r hr
    have hStep := h_holds ⟨r, hr⟩
    rw [foldlAcc_eq_stateVar] at hStep
    simp only [InternalRound.circuit, circuit_norm] at hStep
    simp only [states, stateVar, stateVarStep, circuit_norm]
    exact hStep
  have hFinal := eq_foldl_of_succ
    (fun s (r : Fin nRounds) => internalRound deg diag rcs[r.val] hk s)
    states hRound
  simp only [states, stateVar, h_input] at hFinal
  exact ⟨hFinal, fun _ => Or.inl rfl⟩

theorem completeness {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k) :
    Completeness (F p) (Input := fields (4 * k)) (Output := fields (4 * k))
      (main deg diag rcs hk) (fun _ => True) := by
  circuit_proof_start [InternalRound.circuit]

def circuit {k nRounds : ℕ} [NeZero nRounds] (deg : SboxDegree)
    (diag : Vector ℕ (4 * k)) (rcs : Vector ℕ nRounds) (hk : 0 < k) :
    FormalCircuit (F p) (fields (4 * k)) (fields (4 * k)) where
  main := main deg diag rcs hk
  elaborated := elaborated deg diag rcs hk
  Spec := Spec deg diag rcs hk
  soundness := soundness deg diag rcs hk
  completeness := completeness deg diag rcs hk
  computableWitnesses := by
    have hpos : nRounds > 0 := NeZero.pos nRounds
    cases deg <;> computable_witnesses [hpos, dite_true, Nat.add_zero, Nat.succ_eq_add_one,
      add_one_mul, SboxDegree.witnessCount]

end ApplyInternalRounds

end Gadgets.Poseidon2
