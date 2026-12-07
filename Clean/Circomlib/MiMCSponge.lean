module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Specs.MiMC

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/mimcsponge.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## MiMCFeistel (`mimcsponge.circom`) -/

namespace MiMCFeistel

/- Single round of `MiMCFeistel`: computes `(xR + t^5, xL)` for non-final rounds
and `(xL, xR + t^5)` for the final round, where `t = k + xL + ci`. -/
namespace Round

structure Inputs (F : Type) where
  xL : F
  xR : F
  k : F
deriving ProvableStruct

def main (isZeroConst : Bool) (ci : F p) (isLast : Bool)
    (input : Var Inputs (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let t := if isZeroConst then input.k + input.xL else input.k + input.xL + Expression.const ci
  let t2 <== t * t
  let t4 <== t2 * t2
  let xLOut <== if isLast then input.xL else input.xR + t4 * t
  let xROut <== if isLast then input.xR + t4 * t else input.xL
  return (xLOut, xROut)

def Spec (isZeroConst : Bool) (ci : F p) (isLast : Bool)
    (input : Inputs (F p)) (output : F p × F p) : Prop :=
  let t := input.k + input.xL + (if isZeroConst then 0 else ci)
  let a := input.xR + t ^ 5
  output = if isLast then (input.xL, a) else (a, input.xL)

instance elaborated (isZeroConst : Bool) (ci : F p) (isLast : Bool) :
    ElaboratedCircuit (F p) Inputs fieldPair (main isZeroConst ci isLast) := by
  elaborate_circuit_with {
    localLength _ := 4
    output _ i₀ := (var { index := i₀ + 2 }, var { index := i₀ + 3 })
  } using by
    cases isZeroConst <;> cases isLast <;> simp only [circuit_norm]

theorem soundness (isZeroConst : Bool) (ci : F p) (isLast : Bool) :
    Soundness (F p) (main isZeroConst ci isLast) (fun _ => True) (Spec isZeroConst ci isLast) := by
  cases isZeroConst <;> cases isLast <;> (
    circuit_proof_start
    obtain ⟨ht2, ht4, hL, hR⟩ := h_holds
    simp only [Prod.mk.injEq]
    rw [hL, hR, ht4, ht2]
    constructor <;> ring)

theorem completeness (isZeroConst : Bool) (ci : F p) (isLast : Bool) :
    Completeness (F p) (main isZeroConst ci isLast) (fun _ => True) := by
  cases isZeroConst <;> cases isLast <;> (circuit_proof_start; exact h_env)

def circuit (isZeroConst : Bool) (ci : F p) (isLast : Bool) :
    FormalCircuit (F p) Inputs fieldPair where
  main := main isZeroConst ci isLast
  elaborated := elaborated isZeroConst ci isLast
  Spec := Spec isZeroConst ci isLast
  soundness := soundness isZeroConst ci isLast
  completeness := completeness isZeroConst ci isLast
  computableWitnesses := by
    cases isZeroConst <;> cases isLast <;> computable_witnesses

end Round

structure Inputs (F : Type) where
  xLIn : F
  xRIn : F
  k : F
deriving ProvableStruct

def main {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (input : Var Inputs (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  Circuit.foldlRange nRounds (input.xLIn, input.xRIn)
    (fun state i =>
      Round.circuit (i.val == 0 || i.val + 1 == nRounds) c[i] (i.val + 1 == nRounds)
        { xL := state.1, xR := state.2, k := input.k })
    (by
      intro pair n
      simp only [circuit_norm, Round.circuit])
    ⟨4, by
      intro pair n
      simp only [circuit_norm, Round.circuit]⟩

def Spec {nRounds : ℕ} (c : Vector (F p) nRounds)
    (input : Inputs (F p)) (output : F p × F p) : Prop :=
  output = Specs.MiMC.mimcFeistel c input.xLIn input.xRIn input.k

instance elaborated {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    ElaboratedCircuit (F p) Inputs fieldPair (main c) := by
  elaborate_circuit_with {
    localLength _ := nRounds * 4
    output _ i₀ :=
      (var { index := i₀ + (nRounds - 1) * 4 + 2 },
       var { index := i₀ + (nRounds - 1) * 4 + 3 })
  } using by
    simp only [circuit_norm]

theorem soundness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    Soundness (F p) (main c) (fun _ => True) (Spec c) := by
  circuit_proof_start [Round.circuit, Round.Spec]
  obtain ⟨h0, hSucc⟩ := h_holds
  let envState : ℕ → F p × F p := fun m =>
    if m = 0 then (input_xLIn, input_xRIn)
    else (env.get (i₀ + (m - 1) * 4 + 2), env.get (i₀ + (m - 1) * 4 + 3))
  have h_inv : ∀ (m : ℕ) (_hm : m ≤ nRounds),
      envState m =
        Fin.foldl m (fun (l, r) (i : Fin m) =>
          let ci : F p := if i.val = 0 ∨ i.val + 1 = nRounds then 0 else c[i.val]'(by omega)
          let t := input_k + l + ci
          let a := r + t ^ 5
          if i.val + 1 < nRounds then (a, l) else (l, a)) (input_xLIn, input_xRIn) := by
    intro m hm
    induction m with
    | zero =>
      simp only [envState, ↓reduceIte, Fin.foldl_zero]
    | succ m ih =>
      have hm_lt : m < nRounds := by omega
      have ih' := ih (by omega)
      have hstep : envState (m + 1) =
          (let ci : F p := if ((m == 0) || (m + 1 == nRounds)) = true then 0 else c[m]'hm_lt
           let t := input_k + (envState m).1 + ci
           let a := (envState m).2 + t ^ 5
           if (m + 1 == nRounds) = true then ((envState m).1, a) else (a, (envState m).1)) := by
        cases m with
        | zero =>
          simp only [envState, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, Nat.add_zero]
          simpa [circuit_norm] using h0
        | succ m' =>
          have hs := hSucc m' hm_lt
          simp only [envState, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs ⊢
          simpa [circuit_norm] using hs
      rw [hstep, ih', Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last, Bool.or_eq_true, beq_iff_eq]
      split_ifs <;> first | omega | rfl
  have hfinal := h_inv nRounds (le_refl _)
  simp only [envState, NeZero.ne nRounds, ↓reduceIte] at hfinal
  simpa [Specs.MiMC.mimcFeistel, circuit_norm] using hfinal

theorem completeness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    Completeness (F p) (main c) (fun _ => True) := by
  circuit_proof_start [Round.circuit]

def circuit {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    FormalCircuit (F p) Inputs fieldPair where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
    computable_witnesses [Round.circuit, add_one_mul, Nat.sub_one_mul]

/-- Standard 220-round `MiMCFeistel` circuit using Keccak-derived constants reduced modulo `p`
(matches `MiMCFeistel(220)` in circomlib for BN254 and supports BLS12-381). -/
def circuit220 : FormalCircuit (F p) Inputs fieldPair :=
  circuit (Specs.MiMC.mimcSpongeConstants p)

end MiMCFeistel

/-! ## MiMCSponge (`mimcsponge.circom`) -/

namespace MiMCSponge

/- Single absorb step of `MiMCSponge`. -/
namespace AbsorbStep

structure Inputs (F : Type) where
  xIn : F
  xL : F
  xR : F
  k : F
deriving ProvableStruct

def main {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (isFirst : Bool)
    (input : Var Inputs (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  MiMCFeistel.circuit c {
    xLIn := if isFirst then input.xIn else input.xL + input.xIn
    xRIn := if isFirst then 0 else input.xR
    k := input.k
  }

def Spec {nRounds : ℕ} (c : Vector (F p) nRounds) (isFirst : Bool)
    (input : Inputs (F p)) (output : F p × F p) : Prop :=
  output =
    if isFirst then Specs.MiMC.mimcFeistel c input.xIn 0 input.k
    else Specs.MiMC.mimcFeistel c (input.xL + input.xIn) input.xR input.k

instance elaborated {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (isFirst : Bool) :
    ElaboratedCircuit (F p) Inputs fieldPair (main c isFirst) := by
  elaborate_circuit_with {
    localLength _ := nRounds * 4
    output _ i₀ :=
      (var { index := i₀ + (nRounds - 1) * 4 + 2 },
       var { index := i₀ + (nRounds - 1) * 4 + 3 })
  } using by
    cases isFirst <;> simp only [circuit_norm]

theorem soundness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (isFirst : Bool) :
    Soundness (F p) (main c isFirst) (fun _ => True) (Spec c isFirst) := by
  cases isFirst <;> (
    circuit_proof_start [MiMCFeistel.circuit, MiMCFeistel.Spec]
    exact h_holds)

theorem completeness {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (isFirst : Bool) :
    Completeness (F p) (main c isFirst) (fun _ => True) := by
  cases isFirst <;> circuit_proof_start [MiMCFeistel.circuit]

def circuit {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (isFirst : Bool) :
    FormalCircuit (F p) Inputs fieldPair where
  main := main c isFirst
  elaborated := elaborated c isFirst
  Spec := Spec c isFirst
  soundness := soundness c isFirst
  completeness := completeness c isFirst
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
    cases isFirst <;> computable_witnesses [MiMCFeistel.circuit, Nat.sub_one_mul]

end AbsorbStep

/- Absorb phase of `MiMCSponge` for `nInputs ≥ 1`. -/
namespace Absorb

structure Inputs (nInputs : ℕ) (F : Type) where
  ins : fields nInputs F
  k : F
deriving ProvableStruct

def main {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds] (c : Vector (F p) nRounds)
    (input : Var (Inputs nInputs) (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  Circuit.foldlRange nInputs ((0 : Expression (F p)), (0 : Expression (F p)))
    (fun state i =>
      AbsorbStep.circuit c (i.val == 0)
        { xIn := input.ins[i], xL := state.1, xR := state.2, k := input.k })
    (by
      intro pair n
      simp only [circuit_norm, AbsorbStep.circuit])
    ⟨nRounds * 4, by
      intro pair n
      simp only [circuit_norm, AbsorbStep.circuit]⟩

def Spec {nInputs nRounds : ℕ} (c : Vector (F p) nRounds)
    (input : Inputs nInputs (F p)) (output : F p × F p) : Prop :=
  output = Specs.MiMC.mimcSpongeAbsorb c input.ins input.k

instance elaborated {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    ElaboratedCircuit (F p) (Inputs nInputs) fieldPair (main (nInputs := nInputs) c) := by
  elaborate_circuit_with {
    localLength _ := nInputs * (nRounds * 4)
    output _ i₀ :=
      (var { index := i₀ + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2 },
       var { index := i₀ + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 3 })
  } using by
    simp only [circuit_norm]

theorem soundness {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    Soundness (F p) (main (nInputs := nInputs) c) (fun _ => True) (Spec c) := by
  circuit_proof_start [AbsorbStep.circuit, AbsorbStep.Spec]
  obtain ⟨h0, hSucc⟩ := h_holds
  let envState : ℕ → F p × F p := fun m =>
    if m = 0 then (0, 0)
    else (env.get (i₀ + (m - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2),
          env.get (i₀ + (m - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 3))
  have h_in_eval : ∀ (m : ℕ) (hm : m < nInputs),
      input_var_ins[m].eval env = input_ins[m] := by
    intro m hm
    have h := congrArg (fun v => v[m]'hm) h_input.1
    simp only [eval_fields, Vector.getElem_map] at h
    exact h
  have h_inv : ∀ (m : ℕ) (_hm : m ≤ nInputs),
      envState m =
        Fin.foldl m (fun (l, r) (i : Fin m) =>
          if i.val = 0 then Specs.MiMC.mimcFeistel c (input_ins[i.val]'(by omega)) 0 input_k
          else Specs.MiMC.mimcFeistel c (l + input_ins[i.val]'(by omega)) r input_k) (0, 0) := by
    intro m hm
    induction m with
    | zero =>
      simp only [envState, ↓reduceIte, Fin.foldl_zero]
    | succ m ih =>
      have hm_lt : m < nInputs := by omega
      have ih' := ih (by omega)
      have hstep : envState (m + 1) =
          if m = 0 then Specs.MiMC.mimcFeistel c (input_ins[m]'hm_lt) 0 input_k
          else Specs.MiMC.mimcFeistel c ((envState m).1 + input_ins[m]'hm_lt) (envState m).2 input_k := by
        cases m with
        | zero =>
          simp only [envState, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, Nat.add_zero]
          simpa [h_in_eval 0 hm_lt, circuit_norm] using h0
        | succ m' =>
          have hs := hSucc m' hm_lt
          simp only [envState, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hs ⊢
          simpa [h_in_eval (m' + 1) hm_lt, circuit_norm] using hs
      rw [hstep, ih', Fin.foldl_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
  have hfinal := h_inv nInputs (le_refl _)
  simp only [envState, NeZero.ne nInputs, ↓reduceIte] at hfinal
  simpa [Specs.MiMC.mimcSpongeAbsorb, circuit_norm] using hfinal

theorem completeness {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    Completeness (F p) (main (nInputs := nInputs) c) (fun _ => True) := by
  circuit_proof_start [AbsorbStep.circuit]

def circuit {nInputs nRounds : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    FormalCircuit (F p) (Inputs nInputs) fieldPair where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    have hmul : nRounds.mul 3 + nRounds + 0 = nRounds * 4 := by
      change nRounds * 3 + nRounds + 0 = nRounds * 4; omega
    have h1 := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
    have h2 := Nat.le_mul_of_pos_left (nRounds * 4) (NeZero.pos nInputs)
    computable_witnesses [AbsorbStep.circuit, hmul, add_one_mul, Nat.sub_one_mul]

end Absorb

/- Squeeze phase of `MiMCSponge`, producing `nOutputs` outputs from state `(xL, xR)`. -/
namespace Squeeze

structure Inputs (F : Type) where
  xL : F
  xR : F
  k : F
deriving ProvableStruct

def vecCons {α : Type*} {n : ℕ} (a : α) (v : Vector α n) : Vector α (n + 1) :=
  Vector.ofFn fun i => if h : i.val = 0 then a else v[i.val - 1]'(by omega)

@[local computable_witnesses_law]
private lemma eval_vecCons {n : ℕ} (env : Environment (F p)) (a : Expression (F p))
    (v : Vector (Expression (F p)) n) :
    eval env (vecCons a v) = vecCons (a.eval env) (eval env v) := by
  ext i hi
  simp only [eval_fields, Vector.getElem_map, vecCons, Vector.getElem_ofFn]
  split_ifs <;> rfl

def squeezeLen (nRounds : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => (m + 1) * (nRounds * 4)

def squeezeOut (nRounds nOutputs : ℕ) (xL : Expression (F p)) (i₀ : ℕ) :
    Vector (Expression (F p)) nOutputs :=
  Vector.mapFinRange nOutputs fun i =>
    if i.val = 0 then xL
    else var { index := i₀ + (i.val - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2 }

def Spec {nRounds : ℕ} (c : Vector (F p) nRounds) (nOutputs : ℕ)
    (input : Inputs (F p)) (output : Vector (F p) nOutputs) : Prop :=
  output = Vector.mapFinRange nOutputs fun i =>
    (Specs.MiMC.mimcSpongeState c input.k (input.xL, input.xR) i.val).1

private lemma mimcSpongeState_succ {nRounds : ℕ} (c : Vector (F p) nRounds) (k : F p)
    (s0 : F p × F p) (j : ℕ) :
    Specs.MiMC.mimcSpongeState c k s0 (j + 1) =
      Specs.MiMC.mimcSpongeState c k (Specs.MiMC.mimcFeistel c s0.1 s0.2 k) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change Specs.MiMC.mimcFeistel c
      (Specs.MiMC.mimcSpongeState c k s0 (j + 1)).1
      (Specs.MiMC.mimcSpongeState c k s0 (j + 1)).2 k = _
    rw [ih]
    rfl

omit [Fact (Nat.Prime p)] in
private lemma vecCons_squeezeOut (nRounds m : ℕ) (xL : Expression (F p)) (i₀ : ℕ) :
    vecCons xL (squeezeOut nRounds (m + 1)
      (var { index := i₀ + (nRounds - 1) * 4 + 2 }) (i₀ + nRounds * 4)) =
      squeezeOut nRounds (m + 2) xL i₀ := by
  apply Vector.ext
  intro i hi
  simp only [vecCons, squeezeOut, Vector.getElem_ofFn, Vector.getElem_mapFinRange]
  cases i with
  | zero => simp
  | succ j =>
    simp only [Nat.add_one_ne_zero, ↓reduceDIte, ↓reduceIte, Nat.add_sub_cancel]
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      congr 1; congr 1; ring

private lemma squeezeOut_index_lt (nRounds nOutputs i : ℕ) [NeZero nRounds]
    (hi0 : i ≠ 0) (hi : i < nOutputs) :
    (i - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2 < squeezeLen nRounds nOutputs := by
  have h4 : 4 ≤ nRounds * 4 := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
  have hsub := Nat.sub_one_mul nRounds 4
  match nOutputs with
  | 0 => omega
  | 1 => omega
  | m + 2 =>
    simp only [squeezeLen]
    have hle : i - 1 ≤ m := by omega
    have hmul : (i - 1) * (nRounds * 4) ≤ m * (nRounds * 4) := Nat.mul_le_mul_right _ hle
    have hsucc : (m + 1) * (nRounds * 4) = m * (nRounds * 4) + nRounds * 4 := by ring
    omega

@[instance_reducible]
def squeezeStepElaborated {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (m : ℕ)
    (f : FormalCircuit (F p) Inputs (fields (m + 1)))
    (hLen : ∀ x, f.localLength x = squeezeLen nRounds (m + 1))
    (hOut : ∀ x i₀, f.output x i₀ = squeezeOut nRounds (m + 1) x.xL i₀)
    (hGuar : f.channelsWithGuarantees = []) :
    ElaboratedCircuit (F p) Inputs (fields (m + 2)) (fun (x : Var Inputs (F p)) => do
      let next ← MiMCFeistel.circuit c { xLIn := x.xL, xRIn := x.xR, k := x.k }
      let rest ← f { xL := next.1, xR := next.2, k := x.k }
      return vecCons x.xL rest) where
  localLength _ := squeezeLen nRounds (m + 2)
  output x i₀ := squeezeOut nRounds (m + 2) x.xL i₀
  localLength_eq x n := by
    simp only [circuit_norm, MiMCFeistel.circuit, hLen]
    cases m <;> simp only [squeezeLen] <;> ring
  output_eq x n := by
    simp only [circuit_norm, MiMCFeistel.circuit, hOut, vecCons_squeezeOut]
  subcircuitsConsistent x n := by
    simp only [circuit_norm, MiMCFeistel.circuit]
  channelsLawful := by
    simp only [circuit_norm, MiMCFeistel.circuit, hGuar]

def circuitWithLayout {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) :
    (nOutputs : ℕ) →
      { f : FormalCircuit (F p) Inputs (fields nOutputs) //
        f.Spec = Spec c nOutputs ∧
        f.Assumptions = (fun _ => True) ∧
        (∀ x, f.localLength x = squeezeLen nRounds nOutputs) ∧
        (∀ x i₀, f.output x i₀ = squeezeOut nRounds nOutputs x.xL i₀) ∧
        f.channelsWithRequirements = [] ∧
        f.channelsWithGuarantees = [] }
  | 0 =>
    let f : FormalCircuit (F p) Inputs (fields 0) := {
      main := fun _ => return #v[]
      elaborated := by
        elaborate_circuit_with {
          localLength _ := 0
          output x i₀ := squeezeOut nRounds 0 x.xL i₀
        } using by
          refine ⟨?_, ?_, ?_⟩
          · intro _; simp [circuit_norm]
          · intro _ _; apply Vector.ext; intro i hi; omega
          · simp [circuit_norm]
      Spec := Spec c 0
      soundness := by
        circuit_proof_start
        apply Vector.ext
        intro i hi
        omega
      completeness := by
        circuit_proof_start
      computableWitnesses := by
        computable_witnesses [squeezeOut]
    }
    ⟨f, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | 1 =>
    let f : FormalCircuit (F p) Inputs (fields 1) := {
      main := fun input => return #v[input.xL]
      elaborated := by
        elaborate_circuit_with {
          localLength _ := 0
          output x i₀ := squeezeOut nRounds 1 x.xL i₀
        } using by
          refine ⟨?_, ?_, ?_⟩
          · intro _; simp [circuit_norm]
          · intro x i₀; apply Vector.ext; intro i hi
            have : i = 0 := by omega
            subst this; simp [squeezeOut, circuit_norm]
          · simp [circuit_norm]
      Spec := Spec c 1
      soundness := by
        circuit_proof_start
        apply Vector.ext
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simp only [squeezeOut, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange,
          ↓reduceIte, Specs.MiMC.mimcSpongeState]
        exact h_input.1
      completeness := by
        circuit_proof_start
      computableWitnesses := by
        computable_witnesses [squeezeOut]
    }
    ⟨f, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | m + 2 =>
    let ⟨restCircuit, hSpec, hAssump, hLen, hOut, hCh, hGuar⟩ := circuitWithLayout c (m + 1)
    let stepMain : Var Inputs (F p) → Circuit (F p) (Var (fields (m + 2)) (F p)) := fun input => do
      let next ← MiMCFeistel.circuit c { xLIn := input.xL, xRIn := input.xR, k := input.k }
      let rest ← restCircuit { xL := next.1, xR := next.2, k := input.k }
      return vecCons input.xL rest
    let elabInst : ElaboratedCircuit (F p) Inputs (fields (m + 2)) stepMain :=
      squeezeStepElaborated c m restCircuit hLen hOut hGuar
    let f : FormalCircuit (F p) Inputs (fields (m + 2)) := {
      main := stepMain
      elaborated := elabInst
      Spec := Spec c (m + 2)
      requirementsChannelsLawful := by
        dsimp only [stepMain, elabInst]
        simp only [circuit_norm, MiMCFeistel.circuit, hCh]
      soundness := by
        rintro i₀ env ⟨iv_xL, iv_xR, iv_k⟩ ⟨in_xL, in_xR, in_k⟩ h_input _h_assump h_holds
        simp only [circuit_norm] at h_input
        obtain ⟨hxL, hxR, hk⟩ := h_input
        simp only [Spec]
        simp only [stepMain, circuit_norm, MiMCFeistel.circuit, MiMCFeistel.Spec,
          hSpec, hAssump, hOut, hxL, hxR, hk] at h_holds
        obtain ⟨hnext, hrest⟩ := h_holds
        simp only [Spec] at hrest
        constructor
        · change eval env (squeezeOut nRounds (m + 2) iv_xL i₀) = _
          apply Vector.ext
          intro idx hidx
          simp only [squeezeOut, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
          cases idx with
          | zero =>
            simp only [↓reduceIte, Specs.MiMC.mimcSpongeState]
            exact hxL
          | succ j =>
            simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Expression.eval]
            have hrest_j := congrArg (fun v => v[j]'(by omega)) hrest
            simp only [squeezeOut, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange] at hrest_j
            rw [mimcSpongeState_succ, ← hnext]
            cases j with
            | zero =>
              simp only [↓reduceIte, zero_mul, Nat.add_zero] at hrest_j ⊢
              exact hrest_j
            | succ j' =>
              simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hrest_j
              have hidx_eq : i₀ + (j' + 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2 =
                  i₀ + nRounds * 4 + j' * (nRounds * 4) + (nRounds - 1) * 4 + 2 := by ring
              rw [hidx_eq]
              exact hrest_j
        · simp only [stepMain, circuit_norm, MiMCFeistel.circuit, hCh, hAssump]
      completeness := by
        dsimp only [stepMain, elabInst]
        circuit_proof_start [MiMCFeistel.circuit, hAssump, hLen, hOut, squeezeStepElaborated]
      computableWitnesses := by
        rintro n ⟨input_xL, input_xR, input_k⟩ env env'
        have h4 : 4 ≤ nRounds * 4 := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
        constructor
        · simp only [stepMain, circuit_norm, MiMCFeistel.circuit]
          refine ⟨?_, ?_⟩
          · intro h_in
            apply FormalCircuit.toSubcircuit_computableWitnesses (MiMCFeistel.circuit c) rfl
            intro _
            simpa [circuit_norm] using h_in
          · intro h_in
            apply FormalCircuit.toSubcircuit_computableWitnesses restCircuit rfl
            intro h_agrees
            have hL : env.get (n + (nRounds - 1) * 4 + 2) =
                env'.get (n + (nRounds - 1) * 4 + 2) :=
              h_agrees.1 _ (by have := Nat.sub_one_mul nRounds 4; omega)
            have hR : env.get (n + (nRounds - 1) * 4 + 3) =
                env'.get (n + (nRounds - 1) * 4 + 3) :=
              h_agrees.1 _ (by have := Nat.sub_one_mul nRounds 4; omega)
            simpa [circuit_norm, h_in.2.2] using ⟨hL, hR⟩
        · intro h_in h_agrees
          dsimp only
          rw [elabInst.output_eq]
          rw [elabInst.localLength_eq] at h_agrees
          have h_ag : ProverEnvironment.AgreesBelow (n + squeezeLen nRounds (m + 2)) env env' := h_agrees
          rw [show ElaboratedCircuit.output stepMain { xL := input_xL, xR := input_xR, k := input_k } n =
            squeezeOut nRounds (m + 2) input_xL n from rfl]
          simp only [circuit_norm] at h_in
          apply Vector.ext
          intro i hi
          simp only [squeezeOut, circuit_norm, Vector.getElem_mapFinRange]
          split_ifs with hi0
          · exact h_in.1
          · exact h_ag.1 (n + (i - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2)
              (by have := squeezeOut_index_lt nRounds (m + 2) i hi0 hi; omega)
    }
    ⟨f, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl⟩

def circuit {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (nOutputs : ℕ) :
    FormalCircuit (F p) Inputs (fields nOutputs) :=
  (circuitWithLayout c nOutputs).1

lemma circuit_spec {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (nOutputs : ℕ) :
    (circuit c nOutputs).Spec = Spec c nOutputs :=
  (circuitWithLayout c nOutputs).2.1

lemma circuit_assumptions {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds) (nOutputs : ℕ) :
    (circuit c nOutputs).Assumptions = fun _ => True :=
  (circuitWithLayout c nOutputs).2.2.1

lemma circuit_localLength {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (nOutputs : ℕ) (x : Var Inputs (F p)) :
    (circuit c nOutputs).localLength x = squeezeLen nRounds nOutputs :=
  (circuitWithLayout c nOutputs).2.2.2.1 x

lemma circuit_output {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (nOutputs : ℕ) (x : Var Inputs (F p)) (i₀ : ℕ) :
    (circuit c nOutputs).output x i₀ = squeezeOut nRounds nOutputs x.xL i₀ :=
  (circuitWithLayout c nOutputs).2.2.2.2.1 x i₀

lemma circuit_channels {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (nOutputs : ℕ) :
    (circuit c nOutputs).channelsWithRequirements = [] :=
  (circuitWithLayout c nOutputs).2.2.2.2.2.1

lemma circuit_guarantees {nRounds : ℕ} [NeZero nRounds] (c : Vector (F p) nRounds)
    (nOutputs : ℕ) :
    (circuit c nOutputs).channelsWithGuarantees = [] :=
  (circuitWithLayout c nOutputs).2.2.2.2.2.2

end Squeeze

structure Inputs (nInputs : ℕ) (F : Type) where
  ins : fields nInputs F
  k : F
deriving ProvableStruct

def main {nInputs nRounds nOutputs : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds)
    (input : Var (Inputs nInputs) (F p)) : Circuit (F p) (Var (fields nOutputs) (F p)) := do
  let s0 ← Absorb.circuit c { ins := input.ins, k := input.k }
  Squeeze.circuit c nOutputs { xL := s0.1, xR := s0.2, k := input.k }

def Spec {nInputs nRounds nOutputs : ℕ} (c : Vector (F p) nRounds)
    (input : Inputs nInputs (F p)) (output : Vector (F p) nOutputs) : Prop :=
  output = Specs.MiMC.mimcSponge c input.ins input.k

instance elaborated {nInputs nRounds nOutputs : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    ElaboratedCircuit (F p) (Inputs nInputs) (fields nOutputs)
      (main (nInputs := nInputs) (nOutputs := nOutputs) c) where
  localLength _ := nInputs * (nRounds * 4) + Squeeze.squeezeLen nRounds nOutputs
  output _ i₀ := Squeeze.squeezeOut nRounds nOutputs
    (var { index := i₀ + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2 })
    (i₀ + nInputs * (nRounds * 4))
  localLength_eq x n := by
    simp only [main, circuit_norm, Absorb.circuit, Squeeze.circuit_localLength]
  output_eq x n := by
    simp only [main, circuit_norm, Absorb.circuit, Squeeze.circuit_output]
  subcircuitsConsistent x n := by
    simp only [main, circuit_norm, Absorb.circuit]
  channelsLawful := by
    simp only [main, circuit_norm, Absorb.circuit, Squeeze.circuit_guarantees]

theorem soundness {nInputs nRounds nOutputs : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    Soundness (F p) (main (nInputs := nInputs) (nOutputs := nOutputs) c)
      (fun _ => True) (Spec c) := by
  circuit_proof_start [Absorb.circuit, Absorb.Spec, Squeeze.circuit_spec, Squeeze.circuit_assumptions,
    Squeeze.Spec, Squeeze.circuit_localLength, Squeeze.circuit_output]
  obtain ⟨hs0, houts⟩ := h_holds
  rw [houts, hs0]
  rfl

theorem completeness {nInputs nRounds nOutputs : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    Completeness (F p) (main (nInputs := nInputs) (nOutputs := nOutputs) c) (fun _ => True) := by
  circuit_proof_start [Absorb.circuit, Squeeze.circuit_assumptions, Squeeze.circuit_localLength,
    Squeeze.circuit_output]

def circuit {nInputs nRounds nOutputs : ℕ} [NeZero nInputs] [NeZero nRounds]
    (c : Vector (F p) nRounds) :
    FormalCircuit (F p) (Inputs nInputs) (fields nOutputs) where
  main := main c
  elaborated := elaborated c
  Spec := Spec c
  requirementsChannelsLawful := by
    simp only [main, circuit_norm, Absorb.circuit, Squeeze.circuit_channels]
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    rintro n ⟨input_ins, input_k⟩ env env'
    have h1 : 4 ≤ nRounds * 4 := Nat.le_mul_of_pos_left 4 (NeZero.pos nRounds)
    have h2 : nRounds * 4 ≤ nInputs * (nRounds * 4) :=
      Nat.le_mul_of_pos_left (nRounds * 4) (NeZero.pos nInputs)
    have ha := Nat.sub_one_mul nInputs (nRounds * 4)
    have hb := Nat.sub_one_mul nRounds 4
    constructor
    · simp only [main, circuit_norm, Absorb.circuit]
      refine ⟨?_, ?_⟩
      · intro h_in
        apply FormalCircuit.toSubcircuit_computableWitnesses (Absorb.circuit c) rfl
        intro _
        simpa [circuit_norm] using h_in
      · intro h_in
        apply FormalCircuit.toSubcircuit_computableWitnesses (Squeeze.circuit c nOutputs) rfl
        intro h_agrees
        have hL : env.get (n + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2) =
            env'.get (n + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2) :=
          h_agrees.1 _ (by omega)
        have hR : env.get (n + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 3) =
            env'.get (n + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 3) :=
          h_agrees.1 _ (by omega)
        simpa [circuit_norm, h_in.2] using ⟨hL, hR⟩
    · intro _ h_agrees
      simp only [main, circuit_norm, Absorb.circuit, Squeeze.circuit_localLength,
        Squeeze.circuit_output, Squeeze.squeezeOut] at h_agrees ⊢
      apply Vector.ext
      intro i hi
      simp only [Vector.getElem_mapFinRange]
      split_ifs with hi0
      · exact h_agrees.1 (n + (nInputs - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2) (by omega)
      · exact h_agrees.1 (n + nInputs * (nRounds * 4) + (i - 1) * (nRounds * 4) + (nRounds - 1) * 4 + 2)
          (by have := Squeeze.squeezeOut_index_lt nRounds nOutputs i hi0 hi; omega)

/-- Standard 220-round `MiMCSponge` circuit using Keccak-derived constants reduced modulo `p`
(matches `MiMCSponge(nInputs, 220, nOutputs)` in circomlib for BN254 and supports BLS12-381). -/
def circuit220 (nInputs nOutputs : ℕ) [NeZero nInputs] :
    FormalCircuit (F p) (Inputs nInputs) (fields nOutputs) :=
  circuit (Specs.MiMC.mimcSpongeConstants p)

end MiMCSponge

end Circomlib
