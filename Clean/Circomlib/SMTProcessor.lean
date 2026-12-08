module

public import Clean.Circomlib.SMT

/-!
# Sparse Merkle Tree Processor (`smtprocessor*.circom`)

Formal specification, circuits, soundness/completeness proofs, and structured witness IR
(`computableWitnesses`) for the remaining `iden3/circomlib` SMT processor circuits:
- `SMTProcessorSM` (`smtprocessorsm.circom`)
- `SMTProcessorLevel` (`smtprocessorlevel.circom`)
- `SMTProcessor` (`smtprocessor.circom`)

Parameterized over arbitrary `SMTHashPair` (Poseidon for BN254 and BLS12-381, MiMC7 for any
prime field `F p`) and tree depth `2 ≤ nLevels ≤ nBits`.
-/

@[expose] public section

open Clean
open IsBool

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## `SMTProcessorSM` (`smtprocessorsm.circom`) & Inductive Chain -/

namespace SMTProcessorSM

structure State (F : Type) where
  top : F
  old0 : F
  bot : F
  new1 : F
  na : F
  upd : F
deriving ProvableStruct

structure Inputs (F : Type) where
  xor : F
  is0 : F
  levIns : F
  fnc0 : F
  fnc1 : F
  prev : State F
deriving ProvableStruct

/-- Pure state-transition function of `SMTProcessorSM` (`smtprocessorsm.circom`). -/
def step (xor is0 levIns fnc0 : F p) (prev : State (F p)) : State (F p) :=
  let aux1 := prev.top * levIns
  let aux2 := aux1 * fnc0
  let st_top := prev.top - aux1
  let st_old0 := aux2 * is0
  let st_new1 := (aux2 - st_old0 + prev.bot) * xor
  let st_bot := (1 - xor) * (aux2 - st_old0 + prev.bot)
  let st_upd := aux1 - aux2
  let st_na := prev.new1 + prev.old0 + prev.na + prev.upd
  ⟨st_top, st_old0, st_bot, st_new1, st_na, st_upd⟩

def main (input : Var Inputs (F p)) : Circuit (F p) (Var State (F p)) := do
  let aux1 <== input.prev.top * input.levIns
  let aux2 <== aux1 * input.fnc0
  let st_top <== input.prev.top - aux1
  let st_old0 <== aux2 * input.is0
  let st_new1 <== (aux2 - st_old0 + input.prev.bot) * input.xor
  let st_bot <== (1 - input.xor) * (aux2 - st_old0 + input.prev.bot)
  let st_upd <== aux1 - aux2
  let st_na <== input.prev.new1 + input.prev.old0 + input.prev.na + input.prev.upd
  return ⟨st_top, st_old0, st_bot, st_new1, st_na, st_upd⟩

def Spec (input : Inputs (F p)) (output : State (F p)) : Prop :=
  output = step input.xor input.is0 input.levIns input.fnc0 input.prev

instance elaborated : ElaboratedCircuit (F p) Inputs State (main (p := p)) := by
  elaborate_circuit

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start [step]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h_holds
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, and_self]

theorem completeness : Completeness (F p) (main (p := p)) (fun _ => True) := by
  circuit_proof_start
  exact h_env

def circuit : FormalCircuit (F p) Inputs State where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by computable_witnesses

end SMTProcessorSM

/- Inductive chain of `k` `SMTProcessorSM` steps with closed-form layout (`8 * k` witnesses). -/
namespace SMTProcessorSMChain

structure Inputs (k : ℕ) (F : Type) where
  is0 : F
  fnc0 : F
  fnc1 : F
  xors : Vector F k
  levIns : Vector F k
  init : SMTProcessorSM.State F
deriving ProvableStruct

structure Outputs (k : ℕ) (F : Type) where
  states : Vector (SMTProcessorSM.State F) k
  last : SMTProcessorSM.State F
deriving ProvableStruct

/-- Pure final state after running `SMTProcessorSM` over `k` levels. -/
def runLast : {k : ℕ} → F p → F p → Vector (F p) k → Vector (F p) k →
    SMTProcessorSM.State (F p) → SMTProcessorSM.State (F p)
  | 0, _, _, _, _, init => init
  | m + 1, is0, fnc0, xors, levIns, init =>
    SMTProcessorSM.step xors[m] is0 levIns[m] fnc0
      (runLast is0 fnc0 (initVec xors) (initVec levIns) init)

/-- Pure vector of all `k` states produced by running `SMTProcessorSM`. -/
def runStates : {k : ℕ} → F p → F p → Vector (F p) k → Vector (F p) k →
    SMTProcessorSM.State (F p) → Vector (SMTProcessorSM.State (F p)) k
  | 0, _, _, _, _, _ => #v[]
  | m + 1, is0, fnc0, xors, levIns, init =>
    let px := initVec xors
    let pl := initVec levIns
    (runStates is0 fnc0 px pl init).push
      (SMTProcessorSM.step xors[m] is0 levIns[m] fnc0 (runLast is0 fnc0 px pl init))

def Spec (k : ℕ) (inp : Inputs k (F p)) (out : Outputs k (F p)) : Prop :=
  out.states = runStates inp.is0 inp.fnc0 inp.xors inp.levIns inp.init ∧
  out.last = runLast inp.is0 inp.fnc0 inp.xors inp.levIns inp.init

def stepStateExpr (base : ℕ) : Var SMTProcessorSM.State (F p) :=
  ⟨var { index := base + 2 }, var { index := base + 3 }, var { index := base + 5 },
   var { index := base + 4 }, var { index := base + 7 }, var { index := base + 6 }⟩

def lastStateExpr (k : ℕ) (init : Var SMTProcessorSM.State (F p)) (i₀ : ℕ) :
    Var SMTProcessorSM.State (F p) :=
  match k with
  | 0 => init
  | m + 1 => stepStateExpr (i₀ + 8 * m)

def outFn (k : ℕ) (inp : Var (Inputs k) (F p)) (i₀ : ℕ) : Var (Outputs k) (F p) :=
  ⟨Vector.mapRange k fun j => stepStateExpr (i₀ + 8 * j), lastStateExpr k inp.init i₀⟩

namespace Base

def main (inp : Var (Inputs 0) (F p)) : Circuit (F p) (Var (Outputs 0) (F p)) :=
  pure ⟨#v[], inp.init⟩

instance elaborated : ElaboratedCircuit (F p) (Inputs 0) (Outputs 0) (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 0
    output := outFn 0
  } using by
    refine ⟨fun _ => rfl, fun _ _ => ?_, List.Subset.refl _⟩
    dsimp only [outFn, lastStateExpr]
    congr 1

def bundle : NormCircuit p (Inputs 0) (Outputs 0) (fun _ => True) (Spec 0) 0 (outFn 0) where
  fc := {
    main := main
    elaborated := elaborated
    Spec := Spec 0
    soundness := by
      circuit_proof_start [Spec, outFn, lastStateExpr, runStates, runLast]
      rfl
    completeness := by circuit_proof_start
    computableWitnesses := by computable_witnesses [outFn, lastStateExpr]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Base

namespace Step

def main (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (8 * m) (outFn m))
    (inp : Var (Inputs (m + 1)) (F p)) : Circuit (F p) (Var (Outputs (m + 1)) (F p)) := do
  let prevOut ← prev.toFormalCircuit
    ⟨inp.is0, inp.fnc0, inp.fnc1, initVec inp.xors, initVec inp.levIns, inp.init⟩
  let nextSt ← SMTProcessorSM.circuit
    ⟨inp.xors[m], inp.is0, inp.levIns[m], inp.fnc0, inp.fnc1, prevOut.last⟩
  return ⟨prevOut.states.push nextSt, nextSt⟩

instance elaborated (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (8 * m) (outFn m)) :
    ElaboratedCircuit (F p) (Inputs (m + 1)) (Outputs (m + 1)) (main m prev) := by
  elaborate_circuit_with {
    localLength _ := 8 * (m + 1)
    output := outFn (m + 1)
  } using by
    refine ⟨fun _ => by change 8 * m + 8 = 8 * (m + 1); omega, fun inp i₀ => ?_, List.Subset.refl _⟩
    change (⟨(Vector.mapRange m fun j => stepStateExpr (i₀ + 8 * j)).push
        (stepStateExpr (i₀ + 8 * m)), stepStateExpr (i₀ + 8 * m)⟩ :
        Var (Outputs (m + 1)) (F p)) = outFn (m + 1) inp i₀
    rfl

theorem soundness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (8 * m) (outFn m)) :
    Soundness (F p) (main m prev) (fun _ => True) (Spec (m + 1)) := by
  circuit_proof_start [SMTProcessorSM.circuit, SMTProcessorSM.Spec,
    outFn, stepStateExpr, lastStateExpr, runStates, runLast]
  obtain ⟨⟨hprevS, hprevL⟩, hstep⟩ := h_holds
  dsimp only at hprevS hprevL
  have hinitX : eval env (initVec input_var_xors) = initVec input_xors := by
    rw [eval_initVec, h_input.2.2.2.1]
  have hinitL : eval env (initVec input_var_levIns) = initVec input_levIns := by
    rw [eval_initVec, h_input.2.2.2.2.1]
  rw [hinitX, hinitL] at hprevS hprevL
  rw [hprevL] at hstep
  refine ⟨?_, hstep⟩
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_push, Vector.getElem_mapRange]
  by_cases hlt : i < m
  · simp only [hlt, ↓reduceDIte]
    have hi' := congrArg (fun v => v[i]'hlt) hprevS
    simp only [Vector.getElem_mapRange] at hi'
    exact hi'
  · simp only [hlt, ↓reduceDIte]
    have him : i = m := by omega
    subst him
    exact hstep

theorem completeness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (8 * m) (outFn m)) :
    Completeness (F p) (main m prev) (fun _ => True) := by
  circuit_proof_start [SMTProcessorSM.circuit]

def bundle (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (8 * m) (outFn m)) :
    NormCircuit p (Inputs (m + 1)) (Outputs (m + 1)) (fun _ => True) (Spec (m + 1))
      (8 * (m + 1)) (outFn (m + 1)) where
  fc := {
    main := main m prev
    elaborated := elaborated m prev
    Spec := Spec (m + 1)
    soundness := soundness m prev
    completeness := completeness m prev
    computableWitnesses := by
      have hmul0 : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
      cases m with
      | zero =>
        computable_witnesses [NormCircuit.toFormalCircuit,
          initVec, outFn, lastStateExpr, stepStateExpr, hmul0]
      | succ m' =>
        computable_witnesses [NormCircuit.toFormalCircuit,
          initVec, outFn, lastStateExpr, stepStateExpr, hmul0]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundle : (k : ℕ) →
    NormCircuit p (Inputs k) (Outputs k) (fun _ => True) (Spec k) (8 * k) (outFn k)
  | 0 => Base.bundle
  | m + 1 => Step.bundle m (circuitBundle m)

def circuit (k : ℕ) : FormalCircuit (F p) (Inputs k) (Outputs k) :=
  (circuitBundle k).toFormalCircuit

end SMTProcessorSMChain

/-! ## `SMTProcessorLevel` (`smtprocessorlevel.circom`) & Bottom-Up Fold -/

namespace SMTProcessorLevel

structure Inputs (F : Type) where
  st : SMTProcessorSM.State F
  sibling : F
  old1leaf : F
  new1leaf : F
  newlrbit : F
  oldChild : F
  newChild : F
deriving ProvableStruct

structure Outputs (F : Type) where
  oldRoot : F
  newRoot : F
deriving ProvableStruct

/-- Pure single-level transition for `(oldRoot, newRoot)`. -/
def evalLevel (H2 : F p → F p → F p) (st : SMTProcessorSM.State (F p))
    (sibling old1leaf new1leaf newlrbit oldChild newChild : F p) : Outputs (F p) :=
  let oldR := old1leaf * (st.bot + st.new1 + st.upd) +
    smtHashLR H2 newlrbit oldChild sibling * st.top
  let newL := newChild * (st.top + st.bot) + new1leaf * st.new1
  let newR_in := sibling * st.top + old1leaf * st.new1
  let newR := smtHashLR H2 newlrbit newL newR_in * (st.top + st.bot + st.new1) +
    new1leaf * (st.old0 + st.upd)
  ⟨oldR, newR⟩

def main (hash : SMTHashPair p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let oldSw ← Switcher.circuit ⟨input.newlrbit, input.oldChild, input.sibling⟩
  let oldHash ← hash.hash2Circuit (oldSw.outL, oldSw.outR)
  let aux0 <== input.old1leaf * (input.st.bot + input.st.new1 + input.st.upd)
  let oldRoot <== aux0 + oldHash * input.st.top
  let aux1 <== input.newChild * (input.st.top + input.st.bot)
  let newL <== aux1 + input.new1leaf * input.st.new1
  let aux2 <== input.sibling * input.st.top
  let newR <== aux2 + input.old1leaf * input.st.new1
  let newSw ← Switcher.circuit ⟨input.newlrbit, newL, newR⟩
  let newHash ← hash.hash2Circuit (newSw.outL, newSw.outR)
  let aux3 <== newHash * (input.st.top + input.st.bot + input.st.new1)
  let newRoot <== aux3 + input.new1leaf * (input.st.old0 + input.st.upd)
  return ⟨oldRoot, newRoot⟩

def Assumptions (input : Inputs (F p)) : Prop :=
  IsBool input.newlrbit

def Spec (H2 : F p → F p → F p) (input : Inputs (F p)) (out : Outputs (F p)) : Prop :=
  out = evalLevel H2 input.st input.sibling input.old1leaf input.new1leaf
    input.newlrbit input.oldChild input.newChild

instance elaborated (hash : SMTHashPair p) :
    ElaboratedCircuit (F p) Inputs Outputs (main hash) := by
  elaborate_circuit_with {
    localLength _ := 2 * hash.len2 + 14
    output _ i₀ :=
      ⟨var { index := i₀ + (3 + hash.len2 + 1) },
       var { index := i₀ + (2 * hash.len2 + 13) }⟩
  } using by
    refine ⟨fun _ => ?_, fun _ i₀ => ?_, List.Subset.refl _⟩
    · simp +arith only [circuit_norm]
    · simp +arith only [circuit_norm]

theorem soundness (hash : SMTHashPair p) :
    Soundness (F p) (main hash) Assumptions (Spec hash.h2) := by
  circuit_proof_start [Switcher.circuit, SMTHashPair.hash2Circuit, evalLevel, smtHashLR]
  obtain ⟨hOldSw, hOldH, ha0, hOldR, ha1, hNewL, ha2, hNewR, hNewSw, hNewH, ha3, hNewR_out⟩ :=
    h_holds
  obtain ⟨hOL, hOR⟩ := hOldSw h_assumptions
  rw [hOL, hOR] at hOldH
  obtain ⟨hNL, hNR⟩ := hNewSw h_assumptions
  rw [hNL, hNR] at hNewH
  have hiOld : i₀ + (3 + hash.len2 + 1) = i₀ + 3 + hash.len2 + 1 := by omega
  have hiNew : i₀ + (2 * hash.len2 + 13) =
      i₀ + 3 + hash.len2 + 1 + 1 + 1 + 1 + 1 + 1 + 3 + hash.len2 + 1 := by omega
  rw [hiOld, hiNew, hOldR, ha0, hOldH, hNewR_out, ha3, hNewH, hNewL, ha1, hNewR, ha2]
  rcases h_assumptions with h0 | h0 <;> simp [h0]

theorem completeness (hash : SMTHashPair p) :
    Completeness (F p) (main hash) Assumptions := by
  circuit_proof_start [Switcher.circuit, SMTHashPair.hash2Circuit]
  obtain ⟨_, _, h2, h3, h4, h5, h6, h7, _, _, h10, h11⟩ := h_env
  exact ⟨h_assumptions, h2, h3, h4, h5, h6, h7, h_assumptions, h10, h11⟩

def circuit (hash : SMTHashPair p) : FormalCircuit (F p) Inputs Outputs where
  main := main hash
  elaborated := elaborated hash
  Assumptions := Assumptions
  Spec := Spec hash.h2
  soundness := soundness hash
  completeness := completeness hash
  computableWitnesses := by
    have hlt2 : hash.outIdx2 < hash.len2 := hash.outIdx2_lt
    computable_witnesses [Switcher.circuit, SMTHashPair.hash2Circuit]

end SMTProcessorLevel

/- Bottom-up fold of `SMTProcessorLevel` from depth `nLevels - 1` down to `0`. -/
namespace SMTProcessorLevelLoop

structure Inputs (k : ℕ) (F : Type) where
  states : Vector (SMTProcessorSM.State F) k
  siblings : Vector F k
  newlrbits : Vector F k
  old1leaf : F
  new1leaf : F
deriving ProvableStruct

/-- Pure bottom-up evaluation of `SMTProcessorLevel` over `m` levels from bottom (`k - 1` up to `k - m`). -/
def evalBottomUp (H2 : F p → F p → F p) {k : ℕ}
    (states : Vector (SMTProcessorSM.State (F p)) k)
    (siblings newlrbits : Vector (F p) k) (old1leaf new1leaf : F p) :
    ℕ → SMTProcessorLevel.Outputs (F p)
  | 0 => ⟨0, 0⟩
  | m + 1 =>
    let child := evalBottomUp H2 states siblings newlrbits old1leaf new1leaf m
    if h : k - 1 - m < k then
      let i := k - 1 - m
      SMTProcessorLevel.evalLevel H2 (states[i]'h) (siblings[i]'h)
        old1leaf new1leaf (newlrbits[i]'h) child.oldRoot child.newRoot
    else child

def Assumptions {k : ℕ} (inp : Inputs k (F p)) : Prop :=
  ∀ i (_ : i < k), IsBool inp.newlrbits[i]

def SpecAt (H2 : F p → F p → F p) {n : ℕ} (k : ℕ) (inp : Inputs n (F p))
    (out : SMTProcessorLevel.Outputs (F p)) : Prop :=
  out = evalBottomUp H2 inp.states inp.siblings inp.newlrbits inp.old1leaf inp.new1leaf k

def Spec (H2 : F p → F p → F p) {k : ℕ} (inp : Inputs k (F p))
    (out : SMTProcessorLevel.Outputs (F p)) : Prop :=
  SpecAt H2 k inp out

def outExpr (hash : SMTHashPair p) (k : ℕ) (i₀ : ℕ) :
    Var SMTProcessorLevel.Outputs (F p) :=
  match k with
  | 0 => ⟨0, 0⟩
  | m + 1 =>
    ⟨var { index := i₀ + m * (2 * hash.len2 + 14) + (3 + hash.len2 + 1) },
     var { index := i₀ + m * (2 * hash.len2 + 14) + (2 * hash.len2 + 13) }⟩

def outFn (hash : SMTHashPair p) (n k : ℕ) (_ : Var (Inputs n) (F p)) (i₀ : ℕ) :
    Var SMTProcessorLevel.Outputs (F p) :=
  outExpr hash k i₀

namespace Base

def main (n : ℕ) (_ : Var (Inputs n) (F p)) :
    Circuit (F p) (Var SMTProcessorLevel.Outputs (F p)) :=
  pure ⟨0, 0⟩

instance elaborated (n : ℕ) :
    ElaboratedCircuit (F p) (Inputs n) SMTProcessorLevel.Outputs (main (p := p) n) := by
  elaborate_circuit_with {
    localLength _ := 0
    output _ _ := ⟨0, 0⟩
  } using by
    refine ⟨fun _ => rfl, fun _ _ => rfl, List.Subset.refl _⟩

def bundle (hash : SMTHashPair p) (n : ℕ) :
    NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 0)
      (0 * (2 * hash.len2 + 14)) (outFn hash n 0) where
  fc := {
    main := main n
    elaborated := elaborated n
    Assumptions := Assumptions
    Spec := SpecAt hash.h2 0
    soundness := by circuit_proof_start [SpecAt, outFn, outExpr, evalBottomUp]
    completeness := by circuit_proof_start
    computableWitnesses := by computable_witnesses [outFn, outExpr]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := (Nat.zero_mul _).symm
  output_eq _ _ := rfl

end Base

namespace Step

def main (hash : SMTHashPair p) (n m : ℕ) (hm : m < n)
    (prev : NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 m)
      (m * (2 * hash.len2 + 14)) (outFn hash n m))
    (inp : Var (Inputs n) (F p)) :
    Circuit (F p) (Var SMTProcessorLevel.Outputs (F p)) := do
  let child ← prev.toFormalCircuit inp
  let idx := n - 1 - m
  have hidx : idx < n := by omega
  SMTProcessorLevel.circuit hash
    ⟨inp.states[idx]'hidx, inp.siblings[idx]'hidx, inp.old1leaf, inp.new1leaf,
      inp.newlrbits[idx]'hidx, child.oldRoot, child.newRoot⟩

instance elaborated (hash : SMTHashPair p) (n m : ℕ) (hm : m < n)
    (prev : NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 m)
      (m * (2 * hash.len2 + 14)) (outFn hash n m)) :
    ElaboratedCircuit (F p) (Inputs n) SMTProcessorLevel.Outputs (main hash n m hm prev) := by
  elaborate_circuit_with {
    localLength _ := (m + 1) * (2 * hash.len2 + 14)
    output := outFn hash n (m + 1)
  } using by
    refine ⟨fun _ => ?_, fun _ i₀ => ?_, List.Subset.refl _⟩
    · change m * (2 * hash.len2 + 14) + (2 * hash.len2 + 14) =
        (m + 1) * (2 * hash.len2 + 14)
      ring
    · rfl

theorem soundness (hash : SMTHashPair p) (n m : ℕ) (hm : m < n)
    (prev : NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 m)
      (m * (2 * hash.len2 + 14)) (outFn hash n m)) :
    Soundness (F p) (main hash n m hm prev) Assumptions (SpecAt hash.h2 (m + 1)) := by
  circuit_proof_start [SMTProcessorLevel.circuit, SMTProcessorLevel.Assumptions,
    SMTProcessorLevel.Spec, SpecAt, outFn, outExpr, evalBottomUp]
  obtain ⟨hprev, hlev⟩ := h_holds
  have hidx : n - 1 - m < n := by omega
  have hprev' := hprev h_assumptions
  have hlev' := hlev (h_assumptions (n - 1 - m) hidx)
  simp only [hidx, ↓reduceDIte]
  rw [hlev', hprev']

theorem completeness (hash : SMTHashPair p) (n m : ℕ) (hm : m < n)
    (prev : NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 m)
      (m * (2 * hash.len2 + 14)) (outFn hash n m)) :
    Completeness (F p) (main hash n m hm prev) Assumptions := by
  circuit_proof_start [SMTProcessorLevel.circuit, SMTProcessorLevel.Assumptions]
  exact ⟨h_assumptions, h_assumptions (n - 1 - m) (by omega)⟩

def bundle (hash : SMTHashPair p) (n m : ℕ) (hm : m < n)
    (prev : NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 m)
      (m * (2 * hash.len2 + 14)) (outFn hash n m)) :
    NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 (m + 1))
      ((m + 1) * (2 * hash.len2 + 14)) (outFn hash n (m + 1)) where
  fc := {
    main := main hash n m hm prev
    elaborated := elaborated hash n m hm prev
    Assumptions := Assumptions
    Spec := SpecAt hash.h2 (m + 1)
    soundness := soundness hash n m hm prev
    completeness := completeness hash n m hm prev
    computableWitnesses := by
      have hmul0 : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
      have hmul : ∀ a : ℕ, (a + 1) * (2 * hash.len2 + 14) =
          a * (2 * hash.len2 + 14) + (2 * hash.len2 + 14) := fun a => by ring
      cases m with
      | zero =>
        computable_witnesses [NormCircuit.toFormalCircuit, outFn, outExpr, hmul0, hmul]
      | succ m' =>
        computable_witnesses [NormCircuit.toFormalCircuit, outFn, outExpr, hmul0, hmul]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundleAt (hash : SMTHashPair p) (n : ℕ) :
    (k : ℕ) → (hk : k ≤ n) →
    NormCircuit p (Inputs n) SMTProcessorLevel.Outputs Assumptions (SpecAt hash.h2 k)
      (k * (2 * hash.len2 + 14)) (outFn hash n k)
  | 0, _ => Base.bundle hash n
  | m + 1, hm => Step.bundle hash n m (by omega) (circuitBundleAt hash n m (by omega))

def circuit (hash : SMTHashPair p) (n : ℕ) :
    FormalCircuit (F p) (Inputs n) SMTProcessorLevel.Outputs :=
  (circuitBundleAt hash n n (Nat.le_refl n)).toFormalCircuit

end SMTProcessorLevelLoop

/-! ## `SMTProcessor` Helpers (`XorVec` & `SMTProcessorKeyCheck`) -/

/- Elementwise `XOR` over two length-`k` bit vectors with closed-form layout (`k` witnesses). -/
namespace XorVec

structure Inputs (k : ℕ) (F : Type) where
  a : Vector F k
  b : Vector F k
deriving ProvableStruct

def Assumptions {k : ℕ} (inp : Inputs k (F p)) : Prop :=
  (∀ i (_ : i < k), IsBool inp.a[i]) ∧ (∀ i (_ : i < k), IsBool inp.b[i])

def Spec (k : ℕ) (inp : Inputs k (F p)) (out : Vector (F p) k) : Prop :=
  ∀ i (_ : i < k), out[i] = if inp.a[i] = inp.b[i] then 0 else 1

def outFn (k : ℕ) (_ : Var (Inputs k) (F p)) (i₀ : ℕ) : Var (fields k) (F p) :=
  Vector.mapRange k fun j => var { index := i₀ + j }

private lemma xor_spec_eq_ite {a b out : F p} (ha : IsBool a) (hb : IsBool b)
    (h : out.val = a.val ^^^ b.val ∧ IsBool out) :
    out = if a = b then 0 else 1 := by
  obtain ⟨hv, ho⟩ := h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases ho with rfl | rfl <;>
    simp only [ZMod.val_zero, ZMod.val_one, ↓reduceIte, zero_ne_one, one_ne_zero] at hv ⊢
  all_goals exact absurd hv (by decide)

namespace Base

def main (_ : Var (Inputs 0) (F p)) : Circuit (F p) (Var (fields 0) (F p)) := pure #v[]

instance elaborated : ElaboratedCircuit (F p) (Inputs 0) (fields 0) (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 0
    output := outFn 0
  } using by
    refine ⟨fun _ => rfl, fun _ _ => by apply Vector.ext; intro i hi; omega, List.Subset.refl _⟩

def bundle : NormCircuit p (Inputs 0) (fields 0) Assumptions (Spec 0) 0 (outFn 0) where
  fc := {
    main := main
    elaborated := elaborated
    Assumptions := Assumptions
    Spec := Spec 0
    soundness := by
      circuit_proof_start [Spec]
      intro i hi; exact absurd hi (Nat.not_lt_zero _)
    completeness := by circuit_proof_start
    computableWitnesses := by computable_witnesses [outFn]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Base

namespace Step

def main (m : ℕ)
    (prev : NormCircuit p (Inputs m) (fields m) Assumptions (Spec m) m (outFn m))
    (inp : Var (Inputs (m + 1)) (F p)) : Circuit (F p) (Var (fields (m + 1)) (F p)) := do
  let prevOut ← prev.toFormalCircuit ⟨initVec inp.a, initVec inp.b⟩
  let xm ← XOR.circuit (inp.a[m], inp.b[m])
  return prevOut.push xm

instance elaborated (m : ℕ)
    (prev : NormCircuit p (Inputs m) (fields m) Assumptions (Spec m) m (outFn m)) :
    ElaboratedCircuit (F p) (Inputs (m + 1)) (fields (m + 1)) (main m prev) := by
  elaborate_circuit_with {
    localLength _ := m + 1
    output := outFn (m + 1)
  } using by
    refine ⟨fun _ => rfl, fun inp i₀ => ?_, List.Subset.refl _⟩
    change (outFn m ⟨initVec inp.a, initVec inp.b⟩ i₀).push (var { index := i₀ + m }) =
      outFn (m + 1) inp i₀
    rfl

theorem soundness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (fields m) Assumptions (Spec m) m (outFn m)) :
    Soundness (F p) (main m prev) Assumptions (Spec (m + 1)) := by
  circuit_proof_start [XOR.circuit, outFn]
  obtain ⟨ha, hb⟩ := h_assumptions
  obtain ⟨hprev, hlast⟩ := h_holds
  have hprevA : Assumptions ⟨eval env (initVec input_var_a), eval env (initVec input_var_b)⟩ := by
    rw [eval_initVec, eval_initVec, h_input.1, h_input.2]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · simp only [initVec, Vector.getElem_ofFn]; exact ha i (by omega)
    · simp only [initVec, Vector.getElem_ofFn]; exact hb i (by omega)
  have hprev' := hprev hprevA
  have hlast' := hlast ⟨ha m (Nat.lt_succ_self m), hb m (Nat.lt_succ_self m)⟩
  intro i hi
  by_cases hlt : i < m
  · have hi' := hprev' i hlt
    have hxa := congrArg (fun v => v[i]'(by omega)) h_input.1
    have hxb := congrArg (fun v => v[i]'(by omega)) h_input.2
    simp only [initVec, eval_fields, Vector.getElem_map, Vector.getElem_ofFn,
      Vector.getElem_mapRange] at hi' hxa hxb
    rw [hxa, hxb] at hi'
    exact hi'
  · have him : i = m := by omega
    subst him
    exact xor_spec_eq_ite (ha i (Nat.lt_succ_self i)) (hb i (Nat.lt_succ_self i)) hlast'

theorem completeness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (fields m) Assumptions (Spec m) m (outFn m)) :
    Completeness (F p) (main m prev) Assumptions := by
  circuit_proof_start [XOR.circuit]
  obtain ⟨ha, hb⟩ := h_assumptions
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ⟨ha m (Nat.lt_succ_self m), hb m (Nat.lt_succ_self m)⟩⟩
  · have hxa := congrArg (fun v => v[i]'(by omega)) h_input.1
    simp only [initVec, eval_fields, Vector.getElem_map, Vector.getElem_ofFn] at hxa ⊢
    rw [hxa]; exact ha i (by omega)
  · have hxb := congrArg (fun v => v[i]'(by omega)) h_input.2
    simp only [initVec, eval_fields, Vector.getElem_map, Vector.getElem_ofFn] at hxb ⊢
    rw [hxb]; exact hb i (by omega)

def bundle (m : ℕ)
    (prev : NormCircuit p (Inputs m) (fields m) Assumptions (Spec m) m (outFn m)) :
    NormCircuit p (Inputs (m + 1)) (fields (m + 1)) Assumptions (Spec (m + 1))
      (m + 1) (outFn (m + 1)) where
  fc := {
    main := main m prev
    elaborated := elaborated m prev
    Assumptions := Assumptions
    Spec := Spec (m + 1)
    soundness := soundness m prev
    completeness := completeness m prev
    computableWitnesses := by
      computable_witnesses [NormCircuit.toFormalCircuit, initVec, outFn]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundle : (k : ℕ) →
    NormCircuit p (Inputs k) (fields k) Assumptions (Spec k) k (outFn k)
  | 0 => Base.bundle
  | m + 1 => Step.bundle m (circuitBundle m)

def circuit (k : ℕ) : FormalCircuit (F p) (Inputs k) (fields k) :=
  (circuitBundle k).toFormalCircuit

end XorVec

/- Key-equality check for `SMTProcessor`: computes `MultiAND(3)(1 - fnc[0], fnc[1], 1 - IsEqual(oldKey, newKey))`. -/
namespace SMTProcessorKeyCheck

structure Inputs (F : Type) where
  fnc0 : F
  fnc1 : F
  oldKey : F
  newKey : F
deriving ProvableStruct

def main (input : Var Inputs (F p)) : Circuit (F p) (Var field (F p)) := do
  let areEq ← IsEqual.circuit (input.oldKey, input.newKey)
  MultiAND.circuit 3 #v[1 - input.fnc0, input.fnc1, 1 - areEq]

def Assumptions (input : Inputs (F p)) : Prop :=
  IsBool input.fnc0 ∧ IsBool input.fnc1

def Spec (input : Inputs (F p)) (out : F p) : Prop :=
  out = if input.fnc0 = 0 ∧ input.fnc1 = 1 ∧ input.oldKey ≠ input.newKey then 1 else 0

instance elaborated : ElaboratedCircuit (F p) Inputs field (main (p := p)) := by
  elaborate_circuit

theorem soundness : Soundness (F p) (main (p := p)) Assumptions Spec := by
  circuit_proof_start [IsEqual.circuit, MultiAND.circuit, MultiAND.Assumptions, MultiAND.Spec]
  obtain ⟨hf0_b, hf1_b⟩ := h_assumptions
  obtain ⟨heq, hand⟩ := h_holds
  have h1m0 : IsBool (1 - input_fnc0) := by rcases hf0_b with h | h <;> simp [IsBool, h]
  have h1meq : IsBool (1 - env.get (i₀ + 1)) := by
    rw [heq]; split_ifs <;> simp [IsBool]
  have hall : ∀ i (hi : i < 3),
      IsBool (#v[1 - input_fnc0, input_fnc1, 1 - env.get (i₀ + 1)])[i] := by
    intro i hi
    match i with
    | 0 => exact h1m0
    | 1 => exact hf1_b
    | 2 => exact h1meq
  obtain ⟨hval, hout_b⟩ := hand hall
  simp only [Vector.foldl_mk, List.foldl_toArray', List.foldl_cons, List.foldl_nil, heq] at hval
  rcases hf0_b with hf0 | hf0 <;> rcases hf1_b with hf1 | hf1 <;>
    by_cases hk : input_oldKey = input_newKey
  all_goals (
    simp only [hf0, hf1, hk, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true,
      not_true_eq_false, not_false_eq_true, sub_zero, sub_self, ZMod.val_zero, ZMod.val_one] at hval ⊢
    rcases hout_b with ho | ho
    · rw [ho] at hval; simp only [ZMod.val_zero] at hval
      first | exact ho | exact absurd hval (by decide)
    · rw [ho] at hval; simp only [ZMod.val_one] at hval
      first | exact ho | exact absurd hval (by decide))

theorem completeness : Completeness (F p) (main (p := p)) Assumptions := by
  circuit_proof_start [IsEqual.circuit, MultiAND.circuit, MultiAND.Assumptions]
  obtain ⟨hf0_b, hf1_b⟩ := h_assumptions
  obtain ⟨heq, _⟩ := h_env
  intro i hi
  match i with
  | 0 => rcases hf0_b with h | h <;> simp [IsBool, h]
  | 1 => exact hf1_b
  | 2 => simp only [heq]; split_ifs <;> simp [IsBool]

def circuit : FormalCircuit (F p) Inputs field where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by
    computable_witnesses [IsEqual.circuit, MultiAND.circuit, AND.circuit]

end SMTProcessorKeyCheck

/-! ## `SMTProcessor` (`smtprocessor.circom`) -/

namespace SMTProcessor

variable [Fact (p > 2)]

structure Inputs (nLevels : ℕ) (F : Type) where
  oldRoot : F
  siblings : Vector F nLevels
  oldKey : F
  oldValue : F
  isOld0 : F
  newKey : F
  newValue : F
  fnc : Vector F 2
deriving ProvableStruct

def main (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (input : Var (Inputs nLevels) (F p)) : Circuit (F p) (Var field (F p)) := do
  let enabled <== input.fnc[0] + input.fnc[1] - input.fnc[0] * input.fnc[1]
  let prep ← SMTLeafAndKeys.circuit hash nLevels nBits hn2 hlev hp_lt hp_sum
    ⟨input.oldKey, input.oldValue, input.newKey, input.newValue⟩
  let levIns ← SMTLevIns.circuit nLevels hn2 ⟨enabled, input.siblings⟩
  let xors ← XorVec.circuit nLevels ⟨prep.oldBits, prep.newBits⟩
  let sm ← SMTProcessorSMChain.circuit nLevels
    ⟨input.isOld0, input.fnc[0], input.fnc[1], xors, levIns, ⟨enabled, 0, 0, 0, 1 - enabled, 0⟩⟩
  sm.last.na + sm.last.new1 + sm.last.old0 + sm.last.upd === 1
  let roots ← SMTProcessorLevelLoop.circuit hash nLevels
    ⟨sm.states, input.siblings, prep.newBits, prep.old1leaf, prep.new1leaf⟩
  let topSel <== input.fnc[0] * input.fnc[1]
  let topSw ← Switcher.circuit ⟨topSel, roots.oldRoot, roots.newRoot⟩
  ForceEqualIfEnabled.circuit ⟨enabled, (input.oldRoot, topSw.outL)⟩
  let newRoot <== enabled * (topSw.outR - input.oldRoot) + input.oldRoot
  let keysOk ← SMTProcessorKeyCheck.circuit
    ⟨input.fnc[0], input.fnc[1], input.oldKey, input.newKey⟩
  keysOk === 0
  return newRoot

def Assumptions {nLevels : ℕ} (input : Inputs nLevels (F p)) : Prop :=
  IsBool input.isOld0 ∧ IsBool input.fnc[0] ∧ IsBool input.fnc[1]

/-- High-level semantic Sparse Merkle Tree state-transition contract for `SMTProcessor`:
- `NOP` `(0, 0)`: `newRoot = oldRoot`.
- `UPDATE` `(0, 1)`: deepest sibling is `0`, `oldKey = newKey`, `oldRoot` commits to
  `(oldKey, oldValue)` at `d = smtInsLevel siblings`, and `newRoot` commits to `(newKey, newValue)`.
- `INSERT` `(1, 0)`: deepest sibling is `0`; if `isOld0 = 1`, replaces empty leaf `0` at `d` with
  `H1(newKey, newValue)`; if `isOld0 = 0`, pushes `(oldKey, oldValue)` and `(newKey, newValue)`
  down to their first differing bit `k ≥ d` (`smtFirstDiffFrom oldBits newBits d = some k`) and
  replaces `H1(oldKey, oldValue)` at `d` with `smtPushDown H2 newBits d k old1leaf new1leaf`.
- `DELETE` `(1, 1)`: exact inverse of `INSERT` (swaps `oldRoot` and `newRoot`). -/
def Spec (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ}
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (input : Inputs nLevels (F p)) (newRoot : F p) : Prop :=
  let d := smtInsLevel input.siblings
  let oldBits := smtKeyBits nLevels nBits hlev input.oldKey
  let newBits := smtKeyBits nLevels nBits hlev input.newKey
  let old1leaf := H1 input.oldKey input.oldValue
  let new1leaf := H1 input.newKey input.newValue
  (input.fnc[0] = 0 ∧ input.fnc[1] = 0 → newRoot = input.oldRoot) ∧
  (input.fnc[0] = 0 ∧ input.fnc[1] = 1 →
    input.siblings[nLevels - 1]'(by omega) = 0 ∧
    input.oldKey = input.newKey ∧
    input.oldRoot = smtRootFrom H2 newBits input.siblings d old1leaf ∧
    newRoot = smtRootFrom H2 newBits input.siblings d new1leaf) ∧
  (input.fnc[0] = 1 ∧ input.fnc[1] = 0 →
    input.siblings[nLevels - 1]'(by omega) = 0 ∧
    (input.isOld0 = 1 →
      input.oldRoot = smtRootFrom H2 newBits input.siblings d 0 ∧
      newRoot = smtRootFrom H2 newBits input.siblings d new1leaf) ∧
    (input.isOld0 = 0 →
      ∃ k, smtFirstDiffFrom oldBits newBits d = some k ∧
        input.oldRoot = smtRootFrom H2 newBits input.siblings d old1leaf ∧
        newRoot = smtRootFrom H2 newBits input.siblings d
          (smtPushDown H2 newBits d k old1leaf new1leaf))) ∧
  (input.fnc[0] = 1 ∧ input.fnc[1] = 1 →
    input.siblings[nLevels - 1]'(by omega) = 0 ∧
    (input.isOld0 = 1 →
      input.oldRoot = smtRootFrom H2 newBits input.siblings d new1leaf ∧
      newRoot = smtRootFrom H2 newBits input.siblings d 0) ∧
    (input.isOld0 = 0 →
      ∃ k, smtFirstDiffFrom oldBits newBits d = some k ∧
        input.oldRoot = smtRootFrom H2 newBits input.siblings d
          (smtPushDown H2 newBits d k old1leaf new1leaf) ∧
        newRoot = smtRootFrom H2 newBits input.siblings d old1leaf))

def ProverAssumptions (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ}
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (input : Inputs nLevels (F p)) : Prop :=
  Assumptions input ∧ ∃ nr, Spec H1 H2 hn2 hlev input nr

instance elaborated (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    ElaboratedCircuit (F p) (Inputs nLevels) field
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum) := by
  elaborate_circuit

/- Characterization of `smtFirstDiffFrom`: `some k` means `d ≤ k < nLevels`, equal on `[d, k)`,
and different at `k`; `none` means equal on `[d, nLevels)`. -/
omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma smtFirstDiffFrom_spec {nLevels : ℕ}
    (oldBits newBits : Vector (F p) nLevels) :
    ∀ s,
      (∀ k, smtFirstDiffFrom oldBits newBits s = some k →
        ∃ (hk : k < nLevels), s ≤ k ∧
          (∀ j (hj : j < nLevels), s ≤ j → j < k → oldBits[j]'hj = newBits[j]'hj) ∧
          oldBits[k]'hk ≠ newBits[k]'hk) ∧
      (smtFirstDiffFrom oldBits newBits s = none →
        ∀ j (hj : j < nLevels), s ≤ j → oldBits[j]'hj = newBits[j]'hj) := by
  intro s
  induction hrem : nLevels - s generalizing s with
  | zero =>
    have hge : nLevels ≤ s := by omega
    have hnone : smtFirstDiffFrom oldBits newBits s = none := by
      rw [smtFirstDiffFrom]; simp [show ¬ s < nLevels by omega]
    exact ⟨fun _ h => (by rw [hnone] at h; exact nomatch h),
      fun _ j hj hle => absurd hj (by omega)⟩
  | succ r ih =>
    have hs : s < nLevels := by omega
    by_cases hne : oldBits[s]'hs ≠ newBits[s]'hs
    · have hsome : smtFirstDiffFrom oldBits newBits s = some s := by
        rw [smtFirstDiffFrom]; simp [hs, hne]
      refine ⟨fun k hk => ?_, fun h => (by rw [hsome] at h; exact nomatch h)⟩
      rw [hsome] at hk
      injection hk with hk; subst hk
      exact ⟨hs, Nat.le_refl _, fun _ _ hle hlt => absurd hlt (by omega), hne⟩
    · push Not at hne
      have hstep : smtFirstDiffFrom oldBits newBits s = smtFirstDiffFrom oldBits newBits (s + 1) := by
        rw [smtFirstDiffFrom]; simp [hs, hne]
      obtain ⟨ihSome, ihNone⟩ := ih (s + 1) (by omega)
      refine ⟨fun k hk => ?_, fun h => ?_⟩
      · rw [hstep] at hk
        obtain ⟨hk_lt, hle, heq, hdiff⟩ := ihSome k hk
        refine ⟨hk_lt, by omega, fun j hj hle' hlt' => ?_, hdiff⟩
        by_cases hjs : j = s
        · subst hjs; exact hne
        · exact heq j hj (by omega) hlt'
      · rw [hstep] at h
        intro j hj hle
        by_cases hjs : j = s
        · subst hjs; exact hne
        · exact ihNone h j hj (by omega)

/- Pure algebraic characterization of `SMTProcessorSMChain` given `enabled = 0`. -/
omit [Fact (p > 2)] in
private lemma procStates_disabled {nLevels : ℕ} (is0 fnc0 : F p)
    (xors levIns : Vector (F p) nLevels) :
    ∀ m (hm : m ≤ nLevels),
      let px : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
      let pl : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
      let init : SMTProcessorSM.State (F p) := ⟨0, 0, 0, 0, 1, 0⟩
      SMTProcessorSMChain.runLast is0 fnc0 px pl init = ⟨0, 0, 0, 0, 1, 0⟩ ∧
      ∀ i (hi : i < m),
        (SMTProcessorSMChain.runStates is0 fnc0 px pl init)[i] = ⟨0, 0, 0, 0, 1, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihLast, ihStates⟩ := ih (by omega)
    let pxS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => xors[i.val]'(by omega)
    let plS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => levIns[i.val]'(by omega)
    let pxM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
    let plM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
    have hsx : initVec pxS = pxM := by apply Vector.ext; intro i hi; simp [pxS, pxM, initVec]
    have hsl : initVec plS = plM := by apply Vector.ext; intro i hi; simp [plS, plM, initVec]
    have hstep : SMTProcessorSM.step pxS[m] is0 plS[m] fnc0
        (SMTProcessorSMChain.runLast is0 fnc0 pxM plM ⟨0, 0, 0, 0, 1, 0⟩) =
        ⟨0, 0, 0, 0, 1, 0⟩ := by
      rw [ihLast]; simp [SMTProcessorSM.step]
    refine ⟨?_, ?_⟩
    · change SMTProcessorSM.step pxS[m] is0 plS[m] fnc0
        (SMTProcessorSMChain.runLast is0 fnc0 (initVec pxS) (initVec plS) ⟨0, 0, 0, 0, 1, 0⟩) = _
      rw [hsx, hsl]; exact hstep
    · intro i hi
      change ((SMTProcessorSMChain.runStates is0 fnc0 (initVec pxS) (initVec plS)
        ⟨0, 0, 0, 0, 1, 0⟩).push (SMTProcessorSM.step pxS[m] is0 plS[m] fnc0
          (SMTProcessorSMChain.runLast is0 fnc0 (initVec pxS) (initVec plS)
            ⟨0, 0, 0, 0, 1, 0⟩)))[i] = _
      rw [hsx, hsl, Vector.getElem_push]
      by_cases hlt : i < m
      · simp only [hlt, ↓reduceDIte]; exact ihStates i hlt
      · simp only [hlt, ↓reduceDIte]; exact hstep

/- Pure algebraic characterization of `SMTProcessorSMChain` when `enabled = 1` and
`fnc0 = 0` (`UPDATE`) or `fnc0 = 1, is0 = 1` (empty-leaf `INSERT`/`DELETE`). -/
omit [Fact (p > 2)] in
private lemma procStates_direct {nLevels : ℕ} (is0 fnc0 : F p) (d : ℕ)
    (hcase : fnc0 = 0 ∨ (fnc0 = 1 ∧ is0 = 1))
    (xors levIns : Vector (F p) nLevels)
    (hlev : ∀ i (hi : i < nLevels), levIns[i] = if i = d then 1 else 0) :
    let midSt : SMTProcessorSM.State (F p) :=
      if fnc0 = 0 then ⟨0, 0, 0, 0, 0, 1⟩ else ⟨0, 1, 0, 0, 0, 0⟩
    ∀ m (hm : m ≤ nLevels),
      let px : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
      let pl : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
      let init : SMTProcessorSM.State (F p) := ⟨1, 0, 0, 0, 0, 0⟩
      SMTProcessorSMChain.runLast is0 fnc0 px pl init =
        (if m ≤ d then ⟨1, 0, 0, 0, 0, 0⟩
         else if m = d + 1 then midSt
         else ⟨0, 0, 0, 0, 1, 0⟩) ∧
      ∀ i (hi : i < m),
        (SMTProcessorSMChain.runStates is0 fnc0 px pl init)[i] =
          if i < d then ⟨1, 0, 0, 0, 0, 0⟩
          else if i = d then midSt
          else ⟨0, 0, 0, 0, 1, 0⟩ := by
  intro midSt m
  induction m with
  | zero =>
    intro _
    exact ⟨by simp [SMTProcessorSMChain.runLast], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihLast, ihStates⟩ := ih (by omega)
    let pxS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => xors[i.val]'(by omega)
    let plS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => levIns[i.val]'(by omega)
    let pxM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
    let plM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
    have hsx : initVec pxS = pxM := by apply Vector.ext; intro i hi; simp [pxS, pxM, initVec]
    have hsl : initVec plS = plM := by apply Vector.ext; intro i hi; simp [plS, plM, initVec]
    have hlm : plS[m] = if m = d then 1 else 0 := by
      simp only [plS, Vector.getElem_ofFn]; exact hlev m (by omega)
    have hstep : SMTProcessorSM.step pxS[m] is0 plS[m] fnc0
        (SMTProcessorSMChain.runLast is0 fnc0 pxM plM ⟨1, 0, 0, 0, 0, 0⟩) =
        (if m + 1 ≤ d then ⟨1, 0, 0, 0, 0, 0⟩
         else if m + 1 = d + 1 then midSt
         else ⟨0, 0, 0, 0, 1, 0⟩) := by
      rw [ihLast, hlm]
      by_cases hmd : m < d
      · have hle : m ≤ d := by omega
        have hle2 : m + 1 ≤ d := by omega
        have hne : m ≠ d := by omega
        simp [hle, hle2, hne, SMTProcessorSM.step]
      · by_cases hmeq : m = d
        · subst hmeq
          simp only [Nat.le_refl, ↓reduceIte, show ¬ (m + 1 ≤ m) by omega, SMTProcessorSM.step, midSt]
          rcases hcase with hf0 | ⟨hf1, hi1⟩
          · simp [hf0]
          · simp [hf1, hi1]
        · have hng : ¬ (m ≤ d) := by omega
          have hng2 : ¬ (m + 1 ≤ d) := by omega
          have hne2 : m + 1 ≠ d + 1 := by omega
          by_cases hmd1 : m = d + 1
          · simp only [hng, hng2, hmeq, hne2, ↓reduceIte]
            simp only [hmd1, ↓reduceIte, SMTProcessorSM.step, midSt]
            rcases hcase with hf | ⟨hf, _⟩ <;> simp [hf]
          · simp only [hng, hng2, hmeq, hne2, hmd1, ↓reduceIte, SMTProcessorSM.step]
            congr 1 <;> ring
    refine ⟨?_, ?_⟩
    · change SMTProcessorSM.step pxS[m] is0 plS[m] fnc0
        (SMTProcessorSMChain.runLast is0 fnc0 (initVec pxS) (initVec plS) ⟨1, 0, 0, 0, 0, 0⟩) = _
      rw [hsx, hsl]; exact hstep
    · intro i hi
      change ((SMTProcessorSMChain.runStates is0 fnc0 (initVec pxS) (initVec plS)
        ⟨1, 0, 0, 0, 0, 0⟩).push (SMTProcessorSM.step pxS[m] is0 plS[m] fnc0
          (SMTProcessorSMChain.runLast is0 fnc0 (initVec pxS) (initVec plS)
            ⟨1, 0, 0, 0, 0, 0⟩)))[i] = _
      rw [hsx, hsl, Vector.getElem_push]
      by_cases hlt : i < m
      · simp only [hlt, ↓reduceDIte]; exact ihStates i hlt
      · simp only [hlt, ↓reduceDIte]
        have him : i = m := by omega
        subst him
        rw [hstep]
        by_cases hmd : i < d
        · have hle2 : i + 1 ≤ d := by omega
          simp [hmd, hle2]
        · by_cases hmeq : i = d
          · subst hmeq; simp [show ¬ (i + 1 ≤ i) by omega]
          · have hng2 : ¬ (i + 1 ≤ d) := by omega
            simp [hmd, hmeq, hng2]

/- Pure algebraic characterization of `SMTProcessorSMChain` when `enabled = 1, fnc0 = 1, is0 = 0`
and first divergence is at `k` (`d ≤ k < nLevels`). -/
omit [Fact (p > 2)] in
private lemma procStates_pushDown {nLevels : ℕ} (d k : ℕ) (hdk : d ≤ k)
    (xors levIns : Vector (F p) nLevels)
    (hlev : ∀ i (hi : i < nLevels), levIns[i] = if i = d then 1 else 0)
    (hxor_eq : ∀ j (hj : j < nLevels), d ≤ j → j < k → xors[j] = 0)
    (hxor_k : ∀ hk : k < nLevels, xors[k] = 1) :
    ∀ m (hm : m ≤ nLevels),
      let px : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
      let pl : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
      let init : SMTProcessorSM.State (F p) := ⟨1, 0, 0, 0, 0, 0⟩
      SMTProcessorSMChain.runLast 0 1 px pl init =
        (if m ≤ d then ⟨1, 0, 0, 0, 0, 0⟩
         else if m ≤ k then ⟨0, 0, 1, 0, 0, 0⟩
         else if m = k + 1 then ⟨0, 0, 0, 1, 0, 0⟩
         else ⟨0, 0, 0, 0, 1, 0⟩) ∧
      ∀ i (hi : i < m),
        (SMTProcessorSMChain.runStates 0 1 px pl init)[i] =
          if i < d then ⟨1, 0, 0, 0, 0, 0⟩
          else if i < k then ⟨0, 0, 1, 0, 0, 0⟩
          else if i = k then ⟨0, 0, 0, 1, 0, 0⟩
          else ⟨0, 0, 0, 0, 1, 0⟩ := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨by simp [SMTProcessorSMChain.runLast], fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihLast, ihStates⟩ := ih (by omega)
    let pxS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => xors[i.val]'(by omega)
    let plS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => levIns[i.val]'(by omega)
    let pxM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
    let plM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
    have hsx : initVec pxS = pxM := by apply Vector.ext; intro i hi; simp [pxS, pxM, initVec]
    have hsl : initVec plS = plM := by apply Vector.ext; intro i hi; simp [plS, plM, initVec]
    have hlm : plS[m] = if m = d then 1 else 0 := by
      simp only [plS, Vector.getElem_ofFn]; exact hlev m (by omega)
    have hstep : SMTProcessorSM.step pxS[m] 0 plS[m] 1
        (SMTProcessorSMChain.runLast 0 1 pxM plM ⟨1, 0, 0, 0, 0, 0⟩) =
        (if m + 1 ≤ d then ⟨1, 0, 0, 0, 0, 0⟩
         else if m + 1 ≤ k then ⟨0, 0, 1, 0, 0, 0⟩
         else if m + 1 = k + 1 then ⟨0, 0, 0, 1, 0, 0⟩
         else ⟨0, 0, 0, 0, 1, 0⟩) := by
      rw [ihLast, hlm]
      by_cases hmd : m < d
      · have h1 : m ≤ d := by omega
        have h2 : m + 1 ≤ d := by omega
        have hne : m ≠ d := by omega
        simp [h1, h2, hne, SMTProcessorSM.step]
      · by_cases hmk : m < k
        · have hxm : pxS[m] = 0 := by
            simp only [pxS, Vector.getElem_ofFn]; exact hxor_eq m (by omega) (by omega) hmk
          rw [hxm]
          have h2 : ¬ (m + 1 ≤ d) := by omega
          have h3 : m + 1 ≤ k := by omega
          by_cases hmeq : m = d
          · subst hmeq
            simp [h2, h3, SMTProcessorSM.step]
          · have hng : ¬ (m ≤ d) := by omega
            have hle : m ≤ k := by omega
            simp [hng, hle, hmeq, h2, h3, SMTProcessorSM.step]
        · by_cases hmeqk : m = k
          · subst hmeqk
            have hxm : pxS[m] = 1 := by
              simp only [pxS, Vector.getElem_ofFn]; exact hxor_k (by omega)
            rw [hxm]
            have h2 : ¬ (m + 1 ≤ d) := by omega
            have h3 : ¬ (m + 1 ≤ m) := by omega
            by_cases hmeqd : m = d
            · subst hmeqd
              simp [h2, SMTProcessorSM.step]
            · have hng : ¬ (m ≤ d) := by omega
              simp [hng, hmeqd, h2, h3, SMTProcessorSM.step]
          · have hngd : ¬ (m ≤ d) := by omega
            have hngk : ¬ (m ≤ k) := by omega
            have hngd2 : ¬ (m + 1 ≤ d) := by omega
            have hngk2 : ¬ (m + 1 ≤ k) := by omega
            have hned : m ≠ d := by omega
            have hnek2 : m + 1 ≠ k + 1 := by omega
            by_cases hmk1 : m = k + 1
            · simp only [hngd, hngk, hngd2, hngk2, hned, hnek2, ↓reduceIte]
              simp only [hmk1, ↓reduceIte, SMTProcessorSM.step]
              congr 1 <;> ring
            · simp only [hngd, hngk, hngd2, hngk2, hned, hnek2, hmk1, ↓reduceIte, SMTProcessorSM.step]
              congr 1 <;> ring
    refine ⟨?_, ?_⟩
    · change SMTProcessorSM.step pxS[m] 0 plS[m] 1
        (SMTProcessorSMChain.runLast 0 1 (initVec pxS) (initVec plS) ⟨1, 0, 0, 0, 0, 0⟩) = _
      rw [hsx, hsl]; exact hstep
    · intro i hi
      change ((SMTProcessorSMChain.runStates 0 1 (initVec pxS) (initVec plS)
        ⟨1, 0, 0, 0, 0, 0⟩).push (SMTProcessorSM.step pxS[m] 0 plS[m] 1
          (SMTProcessorSMChain.runLast 0 1 (initVec pxS) (initVec plS)
            ⟨1, 0, 0, 0, 0, 0⟩)))[i] = _
      rw [hsx, hsl, Vector.getElem_push]
      by_cases hlt : i < m
      · simp only [hlt, ↓reduceDIte]; exact ihStates i hlt
      · simp only [hlt, ↓reduceDIte]
        have him : i = m := by omega
        subst him
        rw [hstep]
        by_cases hmd : i < d
        · have h1 : i + 1 ≤ d := by omega
          simp [hmd, h1]
        · by_cases hmk : i < k
          · have h1 : ¬ (i + 1 ≤ d) := by omega
            have h2 : i + 1 ≤ k := by omega
            simp [hmd, hmk, h1, h2]
          · by_cases hmeqk : i = k
            · subst hmeqk
              simp [hmd, show ¬ (i + 1 ≤ d) by omega, show ¬ (i + 1 ≤ i) by omega]
            · have h1 : ¬ (i + 1 ≤ d) := by omega
              have h2 : ¬ (i + 1 ≤ k) := by omega
              simp [hmd, hmk, hmeqk, h1, h2]

/- Pure algebraic characterization when `enabled = 1, fnc0 = 1, is0 = 0` and all `xors[j] = 0`
for `j ≥ d`: every level `≥ d` stays in `bot` (so `last` has `na + new1 + old0 + upd = 0`). -/
omit [Fact (p > 2)] in
private lemma procStates_allBot {nLevels : ℕ} (d : ℕ)
    (xors levIns : Vector (F p) nLevels)
    (hlev : ∀ i (hi : i < nLevels), levIns[i] = if i = d then 1 else 0)
    (hxor_zero : ∀ j (hj : j < nLevels), d ≤ j → xors[j] = 0) :
    ∀ m (hm : m ≤ nLevels),
      let px : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
      let pl : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
      SMTProcessorSMChain.runLast 0 1 px pl ⟨1, 0, 0, 0, 0, 0⟩ =
        (if m ≤ d then ⟨1, 0, 0, 0, 0, 0⟩ else ⟨0, 0, 1, 0, 0, 0⟩) := by
  intro m
  induction m with
  | zero => intro _; simp [SMTProcessorSMChain.runLast]
  | succ m ih =>
    intro hm
    have ihLast := ih (by omega)
    let pxS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => xors[i.val]'(by omega)
    let plS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => levIns[i.val]'(by omega)
    let pxM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => xors[i.val]'(by omega)
    let plM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
    have hsx : initVec pxS = pxM := by apply Vector.ext; intro i hi; simp [pxS, pxM, initVec]
    have hsl : initVec plS = plM := by apply Vector.ext; intro i hi; simp [plS, plM, initVec]
    have hlm : plS[m] = if m = d then 1 else 0 := by
      simp only [plS, Vector.getElem_ofFn]; exact hlev m (by omega)
    change SMTProcessorSM.step pxS[m] 0 plS[m] 1
      (SMTProcessorSMChain.runLast 0 1 (initVec pxS) (initVec plS) ⟨1, 0, 0, 0, 0, 0⟩) = _
    rw [hsx, hsl, ihLast, hlm]
    by_cases hmd : m < d
    · have h1 : m ≤ d := by omega
      have h2 : m + 1 ≤ d := by omega
      have hne : m ≠ d := by omega
      simp [h1, h2, hne, SMTProcessorSM.step]
    · have hxm : pxS[m] = 0 := by
        simp only [pxS, Vector.getElem_ofFn]; exact hxor_zero m (by omega) (by omega)
      rw [hxm]
      have h2 : ¬ (m + 1 ≤ d) := by omega
      by_cases hmeq : m = d
      · subst hmeq; simp [h2, SMTProcessorSM.step]
      · have hng : ¬ (m ≤ d) := by omega
        simp [hng, hmeq, h2, SMTProcessorSM.step]

/- Bottom-up evaluation of `SMTProcessorLevelLoop` in the direct (`UPDATE` or empty-leaf) case. -/
omit [Fact (p > 2)] in
private lemma evalBottomUp_direct (H2 : F p → F p → F p) {nLevels : ℕ}
    (d : ℕ) (hd : d < nLevels) (isUpd : Bool)
    (states : Vector (SMTProcessorSM.State (F p)) nLevels)
    (siblings newBits : Vector (F p) nLevels) (old1leaf new1leaf : F p)
    (hst : ∀ i (hi : i < nLevels), states[i] =
      if i < d then ⟨1, 0, 0, 0, 0, 0⟩
      else if i = d then (if isUpd then ⟨0, 0, 0, 0, 0, 1⟩ else ⟨0, 1, 0, 0, 0, 0⟩)
      else ⟨0, 0, 0, 0, 1, 0⟩) :
    let oldLeaf : F p := if isUpd then old1leaf else 0
    ∀ m (_hm : m ≤ nLevels),
      (m < nLevels - d →
        SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m = ⟨0, 0⟩) ∧
      (nLevels - d ≤ m →
        smtRootFrom H2 newBits siblings (nLevels - m)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m).oldRoot =
        smtRootFrom H2 newBits siblings d oldLeaf ∧
        smtRootFrom H2 newBits siblings (nLevels - m)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m).newRoot =
        smtRootFrom H2 newBits siblings d new1leaf) := by
  intro oldLeaf m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ => rfl, fun hge => absurd hge (by omega)⟩
  | succ k ih =>
    intro hk
    obtain ⟨ihZ, ihR⟩ := ih (by omega)
    have hidx : nLevels - 1 - k < nLevels := by omega
    have hstep : SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf (k + 1) =
        SMTProcessorLevel.evalLevel H2 (states[nLevels - 1 - k]'hidx)
          (siblings[nLevels - 1 - k]'hidx) old1leaf new1leaf (newBits[nLevels - 1 - k]'hidx)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf k).oldRoot
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf k).newRoot := by
      simp only [SMTProcessorLevelLoop.evalBottomUp, hidx, ↓reduceDIte]
    rw [hst (nLevels - 1 - k) hidx] at hstep
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · have hgt : ¬ (nLevels - 1 - k < d) := by omega
      have hne : nLevels - 1 - k ≠ d := by omega
      simp only [hgt, hne, ↓reduceIte, SMTProcessorLevel.evalLevel] at hstep
      rw [hstep]; congr 1 <;> ring
    · by_cases heq : k + 1 = nLevels - d
      · have hidx_eq : nLevels - 1 - k = d := by omega
        have hrem_eq : nLevels - (k + 1) = d := by omega
        simp only [hidx_eq, lt_self_iff_false, ↓reduceIte] at hstep
        rw [hrem_eq, hstep]
        cases isUpd <;> simp [SMTProcessorLevel.evalLevel, oldLeaf]
      · have hgt : nLevels - d ≤ k := by omega
        have hlt_d : nLevels - 1 - k < d := by omega
        simp only [hlt_d, ↓reduceIte, SMTProcessorLevel.evalLevel, add_zero, zero_add,
          mul_zero, mul_one] at hstep
        have hrem : nLevels - k = (nLevels - (k + 1)) + 1 := by omega
        obtain ⟨ihOld, ihNew⟩ := ihR hgt
        rw [hrem] at ihOld ihNew
        simp only [smtRootFrom, show nLevels - (k + 1) < nLevels by omega, ↓reduceDIte] at ihOld ihNew
        have hidx_eq : nLevels - (k + 1) = nLevels - 1 - k := by omega
        rw [hstep]
        exact ⟨by simp only [hidx_eq] at ihOld ⊢; exact ihOld,
               by simp only [hidx_eq] at ihNew ⊢; exact ihNew⟩

/- Bottom-up evaluation of `SMTProcessorLevelLoop` in the push-down case (`d ≤ k < nLevels`). -/
omit [Fact (p > 2)] in
private lemma evalBottomUp_pushDown (H2 : F p → F p → F p) {nLevels : ℕ}
    (d k : ℕ) (hdk : d ≤ k) (hk_lt : k < nLevels)
    (states : Vector (SMTProcessorSM.State (F p)) nLevels)
    (siblings newBits : Vector (F p) nLevels) (old1leaf new1leaf : F p)
    (hst : ∀ i (hi : i < nLevels), states[i] =
      if i < d then ⟨1, 0, 0, 0, 0, 0⟩
      else if i < k then ⟨0, 0, 1, 0, 0, 0⟩
      else if i = k then ⟨0, 0, 0, 1, 0, 0⟩
      else ⟨0, 0, 0, 0, 1, 0⟩) :
    ∀ m (_hm : m ≤ nLevels),
      (nLevels - k ≤ m → m ≤ nLevels - d →
        (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m).oldRoot =
          old1leaf ∧
        smtPushDownUp H2 newBits d (nLevels - m)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m).newRoot =
          smtPushDown H2 newBits d k old1leaf new1leaf) ∧
      (nLevels - d ≤ m →
        smtRootFrom H2 newBits siblings (nLevels - m)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m).oldRoot =
        smtRootFrom H2 newBits siblings d old1leaf ∧
        smtRootFrom H2 newBits siblings (nLevels - m)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf m).newRoot =
        smtRootFrom H2 newBits siblings d (smtPushDown H2 newBits d k old1leaf new1leaf)) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun hge _ => absurd hge (by omega), fun hge => absurd hge (by omega)⟩
  | succ r ih =>
    intro hr
    obtain ⟨ihMid, ihTop⟩ := ih (by omega)
    have hidx : nLevels - 1 - r < nLevels := by omega
    have hstep : SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf (r + 1) =
        SMTProcessorLevel.evalLevel H2 (states[nLevels - 1 - r]'hidx)
          (siblings[nLevels - 1 - r]'hidx) old1leaf new1leaf (newBits[nLevels - 1 - r]'hidx)
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf r).oldRoot
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf r).newRoot := by
      simp only [SMTProcessorLevelLoop.evalBottomUp, hidx, ↓reduceDIte]
    rw [hst (nLevels - 1 - r) hidx] at hstep
    have hMid : nLevels - k ≤ r + 1 → r + 1 ≤ nLevels - d →
        (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf (r + 1)).oldRoot =
          old1leaf ∧
        smtPushDownUp H2 newBits d (nLevels - (r + 1))
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf (r + 1)).newRoot =
          smtPushDown H2 newBits d k old1leaf new1leaf := by
      intro hge hle
      by_cases heqk : r + 1 = nLevels - k
      · have hidx_eq : nLevels - 1 - r = k := by omega
        have hrem_eq : nLevels - (r + 1) = k := by omega
        have hnd : ¬ (k < d) := by omega
        simp only [hidx_eq, hnd, lt_self_iff_false, ↓reduceIte, SMTProcessorLevel.evalLevel,
          add_zero, zero_add, mul_zero, mul_one] at hstep
        rw [hrem_eq, hstep]
        refine ⟨rfl, ?_⟩
        simp only [smtPushDown, hk_lt, ↓reduceDIte]
      · have hge' : nLevels - k ≤ r := by omega
        have hle' : r ≤ nLevels - d := by omega
        obtain ⟨_, ihPush⟩ := ihMid hge' hle'
        have hnd : ¬ (nLevels - 1 - r < d) := by omega
        have hltk : nLevels - 1 - r < k := by omega
        simp only [hnd, hltk, ↓reduceIte, SMTProcessorLevel.evalLevel,
          add_zero, zero_add, mul_zero, mul_one] at hstep
        have hrem : nLevels - r = (nLevels - (r + 1)) + 1 := by omega
        rw [hrem] at ihPush
        have hge_d : ¬ (nLevels - (r + 1) < d) := by omega
        have hlt_n : nLevels - (r + 1) < nLevels := by omega
        simp only [smtPushDownUp, hge_d, hlt_n, ↓reduceIte, ↓reduceDIte] at ihPush
        have hidx_eq : nLevels - (r + 1) = nLevels - 1 - r := by omega
        rw [hstep]
        refine ⟨rfl, ?_⟩
        simp only [hidx_eq] at ihPush ⊢
        exact ihPush
    refine ⟨hMid, fun hge => ?_⟩
    by_cases heqd : r + 1 = nLevels - d
    · obtain ⟨hOldD, hNewD⟩ := hMid (by omega) (by omega)
      have hrem_eq : nLevels - (r + 1) = d := by omega
      rw [hrem_eq, hOldD]
      have hpush_id : smtPushDownUp H2 newBits d d
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf (r + 1)).newRoot =
          (SMTProcessorLevelLoop.evalBottomUp H2 states siblings newBits old1leaf new1leaf (r + 1)).newRoot := by
        cases d with
        | zero => rfl
        | succ d' => simp [smtPushDownUp]
      rw [hrem_eq, hpush_id] at hNewD
      rw [hNewD]
      exact ⟨rfl, rfl⟩
    · have hgt : nLevels - d ≤ r := by omega
      have hlt_d : nLevels - 1 - r < d := by omega
      simp only [hlt_d, ↓reduceIte, SMTProcessorLevel.evalLevel,
        add_zero, zero_add, mul_zero, mul_one] at hstep
      have hrem : nLevels - r = (nLevels - (r + 1)) + 1 := by omega
      obtain ⟨ihOld, ihNew⟩ := ihTop hgt
      rw [hrem] at ihOld ihNew
      simp only [smtRootFrom, show nLevels - (r + 1) < nLevels by omega, ↓reduceDIte] at ihOld ihNew
      have hidx_eq : nLevels - (r + 1) = nLevels - 1 - r := by omega
      rw [hstep]
      exact ⟨by simp only [hidx_eq] at ihOld ⊢; exact ihOld,
             by simp only [hidx_eq] at ihNew ⊢; exact ihNew⟩

/- Pure algebraic soundness core for `SMTProcessor`: derives the semantic `Spec` from
the evaluated outputs of `SMTProcessorSMChain`, `SMTProcessorLevelLoop`, `Switcher`, and key check. -/
omit [Fact (p > 2)] in
private lemma proc_sound_core (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ}
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (inp : Inputs nLevels (F p))
    (en sel topL topR newRoot : F p)
    (xorsVec levVec : Vector (F p) nLevels)
    (last : SMTProcessorSM.State (F p))
    (roots : SMTProcessorLevel.Outputs (F p))
    (hA : Assumptions inp)
    (hEn : en = inp.fnc[0] + inp.fnc[1] - inp.fnc[0] * inp.fnc[1])
    (hSel : sel = inp.fnc[0] * inp.fnc[1])
    (hLastSib : en = 1 → inp.siblings[nLevels - 1]'(by omega) = 0)
    (hLevInd : ∀ i (hi : i < nLevels), levVec[i] = if i = smtInsLevel inp.siblings then 1 else 0)
    (hXors : ∀ i (hi : i < nLevels),
      xorsVec[i] = if (smtKeyBits nLevels nBits hlev inp.oldKey)[i] =
        (smtKeyBits nLevels nBits hlev inp.newKey)[i] then 0 else 1)
    (hLast : last = SMTProcessorSMChain.runLast inp.isOld0 inp.fnc[0] xorsVec levVec
      ⟨en, 0, 0, 0, 1 - en, 0⟩)
    (hSum1 : last.na + last.new1 + last.old0 + last.upd = 1)
    (hRoots : roots = SMTProcessorLevelLoop.evalBottomUp H2
      (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨en, 0, 0, 0, 1 - en, 0⟩)
      inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
      (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels)
    (hTopL : topL = if sel = 0 then roots.oldRoot else roots.newRoot)
    (hTopR : topR = if sel = 0 then roots.newRoot else roots.oldRoot)
    (hEqOld : en = 1 → inp.oldRoot = topL)
    (hNewRoot : newRoot = en * (topR - inp.oldRoot) + inp.oldRoot)
    (hKey0 : (if inp.fnc[0] = 0 ∧ inp.fnc[1] = 1 ∧ inp.oldKey ≠ inp.newKey then (1 : F p) else 0) = 0) :
    Spec H1 H2 hn2 hlev inp newRoot := by
  subst hLast hRoots
  obtain ⟨_hi0_b, _hf0_b, _hf1_b⟩ := hA
  set d := smtInsLevel inp.siblings
  have hd_lt : d < nLevels := smtInsLevel_lt (by omega : 1 ≤ nLevels) inp.siblings
  have hpref_eq (v : Vector (F p) nLevels) :
      (Vector.ofFn fun (i : Fin nLevels) => v[i.val]'i.isLt) = v := by
    apply Vector.ext; intro i hi; simp
  refine ⟨fun ⟨hf0, hf1⟩ => ?_, fun ⟨hf0, hf1⟩ => ?_, fun ⟨hf0, hf1⟩ => ?_, fun ⟨hf0, hf1⟩ => ?_⟩
  · have hen0 : en = 0 := by rw [hEn, hf0, hf1]; ring
    rw [hNewRoot, hen0]; ring
  · have hen1 : en = 1 := by rw [hEn, hf0, hf1]; ring
    have hsel0 : sel = 0 := by rw [hSel, hf0, hf1]; ring
    have hLast0 := hLastSib hen1
    have hKeysEq : inp.oldKey = inp.newKey := by
      by_contra hne
      simp [hf0, hf1, hne] at hKey0
    have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inl hf0)
      xorsVec levVec hLevInd nLevels (Nat.le_refl _)
    rw [hpref_eq, hpref_eq] at hchar
    have hEval := (evalBottomUp_direct H2 d hd_lt true _ inp.siblings
      (smtKeyBits nLevels nBits hlev inp.newKey)
      (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
      (fun i hi => by rw [hchar.2 i hi]; simp [hf0]) nLevels (Nat.le_refl _)).2 (by omega)
    simp only [Nat.sub_self, smtRootFrom] at hEval
    have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
      rw [hen1]; simp
    have hOldEq : inp.oldRoot =
        (SMTProcessorLevelLoop.evalBottomUp H2
          (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨1, 0, 0, 0, 0, 0⟩)
          inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels).oldRoot := by
      have he := hEqOld hen1; rw [he, hTopL, hsel0, hSt1]; simp
    have hNewEq : newRoot =
        (SMTProcessorLevelLoop.evalBottomUp H2
          (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨1, 0, 0, 0, 0, 0⟩)
          inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels).newRoot := by
      rw [hNewRoot, hen1, hTopR, hsel0, hSt1]; simp
    exact ⟨hLast0, hKeysEq, hOldEq.trans hEval.1, hNewEq.trans hEval.2⟩
  · have hen1 : en = 1 := by rw [hEn, hf0, hf1]; ring
    have hsel0 : sel = 0 := by rw [hSel, hf0, hf1]; ring
    have hLast0 := hLastSib hen1
    have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
      rw [hen1]; simp
    have hOldEq : inp.oldRoot =
        (SMTProcessorLevelLoop.evalBottomUp H2
          (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨1, 0, 0, 0, 0, 0⟩)
          inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels).oldRoot := by
      have he := hEqOld hen1; rw [he, hTopL, hsel0, hSt1]; simp
    have hNewEq : newRoot =
        (SMTProcessorLevelLoop.evalBottomUp H2
          (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨1, 0, 0, 0, 0, 0⟩)
          inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels).newRoot := by
      rw [hNewRoot, hen1, hTopR, hsel0, hSt1]; simp
    refine ⟨hLast0, fun hi1 => ?_, fun hi0 => ?_⟩
    · have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inr ⟨hf0, hi1⟩)
        xorsVec levVec hLevInd nLevels (Nat.le_refl _)
      rw [hpref_eq, hpref_eq] at hchar
      have hEval := (evalBottomUp_direct H2 d hd_lt false _ inp.siblings
        (smtKeyBits nLevels nBits hlev inp.newKey)
        (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
        (fun i hi => by rw [hchar.2 i hi]; simp [hf0]) nLevels (Nat.le_refl _)).2 (by omega)
      simp only [Nat.sub_self, smtRootFrom] at hEval
      exact ⟨hOldEq.trans hEval.1, hNewEq.trans hEval.2⟩
    · rw [hi0, hf0] at hOldEq hNewEq
      cases hdiff : smtFirstDiffFrom (smtKeyBits nLevels nBits hlev inp.oldKey)
          (smtKeyBits nLevels nBits hlev inp.newKey) d with
      | none =>
        have hallEq := (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
          (smtKeyBits nLevels nBits hlev inp.newKey) d).2 hdiff
        have hbot := procStates_allBot d xorsVec levVec hLevInd
          (fun j hj hge => by rw [hXors j hj]; simp [hallEq j hj hge])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hbot
        rw [hi0, hf0, hSt1, hbot] at hSum1
        have hng : ¬ (nLevels ≤ d) := by omega
        simp only [hng, ↓reduceIte, add_zero] at hSum1
        exact absurd hSum1 zero_ne_one
      | some k =>
        obtain ⟨hk_lt, hdk, heqBefore, hneqK⟩ :=
          (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
            (smtKeyBits nLevels nBits hlev inp.newKey) d).1 k hdiff
        have hchar := procStates_pushDown d k hdk xorsVec levVec hLevInd
          (fun j hj hge hlt => by rw [hXors j hj]; simp [heqBefore j hj hge hlt])
          (fun _ => by rw [hXors k hk_lt]; simp [hneqK])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar
        have hEval := (evalBottomUp_pushDown H2 d k hdk hk_lt _ inp.siblings
          (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
          hchar.2 nLevels (Nat.le_refl _)).2 (by omega)
        simp only [Nat.sub_self, smtRootFrom] at hEval
        exact ⟨k, rfl, hOldEq.trans hEval.1, hNewEq.trans hEval.2⟩
  · have hen1 : en = 1 := by rw [hEn, hf0, hf1]; ring
    have hsel1 : sel = 1 := by rw [hSel, hf0, hf1]; ring
    have hLast0 := hLastSib hen1
    have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
      rw [hen1]; simp
    have hOldEq : inp.oldRoot =
        (SMTProcessorLevelLoop.evalBottomUp H2
          (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨1, 0, 0, 0, 0, 0⟩)
          inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels).newRoot := by
      have he := hEqOld hen1; rw [he, hTopL, hsel1, hSt1]; simp
    have hNewEq : newRoot =
        (SMTProcessorLevelLoop.evalBottomUp H2
          (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨1, 0, 0, 0, 0, 0⟩)
          inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels).oldRoot := by
      rw [hNewRoot, hen1, hTopR, hsel1, hSt1]; simp
    refine ⟨hLast0, fun hi1 => ?_, fun hi0 => ?_⟩
    · have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inr ⟨hf0, hi1⟩)
        xorsVec levVec hLevInd nLevels (Nat.le_refl _)
      rw [hpref_eq, hpref_eq] at hchar
      have hEval := (evalBottomUp_direct H2 d hd_lt false _ inp.siblings
        (smtKeyBits nLevels nBits hlev inp.newKey)
        (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
        (fun i hi => by rw [hchar.2 i hi]; simp [hf0]) nLevels (Nat.le_refl _)).2 (by omega)
      simp only [Nat.sub_self, smtRootFrom] at hEval
      exact ⟨hOldEq.trans hEval.2, hNewEq.trans hEval.1⟩
    · rw [hi0, hf0] at hOldEq hNewEq
      cases hdiff : smtFirstDiffFrom (smtKeyBits nLevels nBits hlev inp.oldKey)
          (smtKeyBits nLevels nBits hlev inp.newKey) d with
      | none =>
        have hallEq := (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
          (smtKeyBits nLevels nBits hlev inp.newKey) d).2 hdiff
        have hbot := procStates_allBot d xorsVec levVec hLevInd
          (fun j hj hge => by rw [hXors j hj]; simp [hallEq j hj hge])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hbot
        rw [hi0, hf0, hSt1, hbot] at hSum1
        have hng : ¬ (nLevels ≤ d) := by omega
        simp only [hng, ↓reduceIte, add_zero] at hSum1
        exact absurd hSum1 zero_ne_one
      | some k =>
        obtain ⟨hk_lt, hdk, heqBefore, hneqK⟩ :=
          (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
            (smtKeyBits nLevels nBits hlev inp.newKey) d).1 k hdiff
        have hchar := procStates_pushDown d k hdk xorsVec levVec hLevInd
          (fun j hj hge hlt => by rw [hXors j hj]; simp [heqBefore j hj hge hlt])
          (fun _ => by rw [hXors k hk_lt]; simp [hneqK])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar
        have hEval := (evalBottomUp_pushDown H2 d k hdk hk_lt _ inp.siblings
          (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
          hchar.2 nLevels (Nat.le_refl _)).2 (by omega)
        simp only [Nat.sub_self, smtRootFrom] at hEval
        exact ⟨k, rfl, hOldEq.trans hEval.2, hNewEq.trans hEval.1⟩

/- Pure algebraic completeness core for `SMTProcessor`: proves the 3 constraint targets
(`last` sum = 1, `enabled = 1 → oldRoot = topL`, `keysOk = 0`) from `ProverAssumptions`. -/
omit [Fact (p > 2)] in
private lemma proc_complete_core (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ}
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (inp : Inputs nLevels (F p))
    (en sel topL : F p)
    (xorsVec levVec : Vector (F p) nLevels)
    (last : SMTProcessorSM.State (F p))
    (roots : SMTProcessorLevel.Outputs (F p))
    (hPA : ProverAssumptions H1 H2 hn2 hlev inp)
    (hEn : en = inp.fnc[0] + inp.fnc[1] - inp.fnc[0] * inp.fnc[1])
    (hSel : sel = inp.fnc[0] * inp.fnc[1])
    (hLevInd : ∀ i (hi : i < nLevels), levVec[i] = if i = smtInsLevel inp.siblings then 1 else 0)
    (hLast : last = SMTProcessorSMChain.runLast inp.isOld0 inp.fnc[0] xorsVec levVec
      ⟨en, 0, 0, 0, 1 - en, 0⟩)
    (hRoots : roots = SMTProcessorLevelLoop.evalBottomUp H2
      (SMTProcessorSMChain.runStates inp.isOld0 inp.fnc[0] xorsVec levVec ⟨en, 0, 0, 0, 1 - en, 0⟩)
      inp.siblings (smtKeyBits nLevels nBits hlev inp.newKey)
      (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue) nLevels)
    (hTopL : topL = if sel = 0 then roots.oldRoot else roots.newRoot)
    (hXors : ∀ i (hi : i < nLevels),
      xorsVec[i] = if (smtKeyBits nLevels nBits hlev inp.oldKey)[i] =
        (smtKeyBits nLevels nBits hlev inp.newKey)[i] then 0 else 1) :
    (last.na + last.new1 + last.old0 + last.upd = 1) ∧
    (en = 1 → inp.oldRoot = topL) ∧
    ((if inp.fnc[0] = 0 ∧ inp.fnc[1] = 1 ∧ inp.oldKey ≠ inp.newKey then (1 : F p) else 0) = 0) := by
  subst hLast hRoots
  obtain ⟨⟨hi0_b, hf0_b, hf1_b⟩, ⟨_nr, hSpec⟩⟩ := hPA
  set d := smtInsLevel inp.siblings
  have hd_lt : d < nLevels := smtInsLevel_lt (by omega : 1 ≤ nLevels) inp.siblings
  have hpref_eq (v : Vector (F p) nLevels) :
      (Vector.ofFn fun (i : Fin nLevels) => v[i.val]'i.isLt) = v := by
    apply Vector.ext; intro i hi; simp
  refine ⟨?_, fun hen1 => ?_, ?_⟩
  · rcases hf0_b with hf0 | hf0 <;> rcases hf1_b with hf1 | hf1
    · have hen0 : en = 0 := by rw [hEn, hf0, hf1]; ring
      have hSt0 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨0, 0, 0, 0, 1, 0⟩ := by
        rw [hen0]; simp
      rw [hSt0]
      have hchar := procStates_disabled inp.isOld0 inp.fnc[0] xorsVec levVec nLevels (Nat.le_refl _)
      rw [hpref_eq, hpref_eq] at hchar; rw [hchar.1]; simp
    · have hen1 : en = 1 := by rw [hEn, hf0, hf1]; ring
      have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
        rw [hen1]; simp
      rw [hSt1]
      have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inl hf0)
        xorsVec levVec hLevInd nLevels (Nat.le_refl _)
      rw [hpref_eq, hpref_eq] at hchar; rw [hchar.1]
      have hng : ¬ (nLevels ≤ d) := by omega
      simp only [hng, ↓reduceIte, hf0]; split_ifs <;> simp
    · have hen1 : en = 1 := by rw [hEn, hf0, hf1]; ring
      have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
        rw [hen1]; simp
      rw [hSt1]
      rcases hi0_b with hi0 | hi1
      · obtain ⟨k, hdiff, _⟩ := (hSpec.2.2.1 ⟨hf0, hf1⟩).2.2 hi0
        obtain ⟨hk_lt, hdk, heqBefore, hneqK⟩ :=
          (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
            (smtKeyBits nLevels nBits hlev inp.newKey) d).1 k hdiff
        rw [hi0, hf0]
        have hchar := procStates_pushDown d k hdk xorsVec levVec hLevInd
          (fun j hj hge hlt => by rw [hXors j hj]; simp [heqBefore j hj hge hlt])
          (fun _ => by rw [hXors k hk_lt]; simp [hneqK])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar; rw [hchar.1]
        have hng1 : ¬ (nLevels ≤ d) := by omega
        have hng2 : ¬ (nLevels ≤ k) := by omega
        simp only [hng1, hng2, ↓reduceIte]; split_ifs <;> simp
      · have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inr ⟨hf0, hi1⟩)
          xorsVec levVec hLevInd nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar; rw [hchar.1]
        have hng : ¬ (nLevels ≤ d) := by omega
        simp only [hng, ↓reduceIte, hf0, one_ne_zero]; split_ifs <;> simp
    · have hen1 : en = 1 := by rw [hEn, hf0, hf1]; ring
      have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
        rw [hen1]; simp
      rw [hSt1]
      rcases hi0_b with hi0 | hi1
      · obtain ⟨k, hdiff, _⟩ := (hSpec.2.2.2 ⟨hf0, hf1⟩).2.2 hi0
        obtain ⟨hk_lt, hdk, heqBefore, hneqK⟩ :=
          (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
            (smtKeyBits nLevels nBits hlev inp.newKey) d).1 k hdiff
        rw [hi0, hf0]
        have hchar := procStates_pushDown d k hdk xorsVec levVec hLevInd
          (fun j hj hge hlt => by rw [hXors j hj]; simp [heqBefore j hj hge hlt])
          (fun _ => by rw [hXors k hk_lt]; simp [hneqK])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar; rw [hchar.1]
        have hng1 : ¬ (nLevels ≤ d) := by omega
        have hng2 : ¬ (nLevels ≤ k) := by omega
        simp only [hng1, hng2, ↓reduceIte]; split_ifs <;> simp
      · have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inr ⟨hf0, hi1⟩)
          xorsVec levVec hLevInd nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar; rw [hchar.1]
        have hng : ¬ (nLevels ≤ d) := by omega
        simp only [hng, ↓reduceIte, hf0, one_ne_zero]; split_ifs <;> simp
  · have hSt1 : (⟨en, 0, 0, 0, 1 - en, 0⟩ : SMTProcessorSM.State (F p)) = ⟨1, 0, 0, 0, 0, 0⟩ := by
      rw [hen1]; simp
    rw [hSt1] at hTopL
    rw [hTopL]
    rcases hf0_b with hf0 | hf0 <;> rcases hf1_b with hf1 | hf1
    · rw [hEn, hf0, hf1] at hen1; simp at hen1
    · have hsel0 : sel = 0 := by rw [hSel, hf0, hf1]; ring
      simp only [hsel0, ↓reduceIte]
      have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inl hf0)
        xorsVec levVec hLevInd nLevels (Nat.le_refl _)
      rw [hpref_eq, hpref_eq] at hchar
      have hEval := (evalBottomUp_direct H2 d hd_lt true _ inp.siblings
        (smtKeyBits nLevels nBits hlev inp.newKey)
        (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
        (fun i hi => by rw [hchar.2 i hi]; simp [hf0]) nLevels (Nat.le_refl _)).2 (by omega)
      simp only [Nat.sub_self, smtRootFrom] at hEval
      rw [hEval.1]; exact (hSpec.2.1 ⟨hf0, hf1⟩).2.2.1
    · have hsel0 : sel = 0 := by rw [hSel, hf0, hf1]; ring
      simp only [hsel0, ↓reduceIte]
      rcases hi0_b with hi0 | hi1
      · obtain ⟨k, hdiff, hOldSpec, _⟩ := (hSpec.2.2.1 ⟨hf0, hf1⟩).2.2 hi0
        obtain ⟨hk_lt, hdk, heqBefore, hneqK⟩ :=
          (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
            (smtKeyBits nLevels nBits hlev inp.newKey) d).1 k hdiff
        rw [hi0, hf0]
        have hchar := procStates_pushDown d k hdk xorsVec levVec hLevInd
          (fun j hj hge hlt => by rw [hXors j hj]; simp [heqBefore j hj hge hlt])
          (fun _ => by rw [hXors k hk_lt]; simp [hneqK])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar
        have hEval := (evalBottomUp_pushDown H2 d k hdk hk_lt _ inp.siblings
          (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
          hchar.2 nLevels (Nat.le_refl _)).2 (by omega)
        simp only [Nat.sub_self, smtRootFrom] at hEval
        rw [hEval.1]; exact hOldSpec
      · have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inr ⟨hf0, hi1⟩)
          xorsVec levVec hLevInd nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar
        have hEval := (evalBottomUp_direct H2 d hd_lt false _ inp.siblings
          (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
          (fun i hi => by rw [hchar.2 i hi]; simp [hf0]) nLevels (Nat.le_refl _)).2 (by omega)
        simp only [Nat.sub_self, smtRootFrom] at hEval
        rw [hEval.1]; exact ((hSpec.2.2.1 ⟨hf0, hf1⟩).2.1 hi1).1
    · have hsel1 : sel = 1 := by rw [hSel, hf0, hf1]; ring
      simp only [hsel1, one_ne_zero, ↓reduceIte]
      rcases hi0_b with hi0 | hi1
      · obtain ⟨k, hdiff, hOldSpec, _⟩ := (hSpec.2.2.2 ⟨hf0, hf1⟩).2.2 hi0
        obtain ⟨hk_lt, hdk, heqBefore, hneqK⟩ :=
          (smtFirstDiffFrom_spec (smtKeyBits nLevels nBits hlev inp.oldKey)
            (smtKeyBits nLevels nBits hlev inp.newKey) d).1 k hdiff
        rw [hi0, hf0]
        have hchar := procStates_pushDown d k hdk xorsVec levVec hLevInd
          (fun j hj hge hlt => by rw [hXors j hj]; simp [heqBefore j hj hge hlt])
          (fun _ => by rw [hXors k hk_lt]; simp [hneqK])
          nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar
        have hEval := (evalBottomUp_pushDown H2 d k hdk hk_lt _ inp.siblings
          (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
          hchar.2 nLevels (Nat.le_refl _)).2 (by omega)
        simp only [Nat.sub_self, smtRootFrom] at hEval
        rw [hEval.2]; exact hOldSpec
      · have hchar := procStates_direct inp.isOld0 inp.fnc[0] d (Or.inr ⟨hf0, hi1⟩)
          xorsVec levVec hLevInd nLevels (Nat.le_refl _)
        rw [hpref_eq, hpref_eq] at hchar
        have hEval := (evalBottomUp_direct H2 d hd_lt false _ inp.siblings
          (smtKeyBits nLevels nBits hlev inp.newKey)
          (H1 inp.oldKey inp.oldValue) (H1 inp.newKey inp.newValue)
          (fun i hi => by rw [hchar.2 i hi]; simp [hf0]) nLevels (Nat.le_refl _)).2 (by omega)
        simp only [Nat.sub_self, smtRootFrom] at hEval
        rw [hEval.2]; exact ((hSpec.2.2.2 ⟨hf0, hf1⟩).2.1 hi1).1
  · rcases hf0_b with hf0 | hf0 <;> rcases hf1_b with hf1 | hf1
    · simp [hf0, hf1]
    · have hkeq := (hSpec.2.1 ⟨hf0, hf1⟩).2.1
      simp [hf0, hf1, hkeq]
    · simp [hf0, hf1]
    · simp [hf0, hf1]

omit [Fact (p > 2)] in
theorem soundness (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit.Soundness (F p)
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum)
      (fun inp _ => Assumptions inp)
      (fun inp out _ => Spec hash.h1 hash.h2 hn2 hlev inp out) := by
  circuit_proof_start [SMTLeafAndKeys.circuit, SMTLeafAndKeys.Spec, SMTLeafAndKeys.outFn,
    SMTLevIns.circuit, SMTLevIns.Assumptions, SMTLevIns.Spec,
    XorVec.circuit, XorVec.Assumptions, XorVec.Spec, XorVec.outFn,
    SMTProcessorSMChain.circuit, SMTProcessorSMChain.Spec, SMTProcessorSMChain.outFn,
    SMTProcessorLevelLoop.circuit, SMTProcessorLevelLoop.Assumptions,
    SMTProcessorLevelLoop.SpecAt, SMTProcessorLevelLoop.outFn,
    Switcher.circuit, ForceEqualIfEnabled.circuit,
    SMTProcessorKeyCheck.circuit, SMTProcessorKeyCheck.Assumptions, SMTProcessorKeyCheck.Spec]
  obtain ⟨hi0_b, hf0_b, hf1_b⟩ := h_assumptions
  obtain ⟨hEn, ⟨hH1Old, hH1New, hOldBits, hNewBits⟩, hLevIns, hXors, hSM, hSum1, hLoop,
    hTopSel, hTopSw, hEqOld, hNewRoot, hKeyChk, hKey0⟩ := h_holds
  have hEn_b : IsBool (env.get i₀) := by
    rw [hEn]; rcases hf0_b with h0 | h0 <;> rcases hf1_b with h1 | h1 <;> simp [IsBool, h0, h1]
  have hSel_b : IsBool (env.get (i₀ + 1 + (hash.len1 + hash.len1 + SMTLeafAndKeys.n2bLen nBits +
      SMTLeafAndKeys.n2bLen nBits) + (2 * nLevels + 2 + 2 * (nLevels - 2) + 1) +
      nLevels + 8 * nLevels + nLevels * (2 * hash.len2 + 14))) := by
    rw [hTopSel]; rcases hf0_b with h0 | h0 <;> rcases hf1_b with h1 | h1 <;> simp [IsBool, h0, h1]
  have hOldBool : ∀ i (_hi : i < nLevels),
      IsBool (env.get (i₀ + 1 + hash.len1 + hash.len1 + i)) := by
    intro i hi
    have hb := congrArg (fun v => v[i]'hi) hOldBits
    simp only [Vector.getElem_ofFn] at hb
    rw [hb]; exact smtKeyBits_isBool nLevels nBits hlev input_oldKey i hi
  have hNewBool : ∀ i (_hi : i < nLevels),
      IsBool (env.get (i₀ + 1 + hash.len1 + hash.len1 + SMTLeafAndKeys.n2bLen nBits + i)) := by
    intro i hi
    have hb := congrArg (fun v => v[i]'hi) hNewBits
    simp only [Vector.getElem_ofFn] at hb
    rw [hb]; exact smtKeyBits_isBool nLevels nBits hlev input_newKey i hi
  have hXors' := hXors ⟨hOldBool, hNewBool⟩
  have hLastSib := (hLevIns hEn_b).1
  have hLevInd := (hLevIns hEn_b).2
  have hStates := hSM.1
  have hLast := hSM.2
  have hLoop_eq := hLoop hNewBool
  rw [hStates, hNewBits, hH1Old, hH1New] at hLoop_eq
  have hTopL := (hTopSw hSel_b).1
  have hTopR := (hTopSw hSel_b).2
  have hKeySpec := hKeyChk ⟨hf0_b, hf1_b⟩
  rw [hKeySpec] at hKey0
  refine proc_sound_core hash.h1 hash.h2 hn2 hlev
    ⟨input_oldRoot, input_siblings, input_oldKey, input_oldValue, input_isOld0,
      input_newKey, input_newValue, input_fnc⟩
    (env.get i₀) _ _ _ _ _ _ _ _
    ⟨hi0_b, hf0_b, hf1_b⟩ hEn hTopSel hLastSib hLevInd ?_ hLast hSum1 hLoop_eq hTopL hTopR
    (hEqOld hEn_b) hNewRoot hKey0
  intro i hi
  have hxi := hXors' i hi
  have ho := congrArg (fun v => v[i]'hi) hOldBits
  have hn := congrArg (fun v => v[i]'hi) hNewBits
  simp only [Vector.getElem_ofFn] at ho hn
  rw [ho, hn] at hxi
  simp only [Vector.getElem_mapRange]
  exact hxi

omit [Fact (p > 2)] in
theorem completeness (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit.Completeness (F p)
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum)
      (fun inp _ _ => ProverAssumptions hash.h1 hash.h2 hn2 hlev inp)
      (fun _ _ _ => True) := by
  circuit_proof_start [SMTLeafAndKeys.circuit, SMTLeafAndKeys.Spec, SMTLeafAndKeys.outFn,
    SMTLevIns.circuit, SMTLevIns.Assumptions, SMTLevIns.ProverAssumptions, SMTLevIns.Spec,
    XorVec.circuit, XorVec.Assumptions, XorVec.Spec, XorVec.outFn,
    SMTProcessorSMChain.circuit, SMTProcessorSMChain.Spec, SMTProcessorSMChain.outFn,
    SMTProcessorLevelLoop.circuit, SMTProcessorLevelLoop.Assumptions,
    SMTProcessorLevelLoop.SpecAt, SMTProcessorLevelLoop.outFn,
    Switcher.circuit, ForceEqualIfEnabled.circuit,
    SMTProcessorKeyCheck.circuit, SMTProcessorKeyCheck.Assumptions, SMTProcessorKeyCheck.Spec]
  obtain ⟨⟨hi0_b, hf0_b, hf1_b⟩, ⟨nr, hSpec⟩⟩ := h_assumptions
  obtain ⟨hEn, ⟨hH1Old, hH1New, hOldBits, hNewBits⟩, hLevIns, hXors, hSM, hLoop,
    hTopSel, hTopSw, hNewRoot, hKeyChk⟩ := h_env
  have hEn_b : IsBool (env.toEnvironment.get i₀) := by
    rw [hEn]; rcases hf0_b with h0 | h0 <;> rcases hf1_b with h1 | h1 <;> simp [IsBool, h0, h1]
  have hSel_b : IsBool (env.toEnvironment.get (i₀ + 1 + (hash.len1 + hash.len1 +
      SMTLeafAndKeys.n2bLen nBits + SMTLeafAndKeys.n2bLen nBits) +
      (2 * nLevels + 2 + 2 * (nLevels - 2) + 1) + nLevels + 8 * nLevels +
      nLevels * (2 * hash.len2 + 14))) := by
    rw [hTopSel]; rcases hf0_b with h0 | h0 <;> rcases hf1_b with h1 | h1 <;> simp [IsBool, h0, h1]
  have hLastSib_prov : env.toEnvironment.get i₀ = 1 →
      input_siblings[nLevels - 1]'(by omega) = 0 := by
    intro hen1
    rcases hf0_b with hf0 | hf0 <;> rcases hf1_b with hf1 | hf1
    · rw [hEn, hf0, hf1] at hen1; simp at hen1
    · exact (hSpec.2.1 ⟨hf0, hf1⟩).1
    · exact (hSpec.2.2.1 ⟨hf0, hf1⟩).1
    · exact (hSpec.2.2.2 ⟨hf0, hf1⟩).1
  have hLevInd := (hLevIns ⟨hEn_b, hLastSib_prov⟩ hEn_b).2
  have hOldBool : ∀ i (_hi : i < nLevels),
      IsBool (env.toEnvironment.get (i₀ + 1 + hash.len1 + hash.len1 + i)) := by
    intro i hi
    have hb := congrArg (fun v => v[i]'hi) hOldBits
    simp only [Vector.getElem_ofFn] at hb
    rw [hb]; exact smtKeyBits_isBool nLevels nBits hlev input_oldKey i hi
  have hNewBool : ∀ i (_hi : i < nLevels),
      IsBool (env.toEnvironment.get (i₀ + 1 + hash.len1 + hash.len1 +
        SMTLeafAndKeys.n2bLen nBits + i)) := by
    intro i hi
    have hb := congrArg (fun v => v[i]'hi) hNewBits
    simp only [Vector.getElem_ofFn] at hb
    rw [hb]; exact smtKeyBits_isBool nLevels nBits hlev input_newKey i hi
  have hXors' := hXors ⟨hOldBool, hNewBool⟩
  have hStates := hSM.1
  have hLast := hSM.2
  have hLoop_eq := hLoop hNewBool
  rw [hStates, hNewBits, hH1Old, hH1New] at hLoop_eq
  have hTopL := (hTopSw hSel_b).1
  have hKeySpec := hKeyChk ⟨hf0_b, hf1_b⟩
  have hC := proc_complete_core hash.h1 hash.h2 hn2 hlev
    ⟨input_oldRoot, input_siblings, input_oldKey, input_oldValue, input_isOld0,
      input_newKey, input_newValue, input_fnc⟩
    (env.toEnvironment.get i₀) _ _ _ _ _ _
    ⟨⟨hi0_b, hf0_b, hf1_b⟩, ⟨nr, hSpec⟩⟩ hEn hTopSel hLevInd hLast hLoop_eq hTopL
    (by
      intro i hi
      have hxi := hXors' i hi
      have ho := congrArg (fun v => v[i]'hi) hOldBits
      have hn := congrArg (fun v => v[i]'hi) hNewBits
      simp only [Vector.getElem_ofFn] at ho hn
      rw [ho, hn] at hxi
      simp only [Vector.getElem_mapRange]
      exact hxi)
  refine ⟨hEn, ⟨hEn_b, hLastSib_prov⟩, ⟨hOldBool, hNewBool⟩, hC.1, hNewBool,
    hTopSel, hSel_b, ⟨hEn_b, hC.2.1⟩, hNewRoot, ⟨hf0_b, hf1_b⟩, ?_⟩
  rw [hKeySpec]; exact hC.2.2

def circuit (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit (F p) (Inputs nLevels) field where
  main := main hash nLevels nBits hn2 hlev hp_lt hp_sum
  elaborated := elaborated hash nLevels nBits hn2 hlev hp_lt hp_sum
  Assumptions inp _ := Assumptions inp
  ProverAssumptions inp _ _ := ProverAssumptions hash.h1 hash.h2 hn2 hlev inp
  Spec inp out _ := Spec hash.h1 hash.h2 hn2 hlev inp out
  soundness := soundness hash nLevels nBits hn2 hlev hp_lt hp_sum
  completeness := completeness hash nLevels nBits hn2 hlev hp_lt hp_sum
  computableWitnesses := by
    have hlt1 : hash.outIdx1 < hash.len1 := hash.outIdx1_lt
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : nLevels ≠ 0) with ⟨m, rfl⟩
    computable_witnesses [SMTLeafAndKeys.outFn, SMTLevIns.packLevIns, XorVec.outFn,
      SMTProcessorSMChain.outFn, SMTProcessorSMChain.lastStateExpr,
      SMTProcessorSMChain.stepStateExpr, SMTProcessorLevelLoop.outFn, SMTProcessorLevelLoop.outExpr]

/-- BN254 Poseidon `SMTProcessor(nLevels)` (`smtprocessor.circom`, for `2 ≤ nLevels ≤ 254`). -/
def circuitPoseidonBN254 (nLevels : ℕ) (hn2 : 2 ≤ nLevels) (hn254 : nLevels ≤ 254) :
    GeneralFormalCircuit (F pBN254) (Inputs nLevels) field :=
  circuit smtHashPoseidonBN254 nLevels 254 hn2 hn254
    (inferInstance : Fact (pBN254 < 2 ^ 254)).elim CompConstant.hp_sumBits_254

/-- BLS12-381 Poseidon `SMTProcessor(nLevels)` (for `2 ≤ nLevels ≤ 255`). -/
def circuitPoseidonBLS12_381 (nLevels : ℕ) (hn2 : 2 ≤ nLevels) (hn255 : nLevels ≤ 255) :
    GeneralFormalCircuit (F pBLS12_381) (Inputs nLevels) field :=
  circuit smtHashPoseidonBLS12_381 nLevels 255 hn2 hn255
    (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim CompConstant.hp_sumBits_255

/-- MiMC7 `SMTProcessor(nLevels)` for any prime field `F p` (`2 ≤ nLevels ≤ nBits`). -/
def circuitMiMC (nLevels nBits : ℕ) (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    GeneralFormalCircuit (F p) (Inputs nLevels) field :=
  circuit smtHashMiMC nLevels nBits hn2 hlev hp_lt hp_sum

end SMTProcessor

end Circomlib
