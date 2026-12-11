module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Specs.TwistedEdwardsOrder
public import Clean.Circomlib.Mux3
public import Clean.Circomlib.Montgomery
public import Clean.Circomlib.BabyJub
public import Clean.Circomlib.Bitify

@[expose] public section

open Clean
open Utils.Bits
open Specs.TwistedEdwards

namespace Circomlib
open Circuit

variable {p : ℕ} [Fact p.Prime]

/-!
# Fixed-Base Scalar Multiplication & BabyJubjub Public Key

Formally verified ports of `escalarmulfix.circom` and `BabyPbk` from `babyjub.circom`:
- `WindowMulFix`: 3-bit Montgomery window selecting `[(1 + a)] P` and outputting `[8] P`
- `SegmentMulFix`: fixed-base segment of `k + 1` 3-bit windows (`3 * (k + 1)` bits)
- `EscalarMulFix`: multi-segment fixed-base scalar multiplication (`1 ≤ n ≤ 492`, supporting
  BN254 253-bit, BLS12-381 254-bit, and EdDSA 256-bit scalars)
- `BabyPbk`: derives public key `[sk] base8` from a private key scalar via `Num2Bits` +
  `EscalarMulFix`

Original source code:
- https://github.com/iden3/circomlib/blob/master/circuits/escalarmulfix.circom
- https://github.com/iden3/circomlib/blob/master/circuits/babyjub.circom
-/

/-! ## WindowMulFix (`escalarmulfix.circom`) -/

namespace WindowMulFix

structure Inputs (F : Type) where
  e : Vector F 3
  baseX : F
  baseY : F
deriving ProvableStruct

structure Outputs (F : Type) where
  outX : F
  outY : F
  out8X : F
  out8Y : F
deriving ProvableStruct

/-- Pack 8 Montgomery points `(x_j, y_j)` as the `2 × 8` input matrix for `MultiMux3(2)`. -/
def tableMatrix8 (pts : Vector (Expression (F p) × Expression (F p)) 8) :
    ProvableVector (fields 8) 2 (Expression (F p)) :=
  #v[pts.map Prod.fst, pts.map Prod.snd]

/-- Pure evaluation of `tableMatrix8`. -/
def tableMatrix8Val (pts : Vector (F p × F p) 8) : ProvableVector (fields 8) 2 (F p) :=
  #v[pts.map Prod.fst, pts.map Prod.snd]

@[local computable_witnesses_law]
private lemma eval_tableMatrix8 (pts : Vector (Expression (F p) × Expression (F p)) 8)
    (env : Environment (F p)) :
    eval env (tableMatrix8 pts) =
      tableMatrix8Val (pts.map fun q => (Expression.eval env q.1, Expression.eval env q.2)) := by
  have h0 : eval env (pts.map Prod.fst) =
      (pts.map fun q => (Expression.eval env q.1, Expression.eval env q.2)).map Prod.fst := by
    apply Vector.ext; intro j hj; simp [eval_fields]
  have h1 : eval env (pts.map Prod.snd) =
      (pts.map fun q => (Expression.eval env q.1, Expression.eval env q.2)).map Prod.snd := by
    apply Vector.ext; intro j hj; simp [eval_fields]
  apply Vector.ext
  intro i hi
  rw [← getElem_eval_vector]
  match i with
  | 0 => exact h0
  | 1 => exact h1

/-- 3-bit selector index `s0 + 2*s1 + 4*s2 ∈ [0, 8)`. -/
def idx3 (s : Vector (F p) 3) : ℕ :=
  4 * (if s[2] = 0 then 0 else 1) + 2 * (if s[1] = 0 then 0 else 1) + (if s[0] = 0 then 0 else 1)

private lemma idx3_lt (s : Vector (F p) 3) : idx3 s < 8 := by
  unfold idx3; split <;> split <;> split <;> decide

private lemma idx3_eq_fromBits (s : Vector (F p) 3)
    (hs : ∀ i (_ : i < 3), IsBool s[i]) :
    idx3 s = fromBits (s.map ZMod.val) := by
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  have h2 := hs 2 (by decide)
  unfold idx3 fromBits
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [Fin.foldl, h0, h1, h2, ZMod.val_one]

private lemma mux3_pair_eq (env : Environment (F p))
    (pts : Vector (Expression (F p) × Expression (F p)) 8) (k : ℕ) (hk : k < 8)
    {outX outY : F p}
    (h0 : outX = (eval env (tableMatrix8 pts))[0][k])
    (h1 : outY = (eval env (tableMatrix8 pts))[1][k]) :
    (outX, outY) =
      (pts.map fun q => (Expression.eval env q.1, Expression.eval env q.2))[k] := by
  rw [eval_tableMatrix8] at h0 h1
  simp only [tableMatrix8Val, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, Vector.getElem_map] at h0 h1 ⊢
  exact Prod.ext h0 h1

private lemma mux3_pair_select (env : Environment (F p))
    (p0 p1 p2 p3 p4 p5 p6 p7 : Expression (F p) × Expression (F p))
    (k : ℕ) (hk : k < 8) (f : ℕ → F p × F p) {outX outY : F p}
    (h0 : outX = (eval env (tableMatrix8 #v[p0, p1, p2, p3, p4, p5, p6, p7]))[0][k])
    (h1 : outY = (eval env (tableMatrix8 #v[p0, p1, p2, p3, p4, p5, p6, p7]))[1][k])
    (e0 : (p0.1.eval env, p0.2.eval env) = f 0)
    (e1 : (p1.1.eval env, p1.2.eval env) = f 1)
    (e2 : (p2.1.eval env, p2.2.eval env) = f 2)
    (e3 : (p3.1.eval env, p3.2.eval env) = f 3)
    (e4 : (p4.1.eval env, p4.2.eval env) = f 4)
    (e5 : (p5.1.eval env, p5.2.eval env) = f 5)
    (e6 : (p6.1.eval env, p6.2.eval env) = f 6)
    (e7 : (p7.1.eval env, p7.2.eval env) = f 7) :
    (outX, outY) = f k := by
  have hsel := mux3_pair_eq env #v[p0, p1, p2, p3, p4, p5, p6, p7] k hk h0 h1
  rw [hsel]
  simp only [Vector.getElem_map]
  match k with
  | 0 => exact e0
  | 1 => exact e1
  | 2 => exact e2
  | 3 => exact e3
  | 4 => exact e4
  | 5 => exact e5
  | 6 => exact e6
  | 7 => exact e7
  | _ + 8 => omega

private lemma mux3_circuit_select (env : Environment (F p))
    (p0 p1 p2 p3 p4 p5 p6 p7 : Expression (F p) × Expression (F p))
    (s_var : Vector (Expression (F p)) 3) (s : Vector (F p) 3) (ofs : ℕ)
    (f : ℕ → F p × F p)
    (hs : ∀ i (_ : i < 3), IsBool s[i])
    (hmux : (MultiMux3.circuit 2).Assumptions
        ⟨eval env (tableMatrix8 #v[p0, p1, p2, p3, p4, p5, p6, p7]), s⟩ →
      (MultiMux3.circuit 2).Spec
        ⟨eval env (tableMatrix8 #v[p0, p1, p2, p3, p4, p5, p6, p7]), s⟩
        (eval env ((MultiMux3.circuit 2).output
          ⟨tableMatrix8 #v[p0, p1, p2, p3, p4, p5, p6, p7], s_var⟩ ofs)))
    (e0 : (p0.1.eval env, p0.2.eval env) = f 0)
    (e1 : (p1.1.eval env, p1.2.eval env) = f 1)
    (e2 : (p2.1.eval env, p2.2.eval env) = f 2)
    (e3 : (p3.1.eval env, p3.2.eval env) = f 3)
    (e4 : (p4.1.eval env, p4.2.eval env) = f 4)
    (e5 : (p5.1.eval env, p5.2.eval env) = f 5)
    (e6 : (p6.1.eval env, p6.2.eval env) = f 6)
    (e7 : (p7.1.eval env, p7.2.eval env) = f 7) :
    (env.get (ofs + 1), env.get (ofs + 2)) = f (fromBits (s.map ZMod.val)) := by
  dsimp only [MultiMux3.circuit] at hmux
  have hspec := hmux ⟨hs 0 (by decide), hs 1 (by decide), hs 2 (by decide)⟩
  have h0 := hspec 0 (by decide)
  have h1 := hspec 1 (by decide)
  simp only [circuit_norm, Nat.add_zero] at h0 h1
  have hsel := mux3_pair_select env p0 p1 p2 p3 p4 p5 p6 p7 _ _ f h0 h1
    e0 e1 e2 e3 e4 e5 e6 e7
  have hidx : ((4 * if s[2] = 0 then 0 else 1) + 2 * if s[1] = 0 then 0 else 1) +
      (if s[0] = 0 then 0 else 1) = fromBits (s.map ZMod.val) :=
    idx3_eq_fromBits s hs
  have h2 : ofs + 1 + 1 = ofs + 2 := by omega
  rw [← h2]
  exact hsel.trans (congrArg f hidx)

attribute [irreducible] tableMatrix8 tableMatrix8Val

private lemma chain_step_assumptions (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) (hord : c.HasOrderGt P 16) :
    let m (k : ℕ) := edwards2Montgomery (c.edSMul P k)
    2 * c.montB * (m 1).2 ≠ 0 ∧
    c.montDouble (m 1) = m 2 ∧
    (∀ k, 2 ≤ k → k ≤ 7 →
      (m k).1 - (m 1).1 ≠ 0 ∧ c.montAdd (m 1) (m k) = m (k + 1)) := by
  have hd_m2e := c.edZSMul_m2e_assumptions hP hord (z := (1 : ℕ)) (by decide) (by decide)
  have hd_eq := c.montDouble_edwards2Montgomery_edSMul hP hord (k := 1) (by decide) (by decide)
  refine ⟨hd_m2e.2.2, hd_eq, ?_⟩
  intro k hk2 hk7
  have hu := c.edZSMul_mont_u_ne hP hord (a := (1 : ℕ)) (b := (k : ℕ))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ha := c.montAdd_edwards2Montgomery_edSMul hP hord (k1 := 1) (k2 := k)
    (by omega) (by omega) (by omega) (by omega)
  simp only [c.edZSMul_ofNat] at hu
  rw [add_comm 1 k] at ha
  exact ⟨hu, ha⟩

namespace Mul2To4

structure Outputs (F : Type) where
  p2X : F
  p2Y : F
  p3X : F
  p3Y : F
  p4X : F
  p4Y : F
deriving ProvableStruct

def main (c : CurveParams (F p)) (input : Var fieldPair (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let p2 ← MontgomeryDouble.circuit c input
  let p3 ← MontgomeryAdd.circuit c ⟨input.1, input.2, p2.1, p2.2⟩
  let p4 ← MontgomeryAdd.circuit c ⟨input.1, input.2, p3.1, p3.2⟩
  return ⟨p2.1, p2.2, p3.1, p3.2, p4.1, p4.2⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : F p × F p) : Prop :=
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P 16 ∧ input = edwards2Montgomery P

def Spec (c : CompleteCurveParams (F p)) (input : F p × F p) (output : Outputs (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P 16 → input = edwards2Montgomery P →
    (output.p2X, output.p2Y) = edwards2Montgomery (c.edSMul P 2) ∧
    (output.p3X, output.p3Y) = edwards2Montgomery (c.edSMul P 3) ∧
    (output.p4X, output.p4Y) = edwards2Montgomery (c.edSMul P 4)

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) fieldPair Outputs (main c) := by
  elaborate_circuit_with {
    localLength _ := 10
    output _ i₀ :=
      ⟨var { index := i₀ + 2 }, var { index := i₀ + 3 },
       var { index := i₀ + 5 }, var { index := i₀ + 6 },
       var { index := i₀ + 8 }, var { index := i₀ + 9 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c.toCurveParams) (Assumptions c) (Spec c) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  rcases input with ⟨bx, by_⟩
  obtain ⟨hbx, hby⟩ := Prod.mk.inj h_input
  simp only [hbx] at h_holds
  obtain ⟨h2, h3, h4⟩ := h_holds
  intro P hP hord hbase
  obtain ⟨hd_nz, hd_eq, hstep⟩ := chain_step_assumptions c hP hord
  have h1 : (bx, by_) = edwards2Montgomery (c.edSMul P 1) := by
    rw [c.edSMul_one]; exact hbase
  have h1x := congrArg Prod.fst h1; dsimp only at h1x
  have h1y := congrArg Prod.snd h1; dsimp only at h1y
  have hp2 : (env.get (i₀ + 2), env.get (i₀ + 3)) = edwards2Montgomery (c.edSMul P 2) := by
    have h := h2 (by rw [h1y]; exact hd_nz)
    rw [h1x, h1y, Prod.mk.eta] at h
    exact h.trans hd_eq
  have hp2x := congrArg Prod.fst hp2; dsimp only at hp2x
  have hp2y := congrArg Prod.snd hp2; dsimp only at hp2y
  obtain ⟨hu2, ha2⟩ := hstep 2 (by decide) (by decide)
  have hp3 : (env.get (i₀ + 5), env.get (i₀ + 6)) = edwards2Montgomery (c.edSMul P 3) := by
    have h := h3 (by rw [h1x, hp2x]; exact hu2)
    rw [h1x, h1y, hp2x, hp2y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha2
  have hp3x := congrArg Prod.fst hp3; dsimp only at hp3x
  have hp3y := congrArg Prod.snd hp3; dsimp only at hp3y
  obtain ⟨hu3, ha3⟩ := hstep 3 (by decide) (by decide)
  have hp4 : (env.get (i₀ + 8), env.get (i₀ + 9)) = edwards2Montgomery (c.edSMul P 4) := by
    have h := h4 (by rw [h1x, hp3x]; exact hu3)
    rw [h1x, h1y, hp3x, hp3y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha3
  exact ⟨hp2, hp3, hp4⟩

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c.toCurveParams) (Assumptions c) := by
  circuit_proof_start [MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  rcases input with ⟨bx, by_⟩
  obtain ⟨hbx, hby⟩ := Prod.mk.inj h_input
  simp only [hbx] at h_env ⊢
  obtain ⟨P, hP, hord, hbase⟩ := h_assumptions
  obtain ⟨h2, h3, _⟩ := h_env
  obtain ⟨hd_nz, hd_eq, hstep⟩ := chain_step_assumptions c hP hord
  have h1 : (bx, by_) = edwards2Montgomery (c.edSMul P 1) := by
    rw [c.edSMul_one]; exact hbase
  have h1x := congrArg Prod.fst h1; dsimp only at h1x
  have h1y := congrArg Prod.snd h1; dsimp only at h1y
  have hp2 : (env.get (i₀ + 2), env.get (i₀ + 3)) = edwards2Montgomery (c.edSMul P 2) := by
    have h := h2 (by rw [h1y]; exact hd_nz)
    rw [h1x, h1y, Prod.mk.eta] at h
    exact h.trans hd_eq
  have hp2x := congrArg Prod.fst hp2; dsimp only at hp2x
  have hp2y := congrArg Prod.snd hp2; dsimp only at hp2y
  obtain ⟨hu2, ha2⟩ := hstep 2 (by decide) (by decide)
  have hp3 : (env.get (i₀ + 5), env.get (i₀ + 6)) = edwards2Montgomery (c.edSMul P 3) := by
    have h := h3 (by rw [h1x, hp2x]; exact hu2)
    rw [h1x, h1y, hp2x, hp2y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha2
  have hp3x := congrArg Prod.fst hp3; dsimp only at hp3x
  obtain ⟨hu3, _⟩ := hstep 3 (by decide) (by decide)
  exact ⟨by rw [h1y]; exact hd_nz,
    by rw [h1x, hp2x]; exact hu2,
    by rw [h1x, hp3x]; exact hu3⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) fieldPair Outputs where
  main := main c.toCurveParams
  elaborated := elaborated c.toCurveParams
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [MontgomeryDouble.circuit, MontgomeryAdd.circuit]

end Mul2To4

namespace Add4

structure Inputs (F : Type) where
  baseX : F
  baseY : F
  p4X : F
  p4Y : F
deriving ProvableStruct

structure Outputs (F : Type) where
  p5X : F
  p5Y : F
  p6X : F
  p6Y : F
  p7X : F
  p7Y : F
  p8X : F
  p8Y : F
deriving ProvableStruct

def main (c : CurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let p5 ← MontgomeryAdd.circuit c ⟨input.baseX, input.baseY, input.p4X, input.p4Y⟩
  let p6 ← MontgomeryAdd.circuit c ⟨input.baseX, input.baseY, p5.1, p5.2⟩
  let p7 ← MontgomeryAdd.circuit c ⟨input.baseX, input.baseY, p6.1, p6.2⟩
  let p8 ← MontgomeryAdd.circuit c ⟨input.baseX, input.baseY, p7.1, p7.2⟩
  return ⟨p5.1, p5.2, p6.1, p6.2, p7.1, p7.2, p8.1, p8.2⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : Inputs (F p)) : Prop :=
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P 16 ∧
    (input.baseX, input.baseY) = edwards2Montgomery P ∧
    (input.p4X, input.p4Y) = edwards2Montgomery (c.edSMul P 4)

def Spec (c : CompleteCurveParams (F p)) (input : Inputs (F p)) (output : Outputs (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P 16 →
    (input.baseX, input.baseY) = edwards2Montgomery P →
    (input.p4X, input.p4Y) = edwards2Montgomery (c.edSMul P 4) →
    (output.p5X, output.p5Y) = edwards2Montgomery (c.edSMul P 5) ∧
    (output.p6X, output.p6Y) = edwards2Montgomery (c.edSMul P 6) ∧
    (output.p7X, output.p7Y) = edwards2Montgomery (c.edSMul P 7) ∧
    (output.p8X, output.p8Y) = edwards2Montgomery (c.edSMul P 8)

instance elaborated (c : CurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs Outputs (main c) := by
  elaborate_circuit_with {
    localLength _ := 12
    output _ i₀ :=
      ⟨var { index := i₀ + 1 }, var { index := i₀ + 2 },
       var { index := i₀ + 4 }, var { index := i₀ + 5 },
       var { index := i₀ + 7 }, var { index := i₀ + 8 },
       var { index := i₀ + 10 }, var { index := i₀ + 11 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c.toCurveParams) (Assumptions c) (Spec c) := by
  circuit_proof_start [MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  obtain ⟨h5, h6, h7, h8⟩ := h_holds
  intro P hP hord hbase hp4
  obtain ⟨_, _, hstep⟩ := chain_step_assumptions c hP hord
  have h1 : (input_baseX, input_baseY) = edwards2Montgomery (c.edSMul P 1) := by
    rw [c.edSMul_one]; exact hbase
  have h1x := congrArg Prod.fst h1; dsimp only at h1x
  have h1y := congrArg Prod.snd h1; dsimp only at h1y
  have hp4x := congrArg Prod.fst hp4; dsimp only at hp4x
  have hp4y := congrArg Prod.snd hp4; dsimp only at hp4y
  obtain ⟨hu4, ha4⟩ := hstep 4 (by decide) (by decide)
  have hp5 : (env.get (i₀ + 1), env.get (i₀ + 2)) = edwards2Montgomery (c.edSMul P 5) := by
    have h := h5 (by rw [h1x, hp4x]; exact hu4)
    rw [h1x, h1y, hp4x, hp4y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha4
  have hp5x := congrArg Prod.fst hp5; dsimp only at hp5x
  have hp5y := congrArg Prod.snd hp5; dsimp only at hp5y
  obtain ⟨hu5, ha5⟩ := hstep 5 (by decide) (by decide)
  have hp6 : (env.get (i₀ + 4), env.get (i₀ + 5)) = edwards2Montgomery (c.edSMul P 6) := by
    have h := h6 (by rw [h1x, hp5x]; exact hu5)
    rw [h1x, h1y, hp5x, hp5y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha5
  have hp6x := congrArg Prod.fst hp6; dsimp only at hp6x
  have hp6y := congrArg Prod.snd hp6; dsimp only at hp6y
  obtain ⟨hu6, ha6⟩ := hstep 6 (by decide) (by decide)
  have hp7 : (env.get (i₀ + 7), env.get (i₀ + 8)) = edwards2Montgomery (c.edSMul P 7) := by
    have h := h7 (by rw [h1x, hp6x]; exact hu6)
    rw [h1x, h1y, hp6x, hp6y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha6
  have hp7x := congrArg Prod.fst hp7; dsimp only at hp7x
  have hp7y := congrArg Prod.snd hp7; dsimp only at hp7y
  obtain ⟨hu7, ha7⟩ := hstep 7 (by decide) (by decide)
  have hp8 : (env.get (i₀ + 10), env.get (i₀ + 11)) = edwards2Montgomery (c.edSMul P 8) := by
    have h := h8 (by rw [h1x, hp7x]; exact hu7)
    rw [h1x, h1y, hp7x, hp7y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha7
  exact ⟨hp5, hp6, hp7, hp8⟩

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c.toCurveParams) (Assumptions c) := by
  circuit_proof_start [MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  obtain ⟨P, hP, hord, hbase, hp4⟩ := h_assumptions
  obtain ⟨h5, h6, h7, _⟩ := h_env
  obtain ⟨_, _, hstep⟩ := chain_step_assumptions c hP hord
  have h1 : (input_baseX, input_baseY) = edwards2Montgomery (c.edSMul P 1) := by
    rw [c.edSMul_one]; exact hbase
  have h1x := congrArg Prod.fst h1; dsimp only at h1x
  have h1y := congrArg Prod.snd h1; dsimp only at h1y
  have hp4x := congrArg Prod.fst hp4; dsimp only at hp4x
  have hp4y := congrArg Prod.snd hp4; dsimp only at hp4y
  obtain ⟨hu4, ha4⟩ := hstep 4 (by decide) (by decide)
  have hp5 : (env.get (i₀ + 1), env.get (i₀ + 2)) = edwards2Montgomery (c.edSMul P 5) := by
    have h := h5 (by rw [h1x, hp4x]; exact hu4)
    rw [h1x, h1y, hp4x, hp4y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha4
  have hp5x := congrArg Prod.fst hp5; dsimp only at hp5x
  have hp5y := congrArg Prod.snd hp5; dsimp only at hp5y
  obtain ⟨hu5, ha5⟩ := hstep 5 (by decide) (by decide)
  have hp6 : (env.get (i₀ + 4), env.get (i₀ + 5)) = edwards2Montgomery (c.edSMul P 6) := by
    have h := h6 (by rw [h1x, hp5x]; exact hu5)
    rw [h1x, h1y, hp5x, hp5y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha5
  have hp6x := congrArg Prod.fst hp6; dsimp only at hp6x
  have hp6y := congrArg Prod.snd hp6; dsimp only at hp6y
  obtain ⟨hu6, ha6⟩ := hstep 6 (by decide) (by decide)
  have hp7 : (env.get (i₀ + 7), env.get (i₀ + 8)) = edwards2Montgomery (c.edSMul P 7) := by
    have h := h7 (by rw [h1x, hp6x]; exact hu6)
    rw [h1x, h1y, hp6x, hp6y, Prod.mk.eta, Prod.mk.eta] at h
    exact h.trans ha6
  have hp7x := congrArg Prod.fst hp7; dsimp only at hp7x
  obtain ⟨hu7, _⟩ := hstep 7 (by decide) (by decide)
  exact ⟨by rw [h1x, hp4x]; exact hu4,
    by rw [h1x, hp5x]; exact hu5,
    by rw [h1x, hp6x]; exact hu6,
    by rw [h1x, hp7x]; exact hu7⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Inputs Outputs where
  main := main c.toCurveParams
  elaborated := elaborated c.toCurveParams
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [MontgomeryAdd.circuit]

end Add4

def main (c : CompleteCurveParams (F p)) (input : Var Inputs (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let p1 := (input.baseX, input.baseY)
  let t1 ← Mul2To4.circuit c p1
  let t2 ← Add4.circuit c ⟨p1.1, p1.2, t1.p4X, t1.p4Y⟩
  let mux ← MultiMux3.circuit 2
    ⟨tableMatrix8 #v[p1, (t1.p2X, t1.p2Y), (t1.p3X, t1.p3Y), (t1.p4X, t1.p4Y),
      (t2.p5X, t2.p5Y), (t2.p6X, t2.p6Y), (t2.p7X, t2.p7Y), (t2.p8X, t2.p8Y)], input.e⟩
  return ⟨mux[0], mux[1], t2.p8X, t2.p8Y⟩

def Assumptions (c : CompleteCurveParams (F p)) (input : Inputs (F p)) : Prop :=
  (∀ i (_ : i < 3), IsBool input.e[i]) ∧
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P 16 ∧
    (input.baseX, input.baseY) = edwards2Montgomery P

def Spec (c : CompleteCurveParams (F p)) (input : Inputs (F p)) (output : Outputs (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P 16 →
    (input.baseX, input.baseY) = edwards2Montgomery P →
    (output.outX, output.outY) =
      edwards2Montgomery (c.edSMul P (1 + fromBits (input.e.map ZMod.val))) ∧
    (output.out8X, output.out8Y) = edwards2Montgomery (c.edSMul P 8)

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) Inputs Outputs (main c) := by
  elaborate_circuit_with {
    localLength _ := 25
    output _ i₀ :=
      ⟨var { index := i₀ + 23 },
       var { index := i₀ + 24 },
       var { index := i₀ + 20 },
       var { index := i₀ + 21 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c) (Spec c) := by
  circuit_proof_start [Mul2To4.circuit, Mul2To4.Assumptions, Mul2To4.Spec,
    Add4.circuit, Add4.Assumptions, Add4.Spec]
  obtain ⟨hbool, _⟩ := h_assumptions
  obtain ⟨ht1, ht2, hmux⟩ := h_holds
  refine ⟨?_, Or.inl rfl⟩
  intro P hP hord hbase
  have h1 : (input_baseX, input_baseY) = edwards2Montgomery (c.edSMul P 1) := by
    rw [c.edSMul_one]; exact hbase
  obtain ⟨hp2, hp3, hp4⟩ := ht1 ⟨P, hP, hord, hbase⟩ P hP hord hbase
  obtain ⟨hp5, hp6, hp7, hp8_raw⟩ := ht2 ⟨P, hP, hord, hbase, hp4⟩ P hP hord hbase hp4
  have hp8 : (env.get (i₀ + 20), env.get (i₀ + 21)) = edwards2Montgomery (c.edSMul P 8) := by
    have h20 : i₀ + 20 = i₀ + 10 + 10 := by omega
    have h21 : i₀ + 21 = i₀ + 10 + 11 := by omega
    rw [h20, h21]; exact hp8_raw
  have hsel := mux3_circuit_select env _ _ _ _ _ _ _ _ input_var_e input_e (i₀ + 10 + 12)
    (fun j => edwards2Montgomery (c.edSMul P (1 + j))) hbool hmux
    (by rw [h_input.2.1, h_input.2.2]; exact h1) hp2 hp3 hp4 hp5 hp6 hp7 hp8_raw
  have h23 : i₀ + 23 = i₀ + 10 + 12 + 1 := by omega
  have h24 : i₀ + 24 = i₀ + 10 + 12 + 2 := by omega
  rw [h23, h24]
  exact ⟨hsel, hp8⟩

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c) := by
  circuit_proof_start [Mul2To4.circuit, Mul2To4.Assumptions, Mul2To4.Spec,
    Add4.circuit, Add4.Assumptions, Add4.Spec]
  obtain ⟨hbool, P, hP, hord, hbase⟩ := h_assumptions
  obtain ⟨ht1, _, _⟩ := h_env
  obtain ⟨_, _, hp4⟩ := ht1 ⟨P, hP, hord, hbase⟩ P hP hord hbase
  exact ⟨⟨P, hP, hord, hbase⟩,
    ⟨P, hP, hord, hbase, hp4⟩,
    ⟨hbool 0 (by decide), hbool 1 (by decide), hbool 2 (by decide)⟩⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) Inputs Outputs where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c
  Spec := Spec c
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [Mul2To4.circuit, Add4.circuit, MultiMux3.circuit]

end WindowMulFix

/-! ## SegmentMulFix (`escalarmulfix.circom`) -/

namespace SegmentMulFix

/-- Geometric compensation sum `cSum k = ∑_{j=0}^k 8^j`. -/
def cSum (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), 8 ^ j

private lemma cSum_zero : cSum 0 = 1 := by simp [cSum]

private lemma cSum_succ (k : ℕ) : cSum (k + 1) = cSum k + 8 ^ (k + 1) := by
  simp only [cSum, Finset.sum_range_succ]

private lemma cSum_pos (k : ℕ) : 0 < cSum k := by
  induction k with
  | zero => simp [cSum_zero]
  | succ k ih =>
    rw [cSum_succ]
    have : 0 < 8 ^ (k + 1) := by positivity
    omega

private lemma cSum_lt (k : ℕ) : 7 * cSum k + 1 = 8 ^ (k + 1) := by
  induction k with
  | zero => simp [cSum_zero]
  | succ k ih =>
    rw [cSum_succ, pow_succ]
    omega

private lemma pow8_eq (k : ℕ) : (8 : ℕ) ^ k = 2 ^ (3 * k) := by
  rw [pow_mul]; norm_num

/-- Extract the `j`-th 3-bit window of a `3 * (k + 1)`-bit vector of expressions. -/
def winBits (k : ℕ) (e : Vector (Expression (F p)) (3 * (k + 1))) (j : ℕ) (hj : j < k + 1) :
    Vector (Expression (F p)) 3 :=
  #v[e[3 * j]'(by omega), e[3 * j + 1]'(by omega), e[3 * j + 2]'(by omega)]

/-- Extract the `j`-th 3-bit window of a `3 * (k + 1)`-bit vector of field elements. -/
def winBitsVal (k : ℕ) (e : Vector (F p) (3 * (k + 1))) (j : ℕ) (hj : j < k + 1) :
    Vector (F p) 3 :=
  #v[e[3 * j]'(by omega), e[3 * j + 1]'(by omega), e[3 * j + 2]'(by omega)]

/-- Prefix of the first `3 * (k + 1)` bits from `3 * (k + 2)` bits. -/
def prefixBits (k : ℕ) (e : Vector (Expression (F p)) (3 * (k + 2))) :
    Vector (Expression (F p)) (3 * (k + 1)) :=
  Vector.ofFn fun (i : Fin (3 * (k + 1))) => e[i.val]'(by omega)

def prefixBitsVal (k : ℕ) (e : Vector (F p) (3 * (k + 2))) :
    Vector (F p) (3 * (k + 1)) :=
  Vector.ofFn fun (i : Fin (3 * (k + 1))) => e[i.val]'(by omega)

@[local computable_witnesses_law]
private lemma eval_winBits (k : ℕ) (e : Vector (Expression (F p)) (3 * (k + 1)))
    (j : ℕ) (hj : j < k + 1) (env : Environment (F p)) :
    eval env (winBits k e j hj) = winBitsVal k (eval env e) j hj := by
  apply Vector.ext
  intro idx hidx
  match idx with
  | 0 => simp only [winBits, winBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_zero]
  | 1 => simp only [winBits, winBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]
  | 2 => simp only [winBits, winBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_mk,
      List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero]

@[local computable_witnesses_law]
private lemma eval_prefixBits (k : ℕ) (e : Vector (Expression (F p)) (3 * (k + 2)))
    (env : Environment (F p)) :
    eval env (prefixBits k e) = prefixBitsVal k (eval env e) := by
  apply Vector.ext
  intro i hi
  simp only [prefixBits, prefixBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

/-- Integer value `a_j ∈ [0, 8)` of the `j`-th 3-bit window of `e`. -/
def winVal (k : ℕ) (e : Vector (F p) (3 * (k + 1))) (j : ℕ) (hj : j < k + 1) : ℕ :=
  fromBits ((winBitsVal k e j hj).map ZMod.val)

private lemma winVal_lt8 (k : ℕ) (e : Vector (F p) (3 * (k + 1)))
    (he : ∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) (j : ℕ) (hj : j < k + 1) :
    winVal k e j hj < 8 := by
  have hb : ∀ idx (_ : idx < 3), IsBool (winBitsVal k e j hj)[idx] := by
    intro idx hidx
    match idx with
    | 0 => exact he (3 * j) (by omega)
    | 1 => exact he (3 * j + 1) (by omega)
    | 2 => exact he (3 * j + 2) (by omega)
  rw [winVal, ← WindowMulFix.idx3_eq_fromBits _ hb]
  exact WindowMulFix.idx3_lt _

/-- Partial window-weighted sum `∑_{j=0}^{m-1} (1 + a_j) * 8^j`. -/
def winSum (k : ℕ) (e : Vector (F p) (3 * (k + 1))) (m : ℕ) (_hm : m ≤ k + 1) : ℕ :=
  ∑ j ∈ Finset.range m, if hj : j < k + 1 then (1 + winVal k e j hj) * 8 ^ j else 0

omit [Fact p.Prime] in
private lemma winSum_zero (k : ℕ) (e : Vector (F p) (3 * (k + 1))) :
    winSum k e 0 (Nat.zero_le _) = 0 := by simp [winSum]

omit [Fact p.Prime] in
private lemma winSum_succ (k : ℕ) (e : Vector (F p) (3 * (k + 1))) (m : ℕ) (hm : m < k + 1) :
    winSum k e (m + 1) hm = winSum k e m (by omega) + (1 + winVal k e m hm) * 8 ^ m := by
  simp only [winSum, Finset.sum_range_succ, hm, ↓reduceDIte]

private lemma winSum_le (k : ℕ) (e : Vector (F p) (3 * (k + 1)))
    (he : ∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) (m : ℕ) (hm : m ≤ k + 1) :
    winSum k e m hm ≤ 8 * (∑ j ∈ Finset.range m, 8 ^ j) := by
  induction m with
  | zero => simp [winSum]
  | succ m ih =>
    rw [winSum_succ k e m hm, Finset.sum_range_succ, mul_add]
    have h1 := ih (by omega)
    have h2 : 1 + winVal k e m hm ≤ 8 := by have := winVal_lt8 k e he m hm; omega
    have h3 : (1 + winVal k e m hm) * 8 ^ m ≤ 8 * 8 ^ m := Nat.mul_le_mul_right _ h2
    omega

private lemma winSum_lt_two_pow (k : ℕ) (e : Vector (F p) (3 * (k + 1)))
    (he : ∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) (m : ℕ) (hm : m ≤ k + 1) :
    winSum k e m hm < 2 * 8 ^ (k + 1) := by
  have hle := winSum_le k e he m hm
  have hsub : ∑ j ∈ Finset.range m, 8 ^ j ≤ cSum k := by
    unfold cSum
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hm)
  have hcs := cSum_lt k
  omega

omit [Fact p.Prime] in
private lemma winSum_eq_cSum_add_fromBits (k : ℕ) (e : Vector (F p) (3 * (k + 1))) :
    winSum k e (k + 1) (le_refl _) = cSum k + fromBits (e.map ZMod.val) := by
  have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
      Fin.foldl m (fun acc (i : Fin m) => acc + f i.val) 0 = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have hfb : fromBits (e.map ZMod.val) =
      ∑ j ∈ Finset.range (k + 1), if hj : j < k + 1 then winVal k e j hj * 8 ^ j else 0 := by
    have hstep : ∀ m (hm : m ≤ k + 1),
        ∑ i ∈ Finset.range (3 * m), (if h : i < 3 * (k + 1) then (e[i]'h).val else 0) * 2 ^ i =
        ∑ j ∈ Finset.range m, if hj : j < k + 1 then winVal k e j hj * 8 ^ j else 0 := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 3 * (m + 1) = 3 * m + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
        have hm' : m < k + 1 := by omega
        simp only [hm', ↓reduceDIte, show 3 * m < 3 * (k + 1) by omega,
          show 3 * m + 1 < 3 * (k + 1) by omega, show 3 * m + 2 < 3 * (k + 1) by omega]
        have hw : winVal k e m hm' =
            (e[3 * m]'(by omega)).val + 2 * (e[3 * m + 1]'(by omega)).val +
              4 * (e[3 * m + 2]'(by omega)).val := by
          simp [winVal, winBitsVal, fromBits, Fin.foldl]
          ring
        rw [hw, pow8_eq m]
        simp only [pow_succ]
        ring
    have hfull := hstep (k + 1) (le_refl _)
    rw [← hfull, fromBits]
    have heq : Fin.foldl (3 * (k + 1)) (fun acc (i : Fin (3 * (k + 1))) =>
          acc + (e.map ZMod.val)[i.val] * 2 ^ i.val) 0 =
        Fin.foldl (3 * (k + 1)) (fun acc (i : Fin (3 * (k + 1))) =>
          acc + (if h : i.val < 3 * (k + 1) then (e[i.val]'h).val else 0) * 2 ^ i.val) 0 := by
      congr 1; funext acc i; simp [i.isLt]
    rw [heq]
    exact hfold (3 * (k + 1)) (fun i => (if h : i < 3 * (k + 1) then (e[i]'h).val else 0) * 2 ^ i)
  rw [winSum, cSum, hfb, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < k + 1 := Finset.mem_range.mp hj
  simp only [hj', ↓reduceDIte]
  ring

/- Recursive chain of `k + 1` `WindowMulFix` gadgets and `k` `MontgomeryAdd` compensation adders. -/
namespace WinChain

structure InputsN (n : ℕ) (F : Type) where
  e : Vector F n
  baseX : F
  baseY : F
deriving ProvableStruct

abbrev Inputs (k : ℕ) : TypeMap := InputsN (3 * (k + 1))

structure OutputsN (m : ℕ) (F : Type) where
  winOuts : ProvableVector fieldPair m F
  caccX : F
  caccY : F
  lastOut8X : F
  lastOut8Y : F
deriving ProvableStruct

abbrev Outputs (k : ℕ) : TypeMap := OutputsN (k + 1)

def Assumptions (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p)) : Prop :=
  (∀ i (_ : i < 3 * (k + 1)), IsBool input.e[i]) ∧
  ∃ P : F p × F p, c.onCurve P ∧ c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)) ∧
    (input.baseX, input.baseY) = edwards2Montgomery P

def Spec (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p))
    (output : Outputs k (F p)) : Prop :=
  ∀ P : F p × F p, c.onCurve P → c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)) →
    (input.baseX, input.baseY) = edwards2Montgomery P →
    (∀ j (hj : j < k + 1),
      output.winOuts[j] =
        edwards2Montgomery (c.edSMul P ((1 + winVal k input.e j hj) * 8 ^ j))) ∧
    (output.caccX, output.caccY) = edwards2Montgomery (c.edSMul P (cSum k)) ∧
    (output.lastOut8X, output.lastOut8Y) = edwards2Montgomery (c.edSMul P (8 ^ (k + 1)))

namespace Base

def main (c : CompleteCurveParams (F p)) (input : Var (Inputs 0) (F p)) :
    Circuit (F p) (Var (Outputs 0) (F p)) := do
  let w ← WindowMulFix.circuit c ⟨winBits 0 input.e 0 (by decide), input.baseX, input.baseY⟩
  return ⟨#v[(w.outX, w.outY)], input.baseX, input.baseY, w.out8X, w.out8Y⟩

instance elaborated (c : CompleteCurveParams (F p)) :
    ElaboratedCircuit (F p) (Inputs 0) (Outputs 0) (main c) := by
  elaborate_circuit_with {
    localLength _ := 25
    output inp i₀ :=
      ⟨#v[(var { index := i₀ + 23 }, var { index := i₀ + 24 })],
       inp.baseX, inp.baseY,
       var { index := i₀ + 20 }, var { index := i₀ + 21 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) :
    Soundness (F p) (main c) (Assumptions c 0) (Spec c 0) := by
  circuit_proof_start [WindowMulFix.circuit, WindowMulFix.Assumptions, WindowMulFix.Spec]
  obtain ⟨hbool, P0, hP0, hord0, hbase0⟩ := h_assumptions
  intro P hP hord hbase
  have hord16 : c.HasOrderGt P 16 := hord.mono (by decide)
  have hwe : eval env (winBits 0 input_var_e 0 (by decide)) =
      winBitsVal 0 input_e 0 (by decide) := by
    rw [eval_winBits, h_input.1]
  have hwb : ∀ i (_ : i < 3), IsBool (eval env (winBits 0 input_var_e 0 (by decide)))[i] := by
    intro i hi
    rw [congrArg (fun v => v[i]'hi) hwe]
    match i with
    | 0 => exact hbool 0 (by decide)
    | 1 => exact hbool 1 (by decide)
    | 2 => exact hbool 2 (by decide)
  have hw := h_holds ⟨hwb, P, hP, hord16, hbase⟩ P hP hord16 hbase
  rw [hwe] at hw
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [winVal, pow_zero, mul_one, List.getElem_cons_zero]
    exact hw.1
  · rw [cSum_zero, c.edSMul_one]; exact hbase
  · rw [pow_one]; exact hw.2

theorem completeness (c : CompleteCurveParams (F p)) :
    Completeness (F p) (main c) (Assumptions c 0) := by
  circuit_proof_start [WindowMulFix.circuit, WindowMulFix.Assumptions, WindowMulFix.Spec]
  obtain ⟨hbool, P, hP, hord, hbase⟩ := h_assumptions
  have hwe : eval env.toEnvironment (winBits 0 input_var_e 0 (by decide)) =
      winBitsVal 0 input_e 0 (by decide) := by
    rw [eval_winBits, h_input.1]
  have hwb : ∀ i (_ : i < 3),
      IsBool (eval env.toEnvironment (winBits 0 input_var_e 0 (by decide)))[i] := by
    intro i hi
    rw [congrArg (fun v => v[i]'hi) hwe]
    match i with
    | 0 => exact hbool 0 (by decide)
    | 1 => exact hbool 1 (by decide)
    | 2 => exact hbool 2 (by decide)
  exact ⟨hwb, P, hP, hord.mono (by decide), hbase⟩

def circuit (c : CompleteCurveParams (F p)) : FormalCircuit (F p) (Inputs 0) (Outputs 0) where
  main := main c
  elaborated := elaborated c
  Assumptions := Assumptions c 0
  Spec := Spec c 0
  soundness := soundness c
  completeness := completeness c
  computableWitnesses := by
    computable_witnesses [WindowMulFix.circuit]

end Base

namespace Step

private lemma step_math (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) {k : ℕ} (hord : c.HasOrderGt P (2 ^ (3 * (k + 2) + 3))) :
    c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)) ∧
    c.HasOrderGt (c.edSMul P (8 ^ (k + 1))) 16 ∧
    (edwards2Montgomery (c.edSMul P (8 ^ (k + 1)))).1 -
      (edwards2Montgomery (c.edSMul P (cSum k))).1 ≠ 0 ∧
    c.montAdd (edwards2Montgomery (c.edSMul P (cSum k)))
      (edwards2Montgomery (c.edSMul P (8 ^ (k + 1)))) =
      edwards2Montgomery (c.edSMul P (cSum (k + 1))) := by
  have hord_prev : c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)) :=
    hord.mono (Nat.pow_le_pow_right (by decide) (by omega))
  have hord_w : c.HasOrderGt (c.edSMul P (8 ^ (k + 1))) 16 := by
    intro m hmpos hmle
    rw [← c.edSMul_mul hP]
    apply hord (8 ^ (k + 1) * m) (Nat.mul_pos (by positivity) hmpos)
    have h1 : 8 ^ (k + 1) * m ≤ 8 ^ (k + 1) * 16 := Nat.mul_le_mul_left _ hmle
    have h2 : 8 ^ (k + 1) * 16 = 2 ^ (3 * (k + 1) + 4) := by
      rw [pow8_eq, show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]
    have h3 : 2 ^ (3 * (k + 1) + 4) ≤ 2 ^ (3 * (k + 2) + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcs_pos := cSum_pos k
  have hcs_lt := cSum_lt k
  have hpow8 : 8 ^ (k + 1) = 2 ^ (3 * (k + 1)) := pow8_eq (k + 1)
  have hpow_le : 2 * (cSum k + 8 ^ (k + 1)) ≤ 2 ^ (3 * (k + 2) + 3) := by
    have h1 : 2 ^ (3 * (k + 1) + 2) ≤ 2 ^ (3 * (k + 2) + 3) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (3 * (k + 1) + 2) = 4 * 8 ^ (k + 1) := by
      rw [hpow8, pow_add]; ring
    omega
  have hu := c.edZSMul_mont_u_ne hP hord (a := (cSum k : ℕ)) (b := (8 ^ (k + 1) : ℕ))
    (by omega) (by positivity) (by omega) (by omega)
    (by simp; omega) (by simp; omega) (by simp; omega)
  have hadd := c.montAdd_edwards2Montgomery_edSMul hP hord hcs_pos (by positivity)
    (by omega) hpow_le
  simp only [c.edZSMul_ofNat] at hu
  rw [← cSum_succ] at hadd
  exact ⟨hord_prev, hord_w, hu, hadd⟩

def main (c : CompleteCurveParams (F p)) (k : ℕ)
    (prev : FormalCircuit (F p) (Inputs k) (Outputs k))
    (input : Var (Inputs (k + 1)) (F p)) : Circuit (F p) (Var (Outputs (k + 1)) (F p)) := do
  let pr ← prev ⟨prefixBits k input.e, input.baseX, input.baseY⟩
  let cadd ← MontgomeryAdd.circuit c.toCurveParams ⟨pr.caccX, pr.caccY, pr.lastOut8X, pr.lastOut8Y⟩
  let w ← WindowMulFix.circuit c ⟨winBits (k + 1) input.e (k + 1) (by omega),
    pr.lastOut8X, pr.lastOut8Y⟩
  return ⟨pr.winOuts.push (w.outX, w.outY), cadd.1, cadd.2, w.out8X, w.out8Y⟩

instance elaborated (c : CompleteCurveParams (F p)) (k : ℕ)
    (prev : FormalCircuit (F p) (Inputs k) (Outputs k)) :
    ElaboratedCircuit (F p) (Inputs (k + 1)) (Outputs (k + 1)) (main c k prev) := by
  elaborate_circuit_with {
    localLength inp :=
      prev.elaborated.localLength ⟨prefixBits k inp.e, inp.baseX, inp.baseY⟩ + 28
    output inp i₀ :=
      let pOut := prev.elaborated.output ⟨prefixBits k inp.e, inp.baseX, inp.baseY⟩ i₀
      let pLen := prev.elaborated.localLength ⟨prefixBits k inp.e, inp.baseX, inp.baseY⟩
      ⟨pOut.winOuts.push (var { index := i₀ + pLen + 3 + 23 },
          var { index := i₀ + pLen + 3 + 24 }),
       var { index := i₀ + pLen + 1 }, var { index := i₀ + pLen + 2 },
       var { index := i₀ + pLen + 3 + 20 }, var { index := i₀ + pLen + 3 + 21 }⟩
  } using by
    simp +arith only [circuit_norm]

theorem soundness (c : CompleteCurveParams (F p)) (k : ℕ)
    (prev : FormalCircuit (F p) (Inputs k) (Outputs k))
    (hprevA : prev.Assumptions = Assumptions c k)
    (hprevS : prev.Spec = Spec c k)
    (hprevC : prev.channelsWithRequirements = []) :
    Soundness (F p) (main c k prev) (Assumptions c (k + 1)) (Spec c (k + 1)) := by
  circuit_proof_start [MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec,
    WindowMulFix.circuit, WindowMulFix.Assumptions, WindowMulFix.Spec]
  obtain ⟨hbool, _⟩ := h_assumptions
  obtain ⟨hpr, hcadd, hw⟩ := h_holds
  rw [hprevA, hprevS] at hpr
  refine ⟨?_, Or.inl hprevC⟩
  intro P hP hord hbase
  obtain ⟨hord_prev, hord_w, hu_cadd, hadd_eq⟩ := step_math c hP hord
  have hpe : eval env (prefixBits k input_var_e) = prefixBitsVal k input_e := by
    rw [eval_prefixBits, h_input.1]
  have hpb : ∀ i (_ : i < 3 * (k + 1)),
      IsBool (eval env (prefixBits k input_var_e))[i] := by
    intro i hi
    rw [congrArg (fun v => v[i]'hi) hpe]
    simp only [prefixBitsVal, Vector.getElem_ofFn]
    exact hbool i (by omega)
  have hpr' := hpr ⟨hpb, P, hP, hord_prev, hbase⟩ P hP hord_prev hbase
  obtain ⟨hpr_wins, hpr_cacc, hpr_out8⟩ := hpr'
  have hcX := congrArg Prod.fst hpr_cacc; dsimp only at hcX
  have hcY := congrArg Prod.snd hpr_cacc; dsimp only at hcY
  have hoX := congrArg Prod.fst hpr_out8; dsimp only at hoX
  have hoY := congrArg Prod.snd hpr_out8; dsimp only at hoY
  have hcadd' := hcadd (by rw [hcX, hoX]; exact hu_cadd)
  rw [hcX, hcY, hoX, hoY, Prod.mk.eta, Prod.mk.eta] at hcadd'
  have hwe : eval env (winBits (k + 1) input_var_e (k + 1) (by omega)) =
      winBitsVal (k + 1) input_e (k + 1) (by omega) := by
    rw [eval_winBits, h_input.1]
  have hwb : ∀ i (_ : i < 3),
      IsBool (eval env (winBits (k + 1) input_var_e (k + 1) (by omega)))[i] := by
    intro i hi
    rw [congrArg (fun v => v[i]'hi) hwe]
    match i with
    | 0 => exact hbool (3 * (k + 1)) (by omega)
    | 1 => exact hbool (3 * (k + 1) + 1) (by omega)
    | 2 => exact hbool (3 * (k + 1) + 2) (by omega)
  have hP8_curve : c.onCurve (c.edSMul P (8 ^ (k + 1))) := c.edSMul_onCurve hP _
  have hw' := hw ⟨hwb, c.edSMul P (8 ^ (k + 1)), hP8_curve, hord_w, hpr_out8⟩
    (c.edSMul P (8 ^ (k + 1))) hP8_curve hord_w hpr_out8
  rw [hwe] at hw'
  refine ⟨?_, hcadd'.trans hadd_eq, ?_⟩
  · intro j hj
    by_cases hlt : j < k + 1
    · simp only [hlt, ↓reduceDIte]
      have hpr_j := hpr_wins j hlt
      refine hpr_j.trans ?_
      congr 3
      unfold winVal winBitsVal
      apply congrArg (fun v : Vector (F p) 3 => 1 + fromBits (v.map ZMod.val))
      apply Vector.ext; intro idx hidx
      have hidx_eq : ∀ (m : ℕ) (hm : m < 3 * (k + 1)),
          (eval env (prefixBits k input_var_e))[m]'hm = input_e[m]'(by omega) := by
        intro m hm
        rw [congrArg (fun v => v[m]'hm) hpe]
        simp [prefixBitsVal]
      match idx, hidx with
      | 0, _ => exact hidx_eq (3 * j) (by omega)
      | 1, _ => exact hidx_eq (3 * j + 1) (by omega)
      | 2, _ => exact hidx_eq (3 * j + 2) (by omega)
      | _ + 3, _ => omega
    · have hjeq : j = k + 1 := by omega
      subst hjeq
      simp only [lt_self_iff_false, ↓reduceDIte]
      have hw1 := hw'.1
      rw [← c.edSMul_mul hP, mul_comm (8 ^ (k + 1))] at hw1
      exact hw1
  · have hw2 := hw'.2
    rw [← c.edSMul_mul hP, ← pow_succ] at hw2
    exact hw2

theorem completeness (c : CompleteCurveParams (F p)) (k : ℕ)
    (prev : FormalCircuit (F p) (Inputs k) (Outputs k))
    (hprevA : prev.Assumptions = Assumptions c k)
    (hprevS : prev.Spec = Spec c k) :
    Completeness (F p) (main c k prev) (Assumptions c (k + 1)) := by
  circuit_proof_start [MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec,
    WindowMulFix.circuit, WindowMulFix.Assumptions, WindowMulFix.Spec]
  obtain ⟨hbool, P, hP, hord, hbase⟩ := h_assumptions
  obtain ⟨hpr, _, _⟩ := h_env
  rw [hprevA] at hpr ⊢
  rw [hprevS] at hpr
  obtain ⟨hord_prev, hord_w, hu_cadd, _⟩ := step_math c hP hord
  have hpe : eval env.toEnvironment (prefixBits k input_var_e) = prefixBitsVal k input_e := by
    rw [eval_prefixBits, h_input.1]
  have hpb : ∀ i (_ : i < 3 * (k + 1)),
      IsBool (eval env.toEnvironment (prefixBits k input_var_e))[i] := by
    intro i hi
    rw [congrArg (fun v => v[i]'hi) hpe]
    simp only [prefixBitsVal, Vector.getElem_ofFn]
    exact hbool i (by omega)
  have hpr' := hpr ⟨hpb, P, hP, hord_prev, hbase⟩ P hP hord_prev hbase
  obtain ⟨_, hpr_cacc, hpr_out8⟩ := hpr'
  have hcX := congrArg Prod.fst hpr_cacc; dsimp only at hcX
  have hoX := congrArg Prod.fst hpr_out8; dsimp only at hoX
  have hwe : eval env.toEnvironment (winBits (k + 1) input_var_e (k + 1) (by omega)) =
      winBitsVal (k + 1) input_e (k + 1) (by omega) := by
    rw [eval_winBits, h_input.1]
  have hwb : ∀ i (_ : i < 3),
      IsBool (eval env.toEnvironment (winBits (k + 1) input_var_e (k + 1) (by omega)))[i] := by
    intro i hi
    rw [congrArg (fun v => v[i]'hi) hwe]
    match i with
    | 0 => exact hbool (3 * (k + 1)) (by omega)
    | 1 => exact hbool (3 * (k + 1) + 1) (by omega)
    | 2 => exact hbool (3 * (k + 1) + 2) (by omega)
  exact ⟨⟨hpb, P, hP, hord_prev, hbase⟩,
    by rw [hcX, hoX]; exact hu_cadd,
    ⟨hwb, c.edSMul P (8 ^ (k + 1)), c.edSMul_onCurve hP _, hord_w, hpr_out8⟩⟩

def circuit (c : CompleteCurveParams (F p)) (k : ℕ)
    (prev : FormalCircuit (F p) (Inputs k) (Outputs k))
    (hprevA : prev.Assumptions = Assumptions c k)
    (hprevS : prev.Spec = Spec c k)
    (hprevC : prev.channelsWithRequirements = []) :
    FormalCircuit (F p) (Inputs (k + 1)) (Outputs (k + 1)) where
  main := main c k prev
  elaborated := elaborated c k prev
  Assumptions := Assumptions c (k + 1)
  Spec := Spec c (k + 1)
  soundness := soundness c k prev hprevA hprevS hprevC
  completeness := completeness c k prev hprevA hprevS
  requirementsChannelsLawful := by
    simp only [circuit_norm, main, MontgomeryAdd.circuit, WindowMulFix.circuit, hprevC,
      List.nil_subset, and_self]
  computableWitnesses := by
    computable_witnesses [MontgomeryAdd.circuit, WindowMulFix.circuit]

end Step

def circuitBundle (c : CompleteCurveParams (F p)) : (k : ℕ) →
    { fc : FormalCircuit (F p) (Inputs k) (Outputs k) //
      fc.Assumptions = Assumptions c k ∧
      fc.Spec = Spec c k ∧
      fc.channelsWithRequirements = [] ∧
      (∀ inp, fc.elaborated.localLength inp = 25 + 28 * k) ∧
      (∀ inp i₀, (fc.elaborated.output inp i₀).lastOut8X =
          var { index := i₀ + 28 * k + 20 } ∧
        (fc.elaborated.output inp i₀).lastOut8Y =
          var { index := i₀ + 28 * k + 21 }) }
  | 0 => ⟨Base.circuit c, rfl, rfl, rfl,
      fun _ => rfl,
      fun _ _ => ⟨rfl, rfl⟩⟩
  | k + 1 =>
    let prev := circuitBundle c k
    ⟨Step.circuit c k prev.1 prev.2.1 prev.2.2.1 prev.2.2.2.1, rfl, rfl, rfl,
      fun inp => by
        let pInp : Var (Inputs k) (F p) := ⟨prefixBits k inp.e, inp.baseX, inp.baseY⟩
        have hl := prev.2.2.2.2.1 pInp
        change prev.1.elaborated.localLength pInp + 28 = 25 + 28 * (k + 1)
        omega,
      fun inp i₀ => by
        let pInp : Var (Inputs k) (F p) := ⟨prefixBits k inp.e, inp.baseX, inp.baseY⟩
        have hl := prev.2.2.2.2.1 pInp
        constructor
        · change var { index := i₀ + prev.1.elaborated.localLength pInp + 3 + 20 } =
            var { index := i₀ + 28 * (k + 1) + 20 }
          congr 2; omega
        · change var { index := i₀ + prev.1.elaborated.localLength pInp + 3 + 21 } =
            var { index := i₀ + 28 * (k + 1) + 21 }
          congr 2; omega⟩

def circuit (c : CompleteCurveParams (F p)) (k : ℕ) :
    FormalCircuit (F p) (Inputs k) (Outputs k) :=
  let b := circuitBundle c k
  let elab' : ElaboratedCircuit (F p) (Inputs k) (Outputs k) b.1.main :=
    b.1.elaborated.withData {
      localLength := fun _ => 25 + 28 * k
      output := fun inp i₀ =>
        { b.1.elaborated.output inp i₀ with
          lastOut8X := var { index := i₀ + 28 * k + 20 }
          lastOut8Y := var { index := i₀ + 28 * k + 21 } }
    } (by
      refine ⟨b.2.2.2.2.1, ?_, List.Subset.refl _⟩
      intro inp i₀
      have ⟨hx, hy⟩ := b.2.2.2.2.2 inp i₀
      dsimp only
      rcases h : b.1.elaborated.output inp i₀ with ⟨w, cx, cy, lx, ly⟩
      rw [h] at hx hy
      dsimp only at hx hy
      subst hx hy
      rfl)
  { b.1 with
    elaborated := elab'
    Assumptions := Assumptions c k
    Spec := Spec c k
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have h := b.1.requirementsChannelsLawful inp ofs
      rw [b.2.2.2.1] at h
      exact h
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : b.1.Assumptions inp := by rw [b.2.1]; exact ha
      have hs := b.1.soundness ofs env iv inp hin ha' hc
      rw [b.2.2.1] at hs
      have hout_eq : elab'.output iv ofs = b.1.elaborated.output iv ofs := by
        rw [← elab'.output_eq, b.1.elaborated.output_eq]
      rw [hout_eq]
      exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : b.1.Assumptions inp := by rw [b.2.1]; exact ha
      exact b.1.completeness ofs env iv henv inp hin ha' }

end WinChain

/- `Circuit.foldlRange (k + 1)` loop summing the `k + 1` window outputs onto `dblLast`. -/
namespace AddChain

structure InputsN (m : ℕ) (F : Type) where
  initX : F
  initY : F
  winOuts : ProvableVector fieldPair m F
deriving ProvableStruct

abbrev Inputs (k : ℕ) : TypeMap := InputsN (k + 1)

def main (c : CompleteCurveParams (F p)) (k : ℕ) (input : Var (Inputs k) (F p)) :
    Circuit (F p) (Var fieldPair (F p)) :=
  Circuit.foldlRange (k + 1) (input.initX, input.initY)
    (fun acc i => MontgomeryAdd.circuit c.toCurveParams
      ⟨acc.1, acc.2, (input.winOuts[i]).1, (input.winOuts[i]).2⟩)
    (by intro pair offset; simp only [circuit_norm, MontgomeryAdd.circuit])
    ⟨3, by intro pair offset; simp only [circuit_norm, MontgomeryAdd.circuit]⟩

def Assumptions (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p)) : Prop :=
  ∃ (P : F p × F p) (e : Vector (F p) (3 * (k + 1))),
    c.onCurve P ∧ c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)) ∧
    (∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) ∧
    (input.initX, input.initY) = edwards2Montgomery (c.edSMul P (2 * 8 ^ (k + 1))) ∧
    (∀ j (hj : j < k + 1),
      input.winOuts[j] = edwards2Montgomery (c.edSMul P ((1 + winVal k e j hj) * 8 ^ j)))

def Spec (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p))
    (output : F p × F p) : Prop :=
  ∀ (P : F p × F p) (e : Vector (F p) (3 * (k + 1))),
    c.onCurve P → c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)) →
    (∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) →
    (input.initX, input.initY) = edwards2Montgomery (c.edSMul P (2 * 8 ^ (k + 1))) →
    (∀ j (hj : j < k + 1),
      input.winOuts[j] = edwards2Montgomery (c.edSMul P ((1 + winVal k e j hj) * 8 ^ j))) →
    output = edwards2Montgomery
      (c.edSMul P (2 * 8 ^ (k + 1) + cSum k + fromBits (e.map ZMod.val)))

instance elaborated (c : CompleteCurveParams (F p)) (k : ℕ) :
    ElaboratedCircuit (F p) (Inputs k) fieldPair (main c k) := by
  elaborate_circuit_with {
    localLength _ := 3 * (k + 1)
    output _ i₀ := (var { index := i₀ + 3 * k + 1 }, var { index := i₀ + 3 * k + 2 })
  } using by
    simp only [circuit_norm, Nat.add_sub_cancel, Nat.mul_comm]

private lemma add_step_math (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) {k m : ℕ} (hm : m < k + 1)
    (hord : c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)))
    (e : Vector (F p) (3 * (k + 1))) (he : ∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) :
    let a := 2 * 8 ^ (k + 1) + winSum k e m (by omega)
    let b := (1 + winVal k e m hm) * 8 ^ m
    (edwards2Montgomery (c.edSMul P b)).1 - (edwards2Montgomery (c.edSMul P a)).1 ≠ 0 ∧
    c.montAdd (edwards2Montgomery (c.edSMul P a)) (edwards2Montgomery (c.edSMul P b)) =
      edwards2Montgomery (c.edSMul P (2 * 8 ^ (k + 1) + winSum k e (m + 1) hm)) := by
  have hb_lt : (1 + winVal k e m hm) * 8 ^ m ≤ 8 ^ (k + 1) := by
    have hv := winVal_lt8 k e he m hm
    have h1 : (1 + winVal k e m hm) * 8 ^ m ≤ 8 * 8 ^ m := Nat.mul_le_mul_right _ (by omega)
    have h2 : 8 * 8 ^ m = 8 ^ (m + 1) := by rw [pow_succ']
    have h3 : 8 ^ (m + 1) ≤ 8 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hb_pos : 0 < (1 + winVal k e m hm) * 8 ^ m := Nat.mul_pos (by omega) (by positivity)
  have hws_lt := winSum_lt_two_pow k e he (m + 1) hm
  rw [winSum_succ k e m hm] at hws_lt
  have hpow : 2 ^ (3 * (k + 1) + 3) = 8 * 8 ^ (k + 1) := by
    rw [pow_add, ← pow8_eq]; ring
  have hsum_le : 2 * ((2 * 8 ^ (k + 1) + winSum k e m (by omega)) +
      (1 + winVal k e m hm) * 8 ^ m) ≤ 2 ^ (3 * (k + 1) + 3) := by omega
  have hu := c.edZSMul_mont_u_ne hP hord
    (a := ((2 * 8 ^ (k + 1) + winSum k e m (by omega) : ℕ) : ℤ))
    (b := (((1 + winVal k e m hm) * 8 ^ m : ℕ) : ℤ))
    (by positivity) (by omega) (by omega) (by omega)
    (by simp only [Int.natAbs_natCast]; omega)
    (by simp only [Int.natAbs_natCast]; omega)
    (by simp only [Int.natAbs_natCast]; omega)
  have hadd := c.montAdd_edwards2Montgomery_edSMul hP hord (by positivity) hb_pos (by omega) hsum_le
  simp only [c.edZSMul_ofNat] at hu
  rw [add_assoc, ← winSum_succ k e m hm] at hadd
  exact ⟨hu, hadd⟩

theorem soundness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Soundness (F p) (main c k) (Assumptions c k) (Spec c k) := by
  circuit_proof_start [MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  obtain ⟨h0, hSucc⟩ := h_holds
  simp only [Nat.zero_mod] at h0
  intro P e hP hord hbool hinit hwins
  let st (m : ℕ) : F p × F p :=
    match m with
    | 0 => (input_initX, input_initY)
    | m + 1 => (env.get (i₀ + m * 3 + 1), env.get (i₀ + m * 3 + 2))
  have hinv : ∀ m (hm : m ≤ k + 1),
      st m = edwards2Montgomery (c.edSMul P (2 * 8 ^ (k + 1) + winSum k e m hm)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [st, winSum_zero, add_zero]
      exact hinit
    | succ m ih =>
      have hm_lt : m < k + 1 := by omega
      have hih := ih (by omega)
      obtain ⟨hu, hadd⟩ := add_step_math c hP hm_lt hord e hbool
      have hwm := hwins m hm_lt
      have hwX := congrArg Prod.fst hwm
      have hwY := congrArg Prod.snd hwm
      cases m with
      | zero =>
        simp only [st] at hih ⊢
        have hiX := congrArg Prod.fst hih; dsimp only at hiX
        have hiY := congrArg Prod.snd hih; dsimp only at hiY
        have hstep := h0 (by rw [hiX, hwX]; exact hu)
        rw [hiX, hiY, hwX, hwY, Prod.mk.eta, Prod.mk.eta] at hstep
        have hres := hstep.trans hadd
        simp only [Nat.zero_mul, add_zero] at hres ⊢
        exact hres
      | succ m' =>
        simp only [st] at hih ⊢
        have hiX := congrArg Prod.fst hih; dsimp only at hiX
        have hiY := congrArg Prod.snd hih; dsimp only at hiY
        have hstep := hSucc m' hm_lt (by rw [hiX, hwX]; exact hu)
        rw [hiX, hiY, hwX, hwY, Prod.mk.eta, Prod.mk.eta] at hstep
        exact hstep.trans hadd
  have hfin := hinv (k + 1) (le_refl _)
  simp only [st, winSum_eq_cSum_add_fromBits, ← add_assoc, Nat.mul_comm k 3] at hfin
  exact hfin

theorem completeness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Completeness (F p) (main c k) (Assumptions c k) := by
  circuit_proof_start [MontgomeryAdd.circuit, MontgomeryAdd.Assumptions, MontgomeryAdd.Spec]
  obtain ⟨P, e, hP, hord, hbool, hinit, hwins⟩ := h_assumptions
  obtain ⟨h0, hSucc⟩ := h_env
  simp only [Nat.zero_mod] at h0 ⊢
  let st (m : ℕ) : F p × F p :=
    match m with
    | 0 => (input_initX, input_initY)
    | m + 1 => (env.get (i₀ + m * 3 + 1), env.get (i₀ + m * 3 + 2))
  have hinv : ∀ m (hm : m ≤ k + 1),
      st m = edwards2Montgomery (c.edSMul P (2 * 8 ^ (k + 1) + winSum k e m hm)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [st, winSum_zero, add_zero]
      exact hinit
    | succ m ih =>
      have hm_lt : m < k + 1 := by omega
      have hih := ih (by omega)
      obtain ⟨hu, hadd⟩ := add_step_math c hP hm_lt hord e hbool
      have hwm := hwins m hm_lt
      have hwX := congrArg Prod.fst hwm
      have hwY := congrArg Prod.snd hwm
      cases m with
      | zero =>
        simp only [st] at hih ⊢
        have hiX := congrArg Prod.fst hih; dsimp only at hiX
        have hiY := congrArg Prod.snd hih; dsimp only at hiY
        have hstep := h0 (by rw [hiX, hwX]; exact hu)
        rw [hiX, hiY, hwX, hwY, Prod.mk.eta, Prod.mk.eta] at hstep
        have hres := hstep.trans hadd
        simp only [Nat.zero_mul, add_zero] at hres ⊢
        exact hres
      | succ m' =>
        simp only [st] at hih ⊢
        have hiX := congrArg Prod.fst hih; dsimp only at hiX
        have hiY := congrArg Prod.snd hih; dsimp only at hiY
        have hstep := hSucc m' hm_lt (by rw [hiX, hwX]; exact hu)
        rw [hiX, hiY, hwX, hwY, Prod.mk.eta, Prod.mk.eta] at hstep
        exact hstep.trans hadd
  refine ⟨?_, ?_⟩
  · obtain ⟨hu, _⟩ := add_step_math c hP (m := 0) (by omega) hord e hbool
    have hiX := congrArg Prod.fst hinit; dsimp only at hiX
    have hwX := congrArg Prod.fst (hwins 0 (by omega))
    rw [hiX, hwX]
    simp only [winSum_zero, add_zero] at hu
    exact hu
  · intro i hi
    have hih := hinv (i + 1) (by omega)
    simp only [st] at hih
    have hiX := congrArg Prod.fst hih; dsimp only at hiX
    have hwX := congrArg Prod.fst (hwins (i + 1) hi)
    obtain ⟨hu, _⟩ := add_step_math c hP hi hord e hbool
    rw [hiX, hwX]
    exact hu

def circuit (c : CompleteCurveParams (F p)) (k : ℕ) :
    FormalCircuit (F p) (Inputs k) fieldPair where
  main := main c k
  elaborated := elaborated c k
  Assumptions := Assumptions c k
  Spec := Spec c k
  soundness := soundness c k
  completeness := completeness c k
  computableWitnesses := by
    have := Nat.le_mul_of_pos_left 3 (Nat.succ_pos k)
    computable_witnesses [MontgomeryAdd.circuit, add_one_mul, Nat.sub_one_mul, Nat.mul_comm]

end AddChain

structure InputsN (n : ℕ) (F : Type) where
  e : Vector F n
  baseX : F
  baseY : F
deriving ProvableStruct

abbrev Inputs (k : ℕ) : TypeMap := InputsN (3 * (k + 1))

structure Outputs (F : Type) where
  outX : F
  outY : F
  dblX : F
  dblY : F
deriving ProvableStruct

def main (c : CompleteCurveParams (F p)) (k : ℕ) (input : Var (Inputs k) (F p)) :
    Circuit (F p) (Var Outputs (F p)) := do
  let e2m ← Edwards2Montgomery.circuit (input.baseX, input.baseY)
  let chain ← WinChain.circuit c k ⟨input.e, e2m.1, e2m.2⟩
  let dblLast ← MontgomeryDouble.circuit c.toCurveParams (chain.lastOut8X, chain.lastOut8Y)
  let caddLast ← MontgomeryAdd.circuit c.toCurveParams ⟨chain.caccX, chain.caccY, dblLast.1, dblLast.2⟩
  let acc ← AddChain.circuit c k ⟨dblLast.1, dblLast.2, chain.winOuts⟩
  let m2e ← Montgomery2Edwards.circuit acc
  let cm2e ← Montgomery2Edwards.circuit caddLast
  let out ← BabyAdd.circuit c ⟨m2e, (-cm2e.1, cm2e.2)⟩
  return ⟨out.1, out.2, chain.lastOut8X, chain.lastOut8Y⟩

def Assumptions (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p)) : Prop :=
  (∀ i (_ : i < 3 * (k + 1)), IsBool input.e[i]) ∧
  c.onCurve (input.baseX, input.baseY) ∧
  c.HasOrderGt (input.baseX, input.baseY) (2 ^ (3 * (k + 1) + 3))

def Spec (c : CompleteCurveParams (F p)) (k : ℕ) (input : Inputs k (F p))
    (output : Outputs (F p)) : Prop :=
  (output.outX, output.outY) = c.edSMul (input.baseX, input.baseY) (fromBits (input.e.map ZMod.val)) ∧
  (output.dblX, output.dblY) = edwards2Montgomery (c.edSMul (input.baseX, input.baseY) (8 ^ (k + 1)))

instance elaborated (c : CompleteCurveParams (F p)) (k : ℕ) :
    ElaboratedCircuit (F p) (Inputs k) Outputs (main c k) := by
  elaborate_circuit_with {
    localLength _ := 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 6
    output _ i₀ :=
      ⟨var { index := i₀ + 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 4 },
       var { index := i₀ + 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 5 },
       var { index := i₀ + 2 + 28 * k + 20 },
       var { index := i₀ + 2 + 28 * k + 21 }⟩
  } using by
    simp +arith only [circuit_norm]

private lemma seg_post_math (c : CompleteCurveParams (F p)) {P : F p × F p}
    (hP : c.onCurve P) {k : ℕ} (hord : c.HasOrderGt P (2 ^ (3 * (k + 1) + 3)))
    (e : Vector (F p) (3 * (k + 1))) (he : ∀ i (_ : i < 3 * (k + 1)), IsBool e[i]) :
    let m (n : ℕ) := edwards2Montgomery (c.edSMul P n)
    let C := 2 * 8 ^ (k + 1) + cSum k
    let S := C + fromBits (e.map ZMod.val)
    (P.1 ≠ 0 ∧ 1 - P.2 ≠ 0) ∧
    2 * c.montB * (m (8 ^ (k + 1))).2 ≠ 0 ∧
    c.montDouble (m (8 ^ (k + 1))) = m (2 * 8 ^ (k + 1)) ∧
    (m (2 * 8 ^ (k + 1))).1 - (m (cSum k)).1 ≠ 0 ∧
    c.montAdd (m (cSum k)) (m (2 * 8 ^ (k + 1))) = m C ∧
    (m S).2 ≠ 0 ∧ (m S).1 + 1 ≠ 0 ∧ montgomery2Edwards (m S) = c.edSMul P S ∧
    (m C).2 ≠ 0 ∧ (m C).1 + 1 ≠ 0 ∧ montgomery2Edwards (m C) = c.edSMul P C := by
  have hpow : 2 ^ (3 * (k + 1) + 3) = 8 * 8 ^ (k + 1) := by
    rw [pow_add, ← pow8_eq]; ring
  have hcs_pos := cSum_pos k
  have hcs_lt := cSum_lt k
  have hws_lt := winSum_lt_two_pow k e he (k + 1) (le_refl _)
  rw [winSum_eq_cSum_add_fromBits] at hws_lt
  have h1_e2m := c.edZSMul_e2m_assumptions hP hord (z := (1 : ℕ)) (by decide)
    (by simp only [Int.natAbs_natCast]; omega)
  simp only [c.edZSMul_ofNat, c.edSMul_one] at h1_e2m
  have h8_m2e := c.edZSMul_m2e_assumptions hP hord (z := (8 ^ (k + 1) : ℕ)) (by positivity)
    (by simp only [Int.natAbs_natCast]; omega)
  simp only [c.edZSMul_ofNat] at h8_m2e
  have hdbl := c.montDouble_edwards2Montgomery_edSMul hP hord (k := 8 ^ (k + 1))
    (by positivity) (by omega)
  have hu_c := c.edZSMul_mont_u_ne hP hord (a := (cSum k : ℕ)) (b := (2 * 8 ^ (k + 1) : ℕ))
    (by omega) (by positivity) (by omega) (by omega)
    (by simp only [Int.natAbs_natCast]; omega)
    (by simp only [Int.natAbs_natCast]; omega)
    (by simp only [Int.natAbs_natCast]; omega)
  have hadd_c := c.montAdd_edwards2Montgomery_edSMul hP hord (k1 := cSum k) (k2 := 2 * 8 ^ (k + 1))
    hcs_pos (by positivity) (by omega) (by omega)
  rw [add_comm (cSum k) (2 * 8 ^ (k + 1))] at hadd_c
  simp only [c.edZSMul_ofNat] at hu_c
  have hS_e2m := c.edZSMul_e2m_assumptions hP hord
    (z := ((2 * 8 ^ (k + 1) + cSum k + fromBits (e.map ZMod.val) : ℕ) : ℤ))
    (by positivity) (by simp only [Int.natAbs_natCast]; omega)
  have hS_m2e := c.edZSMul_m2e_assumptions hP hord
    (z := ((2 * 8 ^ (k + 1) + cSum k + fromBits (e.map ZMod.val) : ℕ) : ℤ))
    (by positivity) (by simp only [Int.natAbs_natCast]; omega)
  have hC_e2m := c.edZSMul_e2m_assumptions hP hord
    (z := ((2 * 8 ^ (k + 1) + cSum k : ℕ) : ℤ))
    (by positivity) (by simp only [Int.natAbs_natCast]; omega)
  have hC_m2e := c.edZSMul_m2e_assumptions hP hord
    (z := ((2 * 8 ^ (k + 1) + cSum k : ℕ) : ℤ))
    (by positivity) (by simp only [Int.natAbs_natCast]; omega)
  simp only [c.edZSMul_ofNat] at hS_e2m hS_m2e hC_e2m hC_m2e
  exact ⟨⟨h1_e2m.1, h1_e2m.2.1⟩, h8_m2e.2.2, hdbl, hu_c, hadd_c,
    hS_m2e.1, hS_m2e.2.1, montgomery2Edwards_edwards2Montgomery hS_e2m.1 hS_e2m.2.1 hS_e2m.2.2 c.h2,
    hC_m2e.1, hC_m2e.2.1, montgomery2Edwards_edwards2Montgomery hC_e2m.1 hC_e2m.2.1 hC_e2m.2.2 c.h2⟩

theorem soundness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Soundness (F p) (main c k) (Assumptions c k) (Spec c k) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, MontgomeryAdd.circuit, MontgomeryAdd.Assumptions,
    MontgomeryAdd.Spec, AddChain.circuit, AddChain.Assumptions, AddChain.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec,
    BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec,
    WinChain.circuit, WinChain.Assumptions, WinChain.Spec]
  obtain ⟨hbool, hP, hord⟩ := h_assumptions
  obtain ⟨he2m, hchain, hdbl, hcadd, hacc, hm2e, hcm2e, hout⟩ := h_holds
  obtain ⟨he2m_a, h8_nz, hdbl_eq, hu_c, hcadd_eq, hSv, hSu, hSm2e, hCv, hCu, hCm2e⟩ :=
    seg_post_math c hP hord input_e hbool
  have he2m' := he2m he2m_a
  have hchain' := hchain ⟨hbool, (input_baseX, input_baseY), hP, hord, he2m'⟩
    (input_baseX, input_baseY) hP hord he2m'
  obtain ⟨hwins, hcacc, hout8⟩ := hchain'
  have hcX := congrArg Prod.fst hcacc; dsimp only at hcX
  have hcY := congrArg Prod.snd hcacc; dsimp only at hcY
  have hoX := congrArg Prod.fst hout8; dsimp only at hoX
  have hoY := congrArg Prod.snd hout8; dsimp only at hoY
  have hdbl' := hdbl (by rw [hoY]; exact h8_nz)
  rw [hoX, hoY, Prod.mk.eta] at hdbl'
  have hdbl'' := hdbl'.trans hdbl_eq
  have hdX := congrArg Prod.fst hdbl''; dsimp only at hdX
  have hdY := congrArg Prod.snd hdbl''; dsimp only at hdY
  have hcadd' := hcadd (by rw [hcX, hdX]; exact hu_c)
  rw [hcX, hcY, hdX, hdY, Prod.mk.eta, Prod.mk.eta] at hcadd'
  have hcadd'' := hcadd'.trans hcadd_eq
  have hcaX := congrArg Prod.fst hcadd''; dsimp only at hcaX
  have hcaY := congrArg Prod.snd hcadd''; dsimp only at hcaY
  have hacc' := hacc ⟨(input_baseX, input_baseY), input_e, hP, hord, hbool, hdbl'', hwins⟩
    (input_baseX, input_baseY) input_e hP hord hbool hdbl'' hwins
  have haX := congrArg Prod.fst hacc'; dsimp only at haX
  have haY := congrArg Prod.snd hacc'; dsimp only at haY
  have hm2e' := hm2e (by rw [haX, haY]; exact ⟨hSv, hSu⟩)
  rw [haX, haY, Prod.mk.eta] at hm2e'
  have hm2e'' := hm2e'.trans hSm2e
  have hcm2e' := hcm2e (by rw [hcaX, hcaY]; exact ⟨hCv, hCu⟩)
  rw [hcaX, hcaY, Prod.mk.eta] at hcm2e'
  have hcm2e'' := hcm2e'.trans hCm2e
  have hcmX := congrArg Prod.fst hcm2e''; dsimp only at hcmX
  have hcmY := congrArg Prod.snd hcm2e''; dsimp only at hcmY
  have hout' := (hout ⟨by rw [hm2e'']; exact c.edSMul_onCurve hP _,
    by rw [hcmX, hcmY]; exact c.edNeg_onCurve (c.edSMul_onCurve hP _)⟩).1
  rw [hm2e'', hcmX, hcmY] at hout'
  have h1 : i₀ + 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 1 + 1 + 1 + 1 =
      i₀ + 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 4 := by omega
  rw [h1] at hout'
  refine ⟨?_, hout8⟩
  rw [hout']
  change c.edAdd (c.edSMul (input_baseX, input_baseY)
      (2 * 8 ^ (k + 1) + cSum k + fromBits (input_e.map ZMod.val)))
    (edNeg (c.edSMul (input_baseX, input_baseY) (2 * 8 ^ (k + 1) + cSum k))) = _
  rw [add_comm (2 * 8 ^ (k + 1) + cSum k), c.edSMul_add hP,
    c.edAdd_edNeg_cancel_right (c.edSMul_onCurve hP _) (c.edSMul_onCurve hP _)]

theorem completeness (c : CompleteCurveParams (F p)) (k : ℕ) :
    Completeness (F p) (main c k) (Assumptions c k) := by
  circuit_proof_start [Edwards2Montgomery.circuit, Edwards2Montgomery.Assumptions,
    Edwards2Montgomery.Spec, MontgomeryDouble.circuit, MontgomeryDouble.Assumptions,
    MontgomeryDouble.Spec, MontgomeryAdd.circuit, MontgomeryAdd.Assumptions,
    MontgomeryAdd.Spec, AddChain.circuit, AddChain.Assumptions, AddChain.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec,
    BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec,
    WinChain.circuit, WinChain.Assumptions, WinChain.Spec]
  obtain ⟨hbool, hP, hord⟩ := h_assumptions
  obtain ⟨he2m, hchain, hdbl, hcadd, hacc, hm2e, hcm2e, _⟩ := h_env
  obtain ⟨he2m_a, h8_nz, hdbl_eq, hu_c, hcadd_eq, hSv, hSu, hSm2e, hCv, hCu, hCm2e⟩ :=
    seg_post_math c hP hord input_e hbool
  have he2m' := he2m he2m_a
  have hchain' := hchain ⟨hbool, (input_baseX, input_baseY), hP, hord, he2m'⟩
    (input_baseX, input_baseY) hP hord he2m'
  obtain ⟨hwins, hcacc, hout8⟩ := hchain'
  have hcX := congrArg Prod.fst hcacc; dsimp only at hcX
  have hcY := congrArg Prod.snd hcacc; dsimp only at hcY
  have hoX := congrArg Prod.fst hout8; dsimp only at hoX
  have hoY := congrArg Prod.snd hout8; dsimp only at hoY
  have hdbl' := hdbl (by rw [hoY]; exact h8_nz)
  rw [hoX, hoY, Prod.mk.eta] at hdbl'
  have hdbl'' := hdbl'.trans hdbl_eq
  have hdX := congrArg Prod.fst hdbl''; dsimp only at hdX
  have hdY := congrArg Prod.snd hdbl''; dsimp only at hdY
  have hcadd' := hcadd (by rw [hcX, hdX]; exact hu_c)
  rw [hcX, hcY, hdX, hdY, Prod.mk.eta, Prod.mk.eta] at hcadd'
  have hcadd'' := hcadd'.trans hcadd_eq
  have hcaX := congrArg Prod.fst hcadd''; dsimp only at hcaX
  have hcaY := congrArg Prod.snd hcadd''; dsimp only at hcaY
  have hacc' := hacc ⟨(input_baseX, input_baseY), input_e, hP, hord, hbool, hdbl'', hwins⟩
    (input_baseX, input_baseY) input_e hP hord hbool hdbl'' hwins
  have haX := congrArg Prod.fst hacc'; dsimp only at haX
  have haY := congrArg Prod.snd hacc'; dsimp only at haY
  have hm2e' := hm2e (by rw [haX, haY]; exact ⟨hSv, hSu⟩)
  rw [haX, haY, Prod.mk.eta] at hm2e'
  have hm2e'' := hm2e'.trans hSm2e
  have hcm2e' := hcm2e (by rw [hcaX, hcaY]; exact ⟨hCv, hCu⟩)
  rw [hcaX, hcaY, Prod.mk.eta] at hcm2e'
  have hcm2e'' := hcm2e'.trans hCm2e
  have hcmX := congrArg Prod.fst hcm2e''; dsimp only at hcmX
  have hcmY := congrArg Prod.snd hcm2e''; dsimp only at hcmY
  exact ⟨he2m_a,
    ⟨hbool, (input_baseX, input_baseY), hP, hord, he2m'⟩,
    by rw [hoY]; exact h8_nz,
    by rw [hcX, hdX]; exact hu_c,
    ⟨(input_baseX, input_baseY), input_e, hP, hord, hbool, hdbl'', hwins⟩,
    by rw [haX, haY]; exact ⟨hSv, hSu⟩,
    by rw [hcaX, hcaY]; exact ⟨hCv, hCu⟩,
    ⟨by rw [hm2e'']; exact c.edSMul_onCurve hP _,
     by rw [hcmX, hcmY]; exact c.edNeg_onCurve (c.edSMul_onCurve hP _)⟩⟩

def circuit (c : CompleteCurveParams (F p)) (k : ℕ) :
    FormalCircuit (F p) (Inputs k) Outputs where
  main := main c k
  elaborated := elaborated c k
  Assumptions := Assumptions c k
  Spec := Spec c k
  soundness := soundness c k
  completeness := completeness c k
  computableWitnesses := by
    have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    computable_witnesses [Edwards2Montgomery.circuit,
      MontgomeryDouble.circuit, MontgomeryAdd.circuit, AddChain.circuit,
      Montgomery2Edwards.circuit, BabyAdd.circuit,
      Nat.add_zero, Nat.mul_succ, Nat.succ_eq_add_one, hmul]

end SegmentMulFix

/-! ## EscalarMulFix (`escalarmulfix.circom`) -/

namespace EscalarMulFix

/-- Slice `len` bits starting at `start` from an `n`-bit vector, zero-padding past `n`. -/
def sliceBits (n start len : ℕ) (e : Vector (Expression (F p)) n) :
    Vector (Expression (F p)) len :=
  Vector.ofFn fun (j : Fin len) =>
    if h : start + j.val < n then e[start + j.val]'h else 0

def sliceBitsVal (n start len : ℕ) (e : Vector (F p) n) : Vector (F p) len :=
  Vector.ofFn fun (j : Fin len) =>
    if h : start + j.val < n then e[start + j.val]'h else 0

@[local computable_witnesses_law]
private lemma eval_sliceBits (n start len : ℕ) (e : Vector (Expression (F p)) n)
    (env : Environment (F p)) :
    eval env (sliceBits n start len e) = sliceBitsVal n start len (eval env e) := by
  apply Vector.ext
  intro j hj
  simp only [sliceBits, sliceBitsVal, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs with h
  · simp
  · simp [Expression.eval]

private lemma sliceBitsVal_isBool (n start len : ℕ) (e : Vector (F p) n)
    (he : ∀ i (_ : i < n), IsBool e[i]) :
    ∀ j (_ : j < len), IsBool (sliceBitsVal n start len e)[j] := by
  intro j hj
  simp only [sliceBitsVal, Vector.getElem_ofFn]
  split_ifs with h
  · exact he (start + j) h
  · exact Or.inl rfl

private lemma fromBits_slice_pad (n len : ℕ) (hlen : n ≤ len) (e : Vector (F p) n) :
    fromBits ((sliceBitsVal n 0 len e).map ZMod.val) = fromBits (e.map ZMod.val) := by
  have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
      Fin.foldl m (fun acc (i : Fin m) => acc + f i.val) 0 = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have h1 : fromBits ((sliceBitsVal n 0 len e).map ZMod.val) =
      ∑ i ∈ Finset.range len, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold len]
    congr 1; funext acc i
    dsimp only [sliceBitsVal]
    simp only [Vector.getElem_map, Vector.getElem_ofFn, Nat.zero_add]
    split_ifs <;> simp
  have h2 : fromBits (e.map ZMod.val) =
      ∑ i ∈ Finset.range n, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold n]
    congr 1; funext acc i; simp [i.isLt]
  rw [h1, h2]
  symm
  apply Finset.sum_subset (Finset.range_mono hlen)
  intro i _ hni
  simp only [Finset.mem_range] at hni
  simp [hni]

private lemma fromBits_split (n k : ℕ) (hk : k ≤ n) (e : Vector (F p) n)
    (len : ℕ) (hlen : n - k ≤ len) :
    fromBits ((sliceBitsVal n 0 k e).map ZMod.val) +
      fromBits ((sliceBitsVal n k len e).map ZMod.val) * 2 ^ k =
    fromBits (e.map ZMod.val) := by
  have hfold : ∀ (m : ℕ) (f : ℕ → ℕ),
      Fin.foldl m (fun acc (i : Fin m) => acc + f i.val) 0 = ∑ i ∈ Finset.range m, f i := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ_last, Finset.sum_range_succ]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
  have h1 : fromBits ((sliceBitsVal n 0 k e).map ZMod.val) =
      ∑ i ∈ Finset.range k, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold k]
    congr 1; funext acc i
    have hi : i.val < n := by omega
    simp [sliceBitsVal, hi]
  have h2 : fromBits ((sliceBitsVal n k len e).map ZMod.val) * 2 ^ k =
      ∑ i ∈ Finset.range len, (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ (k + i) := by
    have h2a : fromBits ((sliceBitsVal n k len e).map ZMod.val) =
        ∑ i ∈ Finset.range len, (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ i := by
      rw [fromBits, ← hfold len]
      congr 1; funext acc i
      dsimp only [sliceBitsVal]
      simp only [Vector.getElem_map, Vector.getElem_ofFn]
      split_ifs <;> simp
    rw [h2a, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, mul_assoc, mul_comm (2 ^ i)]
  have h2' : ∑ i ∈ Finset.range len, (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ (k + i) =
      ∑ i ∈ Finset.range (n - k), (if h : k + i < n then (e[k + i]'h).val else 0) * 2 ^ (k + i) := by
    symm
    apply Finset.sum_subset (Finset.range_mono hlen)
    intro i _ hni
    simp only [Finset.mem_range] at hni
    have : ¬(k + i < n) := by omega
    simp [this]
  have h3 : fromBits (e.map ZMod.val) =
      ∑ i ∈ Finset.range n, (if h : i < n then (e[i]'h).val else 0) * 2 ^ i := by
    rw [fromBits, ← hfold n]
    congr 1; funext acc i; simp [i.isLt]
  rw [h1, h2, h2', h3]
  have hsplit := Finset.sum_range_add
    (fun i => (if h : i < n then (e[i]'h).val else 0) * 2 ^ i) k (n - k)
  rw [show k + (n - k) = n by omega] at hsplit
  exact hsplit.symm

attribute [irreducible] sliceBits sliceBitsVal

/-- Window index `k = nWindows - 1` for the final segment of `EscalarMulFix(n)` when `n > 246`. -/
def lastSegK (n : ℕ) : ℕ := (n - 247) / 3

/-- Order condition for `EscalarMulFix`: `base` lies on `c`, and both `base` and `[2^246] base`
have order `> 2^249`. Holds for every generator of the BabyJubjub (`l > 2^250`) and Jubjub
(`l > 2^251`) prime-order subgroups. -/
def ValidBase (c : CompleteCurveParams (F p)) (base : F p × F p) : Prop :=
  c.onCurve base ∧ c.HasOrderGt base (2 ^ 249) ∧ c.HasOrderGt (c.edSMul base (2 ^ 246)) (2 ^ 249)

lemma ValidBase.ofHasOddOrderGt {c : CompleteCurveParams (F p)} {base : F p × F p}
    (h : c.HasOddOrderGt base (2 ^ 249)) : ValidBase c base :=
  ⟨h.onCurve, h.hasOrderGt, (h.two_pow_mul 246).hasOrderGt⟩

def Assumptions (n : ℕ) (e : Vector (F p) n) : Prop :=
  ∀ i (_ : i < n), IsBool e[i]

def Spec (c : CompleteCurveParams (F p)) (base : F p × F p) (n : ℕ)
    (e : Vector (F p) n) (output : F p × F p) : Prop :=
  output = c.edSMul base (fromBits (e.map ZMod.val))

private lemma edAdd_edSMul_edSMul (c : CompleteCurveParams (F p)) {P : F p × F p} (hP : c.onCurve P)
    (m k0 k1 : ℕ) :
    c.edAdd (c.edSMul P k0) (c.edSMul (c.edSMul P m) k1) = c.edSMul P (k0 + k1 * m) := by
  rw [← c.edSMul_mul hP m k1, mul_comm m k1, ← c.edSMul_add hP k0 (k1 * m)]

def segLen (k : ℕ) : ℕ := 31 * k + 47

def totalOutBase (n : ℕ) : ℕ :=
  if n ≤ 246 then 31 * ((n - 1) / 3) + 45
  else segLen 81 + 2 + segLen (lastSegK n) + 4

def totalLen (n : ℕ) : ℕ := totalOutBase n + 2

namespace OneSeg

def main (c : CompleteCurveParams (F p)) (base : F p × F p) (n k : ℕ)
    (e : Var (fields n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let seg ← SegmentMulFix.circuit c k
    ⟨sliceBits n 0 (3 * (k + 1)) e, Expression.const base.1, Expression.const base.2⟩
  return (seg.outX, seg.outY)

instance elaborated (c : CompleteCurveParams (F p)) (base : F p × F p) (n k : ℕ) :
    ElaboratedCircuit (F p) (fields n) fieldPair (main c base n k) := by
  elaborate_circuit_with {
    localLength _ := segLen k
    output _ i₀ := (var { index := i₀ + (31 * k + 45) }, var { index := i₀ + (31 * k + 46) })
  } using by
    simp +arith only [circuit_norm, segLen]

theorem soundness (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n k : ℕ)
    (hn1 : 1 ≤ n) (h246 : n ≤ 246) (hk : k = (n - 1) / 3) :
    Soundness (F p) (main c base n k) (Assumptions n) (Spec c base n) := by
  circuit_proof_start [SegmentMulFix.circuit, SegmentMulFix.Assumptions, SegmentMulFix.Spec]
  have hbool : ∀ i (_ : i < n), IsBool input[i] := h_assumptions
  have hord : c.HasOrderGt base (2 ^ (3 * (k + 1) + 3)) :=
    hbase.2.1.mono (Nat.pow_le_pow_right (by decide) (by omega))
  have he_eval : eval env (sliceBits n 0 (3 * (k + 1)) input_var) =
      sliceBitsVal n 0 (3 * (k + 1)) input := by
    rw [eval_sliceBits, h_input]
  have he_bool : ∀ j (_ : j < 3 * (k + 1)),
      IsBool (eval env (sliceBits n 0 (3 * (k + 1)) input_var))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) he_eval]
    exact sliceBitsVal_isBool n 0 (3 * (k + 1)) input hbool j hj
  have hseg := (h_holds ⟨he_bool, hbase.1, hord⟩).1
  rw [he_eval, fromBits_slice_pad n (3 * (k + 1)) (by omega)] at hseg
  have hidx1 : i₀ + (31 * k + 45) = i₀ + 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 4 := by
    omega
  have hidx2 : i₀ + (31 * k + 46) = i₀ + 2 + (25 + 28 * k) + 4 + 3 + 3 * (k + 1) + 2 + 2 + 5 := by
    omega
  rw [hidx1, hidx2]
  exact hseg

theorem completeness (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n k : ℕ)
    (h246 : n ≤ 246) (hk : k = (n - 1) / 3) :
    Completeness (F p) (main c base n k) (Assumptions n) := by
  circuit_proof_start [SegmentMulFix.circuit, SegmentMulFix.Assumptions, SegmentMulFix.Spec]
  have hbool : ∀ i (_ : i < n), IsBool input[i] := h_assumptions
  have hord : c.HasOrderGt base (2 ^ (3 * (k + 1) + 3)) :=
    hbase.2.1.mono (Nat.pow_le_pow_right (by decide) (by omega))
  have he_bool : ∀ j (_ : j < 3 * (k + 1)),
      IsBool (eval env.toEnvironment (sliceBits n 0 (3 * (k + 1)) input_var))[j] := by
    intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_sliceBits n 0 (3 * (k + 1)) input_var env.toEnvironment).trans
        (congrArg (sliceBitsVal n 0 (3 * (k + 1))) h_input))
    rw [hw]
    exact sliceBitsVal_isBool n 0 (3 * (k + 1)) input hbool j hj
  exact ⟨he_bool, hbase.1, hord⟩

theorem computableWitnesses (c : CompleteCurveParams (F p)) (base : F p × F p) (n k : ℕ) :
    FormalCircuitBase.ComputableWitnesses (main c base n k) := by
  computable_witnesses [SegmentMulFix.circuit]

end OneSeg

namespace TwoSeg

def main (c : CompleteCurveParams (F p)) (base : F p × F p) (n k0 : ℕ)
    (e : Var (fields n) (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let seg0 ← SegmentMulFix.circuit c k0
    ⟨sliceBits n 0 (3 * (k0 + 1)) e, Expression.const base.1, Expression.const base.2⟩
  let base1 ← Montgomery2Edwards.circuit (seg0.dblX, seg0.dblY)
  let seg1 ← SegmentMulFix.circuit c (lastSegK n)
    ⟨sliceBits n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) e, base1.1, base1.2⟩
  BabyAdd.circuit c ⟨(seg0.outX, seg0.outY), (seg1.outX, seg1.outY)⟩

instance elaborated (c : CompleteCurveParams (F p)) (base : F p × F p) (n k0 : ℕ) :
    ElaboratedCircuit (F p) (fields n) fieldPair (main c base n k0) := by
  elaborate_circuit_with {
    localLength _ := segLen k0 + 2 + segLen (lastSegK n) + 6
    output _ i₀ :=
      (var { index := i₀ + (segLen k0 + 2 + segLen (lastSegK n) + 4) },
       var { index := i₀ + (segLen k0 + 2 + segLen (lastSegK n) + 5) })
  } using by
    simp +arith only [circuit_norm, segLen]

private lemma bridge_math (c : CompleteCurveParams (F p)) {base : F p × F p}
    (hbase : c.onCurve base) {k0 k1 : ℕ}
    (hord1 : c.HasOrderGt (c.edSMul base (8 ^ (k0 + 1))) (2 ^ (3 * (k1 + 1) + 3))) :
    let m := edwards2Montgomery (c.edSMul base (8 ^ (k0 + 1)))
    m.2 ≠ 0 ∧ m.1 + 1 ≠ 0 ∧ montgomery2Edwards m = c.edSMul base (8 ^ (k0 + 1)) := by
  have hP := c.edSMul_onCurve hbase (8 ^ (k0 + 1))
  have hge : 2 * 1 ≤ 2 ^ (3 * (k1 + 1) + 3) := by
    have : 2 ^ 6 ≤ 2 ^ (3 * (k1 + 1) + 3) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have he2m := c.edZSMul_e2m_assumptions hP hord1 (z := (1 : ℕ)) (by decide) (by simp; omega)
  have hm2e := c.edZSMul_m2e_assumptions hP hord1 (z := (1 : ℕ)) (by decide) (by simp; omega)
  simp only [c.edZSMul_ofNat, c.edSMul_one] at he2m hm2e
  exact ⟨hm2e.1, hm2e.2.1, montgomery2Edwards_edwards2Montgomery he2m.1 he2m.2.1 he2m.2.2 c.h2⟩

theorem soundness (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n k0 : ℕ)
    (hk0 : k0 = 81) (h246 : ¬ n ≤ 246) (hn492 : n ≤ 492) :
    Soundness (F p) (main c base n k0) (Assumptions n) (Spec c base n) := by
  circuit_proof_start [SegmentMulFix.circuit, SegmentMulFix.Assumptions, SegmentMulFix.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec,
    BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  have hbool : ∀ i (_ : i < n), IsBool input[i] := h_assumptions
  have hord0' : c.HasOrderGt base (2 ^ (3 * (k0 + 1) + 3)) := by
    rw [hk0]; exact hbase.2.1
  have h8_eq : 8 ^ (k0 + 1) = 2 ^ (3 * (k0 + 1)) := by rw [pow_mul]; norm_num
  have hord1' : c.HasOrderGt (c.edSMul base (8 ^ (k0 + 1))) (2 ^ (3 * (lastSegK n + 1) + 3)) := by
    rw [h8_eq, hk0]
    exact hbase.2.2.mono (Nat.pow_le_pow_right (by decide) (by unfold lastSegK; omega))
  obtain ⟨hseg0, hm2e, hseg1, hadd⟩ := h_holds
  have he0_eval : eval env (sliceBits n 0 (3 * (k0 + 1)) input_var) =
      sliceBitsVal n 0 (3 * (k0 + 1)) input := by
    rw [eval_sliceBits, h_input]
  have he1_eval : eval env (sliceBits n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input_var) =
      sliceBitsVal n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input := by
    rw [eval_sliceBits, h_input]
  have he0_bool : ∀ j (_ : j < 3 * (k0 + 1)),
      IsBool (eval env (sliceBits n 0 (3 * (k0 + 1)) input_var))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) he0_eval]
    exact sliceBitsVal_isBool n 0 (3 * (k0 + 1)) input hbool j hj
  have he1_bool : ∀ j (_ : j < 3 * (lastSegK n + 1)),
      IsBool (eval env (sliceBits n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input_var))[j] := by
    intro j hj
    rw [congrArg (fun v => v[j]'hj) he1_eval]
    exact sliceBitsVal_isBool n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input hbool j hj
  have hseg0' := hseg0 ⟨he0_bool, hbase.1, hord0'⟩
  obtain ⟨hmv, hmu, hm2e_id⟩ := bridge_math c hbase.1 hord1'
  have hdX := congrArg Prod.fst hseg0'.2; dsimp only at hdX
  have hdY := congrArg Prod.snd hseg0'.2; dsimp only at hdY
  have hm2e' := hm2e (by rw [hdX, hdY]; exact ⟨hmv, hmu⟩)
  rw [hdX, hdY, Prod.mk.eta] at hm2e'
  have hbase1 := hm2e'.trans hm2e_id
  have hb1X := congrArg Prod.fst hbase1; dsimp only at hb1X
  have hb1Y := congrArg Prod.snd hbase1; dsimp only at hb1Y
  have hseg1' := (hseg1 ⟨he1_bool,
    by rw [hb1X, hb1Y, Prod.mk.eta]; exact c.edSMul_onCurve hbase.1 _,
    by rw [hb1X, hb1Y, Prod.mk.eta]; exact hord1'⟩).1
  rw [hb1X, hb1Y, Prod.mk.eta] at hseg1'
  have hadd' := (hadd ⟨by rw [hseg0'.1]; exact c.edSMul_onCurve hbase.1 _,
    by rw [hseg1']; exact c.edSMul_onCurve (c.edSMul_onCurve hbase.1 _) _⟩).1
  rw [hseg0'.1, hseg1', he0_eval, he1_eval, h8_eq] at hadd'
  have hcomb := edAdd_edSMul_edSMul c hbase.1 (2 ^ (3 * (k0 + 1)))
    (fromBits ((sliceBitsVal n 0 (3 * (k0 + 1)) input).map ZMod.val))
    (fromBits ((sliceBitsVal n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input).map ZMod.val))
  have hfb := fromBits_split n (3 * (k0 + 1)) (by omega) input (3 * (lastSegK n + 1))
    (by unfold lastSegK; omega)
  have hidx1 : i₀ + (segLen k0 + 2 + segLen (lastSegK n) + 4) =
      i₀ + (2 + (25 + 28 * k0) + 4 + 3 + 3 * (k0 + 1) + 2 + 2 + 6) + 2 +
        (2 + (25 + 28 * lastSegK n) + 4 + 3 + 3 * (lastSegK n + 1) + 2 + 2 + 6) + 1 + 1 + 1 + 1 := by
    unfold segLen; omega
  have hidx2 : i₀ + (segLen k0 + 2 + segLen (lastSegK n) + 5) =
      i₀ + (2 + (25 + 28 * k0) + 4 + 3 + 3 * (k0 + 1) + 2 + 2 + 6) + 2 +
        (2 + (25 + 28 * lastSegK n) + 4 + 3 + 3 * (lastSegK n + 1) + 2 + 2 + 6) + 5 := by
    unfold segLen; omega
  rw [hidx1, hidx2]
  exact hadd'.trans (hcomb.trans (by rw [hfb]))

theorem completeness (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n k0 : ℕ)
    (hk0 : k0 = 81) (h246 : ¬ n ≤ 246) (hn492 : n ≤ 492) :
    Completeness (F p) (main c base n k0) (Assumptions n) := by
  circuit_proof_start [SegmentMulFix.circuit, SegmentMulFix.Assumptions, SegmentMulFix.Spec,
    Montgomery2Edwards.circuit, Montgomery2Edwards.Assumptions, Montgomery2Edwards.Spec,
    BabyAdd.circuit, BabyAdd.Assumptions, BabyAdd.Spec]
  have hbool : ∀ i (_ : i < n), IsBool input[i] := h_assumptions
  have hord0' : c.HasOrderGt base (2 ^ (3 * (k0 + 1) + 3)) := by
    rw [hk0]; exact hbase.2.1
  have h8_eq : 8 ^ (k0 + 1) = 2 ^ (3 * (k0 + 1)) := by rw [pow_mul]; norm_num
  have hord1' : c.HasOrderGt (c.edSMul base (8 ^ (k0 + 1))) (2 ^ (3 * (lastSegK n + 1) + 3)) := by
    rw [h8_eq, hk0]
    exact hbase.2.2.mono (Nat.pow_le_pow_right (by decide) (by unfold lastSegK; omega))
  obtain ⟨hseg0, hm2e, hseg1, _⟩ := h_env
  have he0_bool : ∀ j (_ : j < 3 * (k0 + 1)),
      IsBool (eval env.toEnvironment (sliceBits n 0 (3 * (k0 + 1)) input_var))[j] := by
    intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_sliceBits n 0 (3 * (k0 + 1)) input_var env.toEnvironment).trans
        (congrArg (sliceBitsVal n 0 (3 * (k0 + 1))) h_input))
    rw [hw]
    exact sliceBitsVal_isBool n 0 (3 * (k0 + 1)) input hbool j hj
  have he1_bool : ∀ j (_ : j < 3 * (lastSegK n + 1)),
      IsBool (eval env.toEnvironment (sliceBits n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input_var))[j] := by
    intro j hj
    have hw := congrArg (fun v => v[j]'hj)
      ((eval_sliceBits n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input_var env.toEnvironment).trans
        (congrArg (sliceBitsVal n (3 * (k0 + 1)) (3 * (lastSegK n + 1))) h_input))
    rw [hw]
    exact sliceBitsVal_isBool n (3 * (k0 + 1)) (3 * (lastSegK n + 1)) input hbool j hj
  have hseg0' := hseg0 ⟨he0_bool, hbase.1, hord0'⟩
  obtain ⟨hmv, hmu, hm2e_id⟩ := bridge_math c hbase.1 hord1'
  have hdX := congrArg Prod.fst hseg0'.2; dsimp only at hdX
  have hdY := congrArg Prod.snd hseg0'.2; dsimp only at hdY
  have hm2e' := hm2e (by rw [hdX, hdY]; exact ⟨hmv, hmu⟩)
  rw [hdX, hdY, Prod.mk.eta] at hm2e'
  have hbase1 := hm2e'.trans hm2e_id
  have hb1X := congrArg Prod.fst hbase1; dsimp only at hb1X
  have hb1Y := congrArg Prod.snd hbase1; dsimp only at hb1Y
  have hseg1' := (hseg1 ⟨he1_bool,
    by rw [hb1X, hb1Y, Prod.mk.eta]; exact c.edSMul_onCurve hbase.1 _,
    by rw [hb1X, hb1Y, Prod.mk.eta]; exact hord1'⟩).1
  rw [hb1X, hb1Y, Prod.mk.eta] at hseg1'
  exact ⟨⟨he0_bool, hbase.1, hord0'⟩,
    by rw [hdX, hdY]; exact ⟨hmv, hmu⟩,
    ⟨he1_bool,
      by rw [hb1X, hb1Y, Prod.mk.eta]; exact c.edSMul_onCurve hbase.1 _,
      by rw [hb1X, hb1Y, Prod.mk.eta]; exact hord1'⟩,
    ⟨by rw [hseg0'.1]; exact c.edSMul_onCurve hbase.1 _,
     by rw [hseg1']; exact c.edSMul_onCurve (c.edSMul_onCurve hbase.1 _) _⟩⟩

theorem computableWitnesses (c : CompleteCurveParams (F p)) (base : F p × F p) (n k0 : ℕ) :
    FormalCircuitBase.ComputableWitnesses (main c base n k0) := by
  computable_witnesses [SegmentMulFix.circuit, Montgomery2Edwards.circuit, BabyAdd.circuit]

end TwoSeg

def main (c : CompleteCurveParams (F p)) (base : F p × F p) (n : ℕ)
    (e : Var (fields n) (F p)) : Circuit (F p) (Var fieldPair (F p)) :=
  if _h246 : n ≤ 246 then
    OneSeg.main c base n ((n - 1) / 3) e
  else
    TwoSeg.main c base n 81 e

private lemma winChain_channelsWithGuarantees (c : CompleteCurveParams (F p)) :
    ∀ k, (SegmentMulFix.WinChain.circuitBundle c k).1.elaborated.channelsWithGuarantees = []
  | 0 => rfl
  | k + 1 => by
    have ih := winChain_channelsWithGuarantees c k
    change (SegmentMulFix.WinChain.Step.elaborated c k
      (SegmentMulFix.WinChain.circuitBundle c k).1).channelsWithGuarantees = []
    unfold SegmentMulFix.WinChain.Step.elaborated
    simp only [circuit_norm, ih]

instance elaborated (c : CompleteCurveParams (F p)) (base : F p × F p) (n : ℕ) :
    ElaboratedCircuit (F p) (fields n) fieldPair (main c base n) where
  localLength _ := totalLen n
  output _ i₀ := (var { index := i₀ + totalOutBase n }, var { index := i₀ + totalOutBase n + 1 })
  localLength_eq input offset := by
    unfold main totalLen totalOutBase
    split_ifs with h246
    · have h := (OneSeg.elaborated c base n ((n - 1) / 3)).localLength_eq input offset
      simp only [circuit_norm, segLen] at h
      rw [Circuit.localLength, h]
    · have h := (TwoSeg.elaborated c base n 81).localLength_eq input offset
      simp only [circuit_norm, segLen] at h
      rw [Circuit.localLength, h]; unfold segLen; omega
  output_eq input offset := by
    unfold main totalOutBase
    split_ifs with h246
    · have h := (OneSeg.elaborated c base n ((n - 1) / 3)).output_eq input offset
      simp only [circuit_norm] at h
      rw [Circuit.output, h]
      exact Prod.ext (congrArg var (congrArg _ (by omega))) (congrArg var (congrArg _ (by omega)))
    · have h := (TwoSeg.elaborated c base n 81).output_eq input offset
      simp only [circuit_norm] at h
      rw [Circuit.output, h]
      exact Prod.ext (congrArg var (congrArg _ (by omega))) (congrArg var (congrArg _ (by omega)))
  subcircuitsConsistent input offset := by
    unfold main
    split_ifs with h246
    · exact (OneSeg.elaborated c base n ((n - 1) / 3)).subcircuitsConsistent input offset
    · exact (TwoSeg.elaborated c base n 81).subcircuitsConsistent input offset
  channelsLawful input offset := by
    unfold main
    split_ifs with h246
    · have h := (OneSeg.elaborated c base n ((n - 1) / 3)).channelsLawful input offset
      simp only [circuit_norm, winChain_channelsWithGuarantees] at h ⊢
      exact h
    · have h := (TwoSeg.elaborated c base n 81).channelsLawful input offset
      simp only [circuit_norm, winChain_channelsWithGuarantees, List.append_nil] at h ⊢
      exact h

theorem soundness (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n : ℕ) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    Soundness (F p) (main c base n) (Assumptions n) (Spec c base n) := by
  by_cases h246 : n ≤ 246
  · intro offset env input_var input h_input h_assumptions h_holds
    have h_holds' : ConstraintsHold.Soundness env
        ((OneSeg.main c base n ((n - 1) / 3) input_var).operations offset) := by
      simp only [main, h246, ↓reduceDIte] at h_holds
      exact h_holds
    have hres := OneSeg.soundness c base hbase n ((n - 1) / 3) hn1 h246 rfl offset env input_var
      input h_input h_assumptions h_holds'
    have hout : eval env ((elaborated c base n).output input_var offset) =
        eval env ((OneSeg.elaborated c base n ((n - 1) / 3)).output input_var offset) := by
      simp only [circuit_norm, totalOutBase, h246, ↓reduceIte]
      exact Prod.ext (congrArg env.get (by omega)) (congrArg env.get (by omega))
    simp only [hout, main, h246, ↓reduceDIte]
    exact hres
  · intro offset env input_var input h_input h_assumptions h_holds
    have h_holds' : ConstraintsHold.Soundness env
        ((TwoSeg.main c base n 81 input_var).operations offset) := by
      simp only [main, h246, ↓reduceDIte] at h_holds
      exact h_holds
    have hres := TwoSeg.soundness c base hbase n 81 rfl h246 hn492 offset env input_var input
      h_input h_assumptions h_holds'
    have hout : eval env ((elaborated c base n).output input_var offset) =
        eval env ((TwoSeg.elaborated c base n 81).output input_var offset) := by
      simp only [circuit_norm, totalOutBase, h246, ↓reduceIte]
      exact Prod.ext (congrArg env.get (by omega)) (congrArg env.get (by omega))
    simp only [hout, main, h246, ↓reduceDIte]
    exact hres

theorem completeness (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n : ℕ) (hn492 : n ≤ 492) :
    Completeness (F p) (main c base n) (Assumptions n) := by
  by_cases h246 : n ≤ 246
  · intro offset env input_var h_env input h_input h_assumptions
    have h_env' : env.UsesLocalWitnessesCompleteness offset
        ((OneSeg.main c base n ((n - 1) / 3) input_var).operations offset) := by
      simp only [main, h246, ↓reduceDIte] at h_env
      exact h_env
    have hres := OneSeg.completeness c base hbase n ((n - 1) / 3) h246 rfl offset env input_var
      h_env' input h_input h_assumptions
    simp only [main, h246, ↓reduceDIte]
    exact hres
  · intro offset env input_var h_env input h_input h_assumptions
    have h_env' : env.UsesLocalWitnessesCompleteness offset
        ((TwoSeg.main c base n 81 input_var).operations offset) := by
      simp only [main, h246, ↓reduceDIte] at h_env
      exact h_env
    have hres := TwoSeg.completeness c base hbase n 81 rfl h246 hn492 offset env input_var h_env'
      input h_input h_assumptions
    simp only [main, h246, ↓reduceDIte]
    exact hres

/-- Fixed-base scalar multiplication `EscalarMulFix(n, base)` for `1 ≤ n ≤ 492`
(1 segment for `n ≤ 246`, 2 segments of `246 + (n - 246)` bits for `246 < n ≤ 492`). -/
def circuit (c : CompleteCurveParams (F p)) (base : F p × F p)
    (hbase : ValidBase c base) (n : ℕ) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    FormalCircuit (F p) (fields n) fieldPair where
  main := main c base n
  elaborated := elaborated c base n
  Assumptions := Assumptions n
  Spec := Spec c base n
  soundness := soundness c base hbase n hn1 hn492
  completeness := completeness c base hbase n hn492
  exposedChannels_eq := by
    intro input offset
    unfold main
    split_ifs <;> simp only [circuit_norm, seval, OneSeg.main, TwoSeg.main]
  requirementsChannelsLawful := by
    intro input offset
    unfold main
    split_ifs <;> simp only [circuit_norm, seval, OneSeg.main, TwoSeg.main] <;> trivial
  computableWitnesses := by
    by_cases h246 : n ≤ 246
    · have h : main c base n = OneSeg.main c base n ((n - 1) / 3) := by
        funext input; simp only [main, h246, ↓reduceDIte]
      rw [h]
      exact OneSeg.computableWitnesses c base n ((n - 1) / 3)
    · have h : main c base n = TwoSeg.main c base n 81 := by
        funext input; simp only [main, h246, ↓reduceDIte]
      rw [h]
      exact TwoSeg.computableWitnesses c base n 81

/-- BN254 BabyJubjub fixed-base scalar multiplication (`EscalarMulFix(n, base)`). -/
def circuitBN254 (base : F pBN254 × F pBN254) (hbase : ValidBase babyJubjub base)
    (n : ℕ) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    FormalCircuit (F pBN254) (fields n) fieldPair :=
  circuit babyJubjub base hbase n hn1 hn492

/-- BLS12-381 Jubjub fixed-base scalar multiplication (`EscalarMulFix(n, base)`). -/
def circuitBLS12_381 (base : F pBLS12_381 × F pBLS12_381) (hbase : ValidBase jubjub base)
    (n : ℕ) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    FormalCircuit (F pBLS12_381) (fields n) fieldPair :=
  circuit jubjub base hbase n hn1 hn492

end EscalarMulFix

/-! ## BabyPbk (`babyjub.circom`) -/

namespace BabyPbk

variable [Fact (p > 2)]

def main (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : EscalarMulFix.ValidBase c base8) (n : ℕ)
    (hn : 2 ^ n < p) (hn1 : 1 ≤ n) (hn492 : n ≤ 492)
    (input : Var field (F p)) : Circuit (F p) (Var fieldPair (F p)) := do
  let bits ← Num2Bits.circuit n hn input
  EscalarMulFix.circuit c base8 hbase8 n hn1 hn492 bits

def Assumptions (_input : F p) : Prop := True

def ProverAssumptions (n : ℕ) (input : F p) : Prop :=
  input.val < 2 ^ n

def Spec (c : CompleteCurveParams (F p)) (base8 : F p × F p) (n : ℕ)
    (input : F p) (output : F p × F p) : Prop :=
  input.val < 2 ^ n ∧ output = c.edSMul base8 input.val

instance elaborated (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : EscalarMulFix.ValidBase c base8) (n : ℕ)
    (hn : 2 ^ n < p) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    ElaboratedCircuit (F p) field fieldPair (main c base8 hbase8 n hn hn1 hn492) := by
  elaborate_circuit

private lemma fromBits_fieldToBits_val {n : ℕ} {x : F p} (hx : x.val < 2 ^ n) :
    fromBits ((fieldToBits n x).map ZMod.val) = x.val := by
  have h1 : (fieldToBits n x).map ZMod.val = toBits n x.val := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_map, getElem_fieldToBits, toBits, Vector.getElem_mapRange]
    have hlt : x.val / 2 ^ i % 2 < p := by
      have hp := (inferInstance : Fact (p > 2)).elim
      omega
    rw [Nat.shiftRight_eq_div_pow, ZMod.val_natCast_of_lt hlt, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ i) with h | h <;> simp [h]
  rw [h1, fromBits_toBits hx]

omit [Fact (p > 2)] in
private lemma fieldToBits_isBool {n : ℕ} (x : F p) :
    ∀ i (_ : i < n), IsBool (fieldToBits n x)[i] := by
  intro i hi
  rw [getElem_fieldToBits]
  rcases Nat.mod_two_eq_zero_or_one (x.val >>> i) with h | h <;> simp [IsBool, h]

theorem soundness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : EscalarMulFix.ValidBase c base8) (n : ℕ)
    (hn : 2 ^ n < p) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    GeneralFormalCircuit.Soundness (F p) (main c base8 hbase8 n hn hn1 hn492)
      (fun input _ => Assumptions input)
      (fun input output _ => Spec c base8 n input output) := by
  circuit_proof_start [Num2Bits.circuit, EscalarMulFix.circuit,
    EscalarMulFix.Assumptions, EscalarMulFix.Spec]
  obtain ⟨hbits, hmul⟩ := h_holds
  have hval : input.val < 2 ^ n := hbits.1
  have hbits_eq : (Vector.mapRange n fun i => env.get (i₀ + i)) = fieldToBits n input := hbits.2
  have hbits_bool : ∀ i < n, IsBool (env.get (i₀ + i)) := by
    intro i hi
    have hbi := congrArg (fun v => v[i]'hi) hbits_eq
    simp only [Vector.getElem_mapRange] at hbi
    rw [hbi]
    exact fieldToBits_isBool input i hi
  have hmul' := hmul hbits_bool
  rw [hbits_eq, fromBits_fieldToBits_val hval] at hmul'
  exact ⟨hval, hmul'⟩

omit [Fact (p > 2)] in
theorem completeness (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : EscalarMulFix.ValidBase c base8) (n : ℕ)
    (hn : 2 ^ n < p) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    GeneralFormalCircuit.Completeness (F p) (main c base8 hbase8 n hn hn1 hn492)
      (fun input _ _ => ProverAssumptions n input) (fun _ _ _ => True) := by
  circuit_proof_start [Num2Bits.circuit, EscalarMulFix.circuit,
    EscalarMulFix.Assumptions, EscalarMulFix.Spec]
  have hval : input.val < 2 ^ n := h_assumptions
  obtain ⟨hbits, _⟩ := h_env
  have hbits_eq : (Vector.mapRange n fun i => env.get (i₀ + i)) = fieldToBits n input :=
    (hbits hval).2
  have hbits_bool : ∀ i < n, IsBool (env.get (i₀ + i)) := by
    intro i hi
    have hbi := congrArg (fun v => v[i]'hi) hbits_eq
    simp only [Vector.getElem_mapRange] at hbi
    rw [hbi]
    exact fieldToBits_isBool input i hi
  exact ⟨hval, hbits_bool⟩

def circuit (c : CompleteCurveParams (F p)) (base8 : F p × F p)
    (hbase8 : EscalarMulFix.ValidBase c base8) (n : ℕ)
    (hn : 2 ^ n < p) (hn1 : 1 ≤ n) (hn492 : n ≤ 492) :
    GeneralFormalCircuit (F p) field fieldPair where
  main := main c base8 hbase8 n hn hn1 hn492
  elaborated := elaborated c base8 hbase8 n hn hn1 hn492
  Assumptions input _ := Assumptions input
  ProverAssumptions input _ _ := ProverAssumptions n input
  Spec input output _ := Spec c base8 n input output
  soundness := soundness c base8 hbase8 n hn hn1 hn492
  completeness := completeness c base8 hbase8 n hn hn1 hn492
  computableWitnesses := by
    have hlt : EscalarMulFix.totalOutBase n + 1 < EscalarMulFix.totalLen n := by
      unfold EscalarMulFix.totalLen; omega
    computable_witnesses [Num2Bits.circuit, EscalarMulFix.circuit]

/-- BN254 BabyJubjub public-key derivation (`BabyPbk()`, 253-bit scalar × `BASE8`). -/
def circuitBN254 : GeneralFormalCircuit (F pBN254) field fieldPair :=
  circuit babyJubjub babyJubjubBase8
    (EscalarMulFix.ValidBase.ofHasOddOrderGt babyJubjubBase8_hasOddOrderGt) 253
    (inferInstance : Fact (pBN254 > 2 ^ 253)).elim (by decide) (by decide)

/-- BLS12-381 Jubjub public-key derivation (`BabyPbk()`, 254-bit scalar × `jubjubBase8`). -/
def circuitBLS12_381 : GeneralFormalCircuit (F pBLS12_381) field fieldPair :=
  circuit jubjub jubjubBase8
    (EscalarMulFix.ValidBase.ofHasOddOrderGt jubjubBase8_hasOddOrderGt) 254
    (inferInstance : Fact (pBLS12_381 > 2 ^ 254)).elim (by decide) (by decide)

end BabyPbk

end Circomlib
