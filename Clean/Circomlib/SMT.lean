module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Utils.PairingPrimes
public import Clean.Circomlib.Switcher
public import Clean.Circomlib.Gates
public import Clean.Circomlib.Comparators
public import Clean.Circomlib.Bitify2
public import Clean.Circomlib.Poseidon
public import Clean.Circomlib.MiMC
import Mathlib.Tactic.LinearCombination

@[expose] public section

open Clean
open Utils.Bits

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smthash_poseidon.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smthash_mimc.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtlevins.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtverifiersm.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtverifierlevel.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtverifier.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtprocessorsm.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtprocessorlevel.circom
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/smt/smtprocessor.circom
-/

namespace Circomlib

variable {p : ℕ} [Fact p.Prime]

/-! ## Pure Sparse Merkle Tree Specification -/

/-- Oriented branch hash: puts `child` on the left when `lrbit = 0` and on the right otherwise. -/
def smtHashLR (H2 : F p → F p → F p) (lrbit child sibling : F p) : F p :=
  if lrbit = 0 then H2 child sibling else H2 sibling child

/-- Helper computing the insertion depth among the first `m` sibling positions:
returns `0` if `siblings[j] = 0` for all `j < m`, else `max { j < m | siblings[j] ≠ 0 } + 1`. -/
def smtInsLevelFrom {nLevels : ℕ} (siblings : Vector (F p) nLevels) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if h : k < nLevels then
      if siblings[k]'h ≠ 0 then k + 1 else smtInsLevelFrom siblings k
    else smtInsLevelFrom siblings k

/-- Unique insertion depth `d < nLevels` determined by the sibling array (matching `SMTLevIns`):
`0` if `siblings[0..nLevels-2]` are all `0`, else `max { j < nLevels - 1 | siblings[j] ≠ 0 } + 1`. -/
def smtInsLevel {nLevels : ℕ} (siblings : Vector (F p) nLevels) : ℕ :=
  smtInsLevelFrom siblings (nLevels - 1)

lemma smtInsLevelFrom_le {nLevels : ℕ} (siblings : Vector (F p) nLevels) (m : ℕ) :
    smtInsLevelFrom siblings m ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold smtInsLevelFrom
    split_ifs <;> omega

lemma smtInsLevel_lt {nLevels : ℕ} (hn : 1 ≤ nLevels) (siblings : Vector (F p) nLevels) :
    smtInsLevel siblings < nLevels := by
  unfold smtInsLevel
  have h := smtInsLevelFrom_le siblings (nLevels - 1)
  omega

lemma smtInsLevelFrom_eq_iff {nLevels : ℕ} (siblings : Vector (F p) nLevels) (m : ℕ)
    (hm : m ≤ nLevels) (d : ℕ) :
    smtInsLevelFrom siblings m = d ↔
      ∃ (hd_le : d ≤ m),
        (∀ j (hj : j < m), d ≤ j → siblings[j]'(by omega) = 0) ∧
        (∀ hd : 0 < d, siblings[d - 1]'(by omega) ≠ 0) := by
  induction m generalizing d with
  | zero =>
    constructor
    · intro h
      have hd0 : d = 0 := by unfold smtInsLevelFrom at h; exact h.symm
      subst hd0
      exact ⟨Nat.le_refl 0, fun _ hj _ => absurd hj (Nat.not_lt_zero _),
        fun hd => absurd hd (Nat.lt_irrefl _)⟩
    · rintro ⟨hd_le, _, _⟩
      unfold smtInsLevelFrom; omega
  | succ k ih =>
    have hk : k < nLevels := by omega
    unfold smtInsLevelFrom
    simp only [hk, ↓reduceDIte]
    split_ifs with hne
    · constructor
      · intro h; subst h
        exact ⟨Nat.le_refl _, fun j hj hge => absurd hj (by omega), fun _ => hne⟩
      · rintro ⟨hd_le, hzero, _⟩
        by_contra hne_d
        have hlt : d ≤ k := by omega
        exact hne (hzero k (Nat.lt_succ_self k) hlt)
    · push Not at hne
      rw [ih (by omega) d]
      constructor
      · rintro ⟨hd_le, hzero, hprev⟩
        refine ⟨by omega, fun j hj hge => ?_, hprev⟩
        by_cases hjk : j = k
        · subst hjk; exact hne
        · exact hzero j (by omega) hge
      · rintro ⟨hd_le, hzero, hprev⟩
        have hd_le_k : d ≤ k := by
          by_contra hgt
          have hdk : d = k + 1 := by omega
          subst hdk
          exact hprev (Nat.succ_pos k) hne
        exact ⟨hd_le_k, fun j hj hge => hzero j (by omega) hge, hprev⟩

/-- Compute the Merkle root obtained by starting with `leaf` at depth `d` and hashing upward
with `siblings[d - 1], ..., siblings[0]` using path bits `keyBits[d - 1], ..., keyBits[0]`. -/
def smtRootFrom (H2 : F p → F p → F p) {nLevels : ℕ}
    (keyBits siblings : Vector (F p) nLevels) : ℕ → F p → F p
  | 0, acc => acc
  | i + 1, acc =>
    let parent := if h : i < nLevels then smtHashLR H2 (keyBits[i]'h) acc (siblings[i]'h) else acc
    smtRootFrom H2 keyBits siblings i parent

/-- First divergence index `k` with `start ≤ k < nLevels` where `oldBits[k] ≠ newBits[k]`. -/
def smtFirstDiffFrom {nLevels : ℕ} (oldBits newBits : Vector (F p) nLevels) (k : ℕ) : Option ℕ :=
  if h : k < nLevels then
    if oldBits[k]'h ≠ newBits[k]'h then some k
    else smtFirstDiffFrom oldBits newBits (k + 1)
  else none
termination_by nLevels - k

/-- Fold upward with sibling `0` from `k` back up to depth `d` (used in `smtPushDown`). -/
def smtPushDownUp (H2 : F p → F p → F p) {nLevels : ℕ}
    (newKeyBits : Vector (F p) nLevels) (d : ℕ) : ℕ → F p → F p
  | 0, acc => acc
  | i + 1, acc =>
    if i < d then acc
    else
      let parent := if h : i < nLevels then smtHashLR H2 (newKeyBits[i]'h) acc 0 else acc
      smtPushDownUp H2 newKeyBits d i parent

/-- Hash of the pushed-down two-leaf subtree rooted at depth `d` when `oldLeaf` and `newLeaf`
first diverge at bit position `k ≥ d`. -/
def smtPushDown (H2 : F p → F p → F p) {nLevels : ℕ}
    (newKeyBits : Vector (F p) nLevels) (d k : ℕ) (oldLeaf newLeaf : F p) : F p :=
  let base := if h : k < nLevels then smtHashLR H2 (newKeyBits[k]'h) newLeaf oldLeaf else 0
  smtPushDownUp H2 newKeyBits d k base

/-- First `nLevels` bits of the canonical `nBits`-bit representation of a field element key. -/
def smtKeyBits (nLevels nBits : ℕ) (h : nLevels ≤ nBits) (x : F p) : Vector (F p) nLevels :=
  Vector.ofFn fun (i : Fin nLevels) => (fieldToBits nBits x)[i.val]'(by omega)

private lemma fieldToBits_isBool_smt {n : ℕ} (x : F p) :
    ∀ i (_ : i < n), IsBool (fieldToBits n x)[i] := by
  intro i hi
  rw [getElem_fieldToBits]
  rcases Nat.mod_two_eq_zero_or_one (x.val >>> i) with h | h <;> simp [IsBool, h]

lemma smtKeyBits_isBool (nLevels nBits : ℕ) (h : nLevels ≤ nBits) (x : F p) :
    ∀ i (_ : i < nLevels), IsBool (smtKeyBits nLevels nBits h x)[i] := by
  intro i hi
  simp only [smtKeyBits, Vector.getElem_ofFn]
  exact fieldToBits_isBool_smt x i (by omega)

/-! ## SMT Hash Primitives (`SMTHash1`, `SMTHash2` — Poseidon & MiMC7) -/

/-- Normalize `Poseidon.circuit params` with closed-form `localLength` and `output`
so wrapper circuits never unfold `Poseidon`'s internal phase structure. -/
def poseidonNorm {t : ℕ} (params : Specs.PoseidonOptimized.Params p t)
    (len outIdx : ℕ)
    (hlen : ∀ inp, (Circomlib.Poseidon.circuit params).elaborated.localLength inp = len)
    (hout : ∀ inp i₀, (Circomlib.Poseidon.circuit params).elaborated.output inp i₀ =
      var { index := i₀ + outIdx }) :
    FormalCircuit (F p) (fields (t - 1)) field :=
  let fc := Circomlib.Poseidon.circuit params
  let elab' : ElaboratedCircuit (F p) (fields (t - 1)) field fc.main :=
    fc.elaborated.withData {
      localLength := fun _ => len
      output := fun _ i₀ => var { index := i₀ + outIdx }
    } ⟨hlen, hout, List.Subset.refl _⟩
  { fc with
    elaborated := elab'
    Assumptions := fun _ => True
    Spec := fun xs out => out = Specs.PoseidonOptimized.poseidon params xs
    channelsWithRequirements := []
    requirementsChannelsLawful := fc.requirementsChannelsLawful
    soundness := by
      intro ofs env iv inp hin ha hc
      have hs := fc.soundness ofs env iv inp hin ha hc
      have hout_eq : elab'.output iv ofs = fc.elaborated.output iv ofs := by
        rw [← elab'.output_eq, fc.elaborated.output_eq]
      rw [hout_eq]; exact hs
    completeness := fc.completeness }

/-- Bundled pair of SMT hash circuits (`SMTHash1` for leaves, `SMTHash2` for internal nodes)
with closed-form elaboration metadata, unifying Poseidon (BN254 / BLS12-381 / generic) and MiMC7. -/
structure SMTHashPair (p : ℕ) [Fact p.Prime] where
  h1 : F p → F p → F p
  h2 : F p → F p → F p
  hash1 : FormalCircuit (F p) fieldPair field
  hash2 : FormalCircuit (F p) fieldPair field
  h1_assumptions : hash1.Assumptions = fun _ => True
  h2_assumptions : hash2.Assumptions = fun _ => True
  h1_spec : hash1.Spec = fun inp out => out = h1 inp.1 inp.2
  h2_spec : hash2.Spec = fun inp out => out = h2 inp.1 inp.2
  h1_channels : hash1.channelsWithRequirements = []
  h2_channels : hash2.channelsWithRequirements = []
  len1 : ℕ
  outIdx1 : ℕ
  outIdx1_lt : outIdx1 < len1
  localLength1_eq : ∀ inp, hash1.elaborated.localLength inp = len1
  output1_eq : ∀ inp i₀, hash1.elaborated.output inp i₀ = var { index := i₀ + outIdx1 }
  len2 : ℕ
  outIdx2 : ℕ
  outIdx2_lt : outIdx2 < len2
  localLength2_eq : ∀ inp, hash2.elaborated.localLength inp = len2
  output2_eq : ∀ inp i₀, hash2.elaborated.output inp i₀ = var { index := i₀ + outIdx2 }

/-- Normalize `SMTHashPair.hash1` with closed-form `localLength` and `output`. -/
def SMTHashPair.hash1Circuit (h : SMTHashPair p) : FormalCircuit (F p) fieldPair field :=
  let elab' : ElaboratedCircuit (F p) fieldPair field h.hash1.main :=
    h.hash1.elaborated.withData {
      localLength := fun _ => h.len1
      output := fun _ i₀ => var { index := i₀ + h.outIdx1 }
    } ⟨h.localLength1_eq, h.output1_eq, List.Subset.refl _⟩
  { h.hash1 with
    elaborated := elab'
    Assumptions := fun _ => True
    Spec := fun inp out => out = h.h1 inp.1 inp.2
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have hl := h.hash1.requirementsChannelsLawful inp ofs
      rw [h.h1_channels] at hl
      exact hl
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : h.hash1.Assumptions inp := by rw [h.h1_assumptions]; exact ha
      have hs := h.hash1.soundness ofs env iv inp hin ha' hc
      rw [h.h1_spec] at hs
      have hout_eq : elab'.output iv ofs = h.hash1.elaborated.output iv ofs := by
        rw [← elab'.output_eq, h.hash1.elaborated.output_eq]
      rw [hout_eq]
      exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : h.hash1.Assumptions inp := by rw [h.h1_assumptions]; exact ha
      exact h.hash1.completeness ofs env iv henv inp hin ha' }

/-- Normalize `SMTHashPair.hash2` with closed-form `localLength` and `output`. -/
def SMTHashPair.hash2Circuit (h : SMTHashPair p) : FormalCircuit (F p) fieldPair field :=
  let elab' : ElaboratedCircuit (F p) fieldPair field h.hash2.main :=
    h.hash2.elaborated.withData {
      localLength := fun _ => h.len2
      output := fun _ i₀ => var { index := i₀ + h.outIdx2 }
    } ⟨h.localLength2_eq, h.output2_eq, List.Subset.refl _⟩
  { h.hash2 with
    elaborated := elab'
    Assumptions := fun _ => True
    Spec := fun inp out => out = h.h2 inp.1 inp.2
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have hl := h.hash2.requirementsChannelsLawful inp ofs
      rw [h.h2_channels] at hl
      exact hl
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : h.hash2.Assumptions inp := by rw [h.h2_assumptions]; exact ha
      have hs := h.hash2.soundness ofs env iv inp hin ha' hc
      rw [h.h2_spec] at hs
      have hout_eq : elab'.output iv ofs = h.hash2.elaborated.output iv ofs := by
        rw [← elab'.output_eq, h.hash2.elaborated.output_eq]
      rw [hout_eq]
      exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : h.hash2.Assumptions inp := by rw [h.h2_assumptions]; exact ha
      exact h.hash2.completeness ofs env iv henv inp hin ha' }

/- `SMTHash1` (`smthash_poseidon.circom`, `smthash_mimc.circom`): leaf hash `H(key, value, 1)`. -/
namespace SMTHash1

namespace Poseidon

def p3Norm (params : Specs.PoseidonOptimized.Params p 4) :
    FormalCircuit (F p) (fields 3) field :=
  poseidonNorm params (129 + params.nPartial * 8) (128 + params.nPartial * 8)
    (fun _ => by
      change 4 + (3 * (4 * 3 + 4) + (4 * 3 + 4 + (params.nPartial * 8 +
        (3 * (4 * 3 + 4) + (4 * 3 + 1))))) = 129 + params.nPartial * 8
      omega)
    (fun _ i₀ => by
      change var { index := i₀ + 4 + 3 * (4 * 3 + 4) + (4 * 3 + 4) + params.nPartial * 8 +
        3 * (4 * 3 + 4) + 4 * 3 } = var { index := i₀ + (128 + params.nPartial * 8) }
      congr 2; omega)

def main (params : Specs.PoseidonOptimized.Params p 4) (input : Var fieldPair (F p)) :
    Circuit (F p) (Var field (F p)) :=
  p3Norm params #v[input.1, input.2, 1]

def Spec (params : Specs.PoseidonOptimized.Params p 4) (input : F p × F p) (out : F p) : Prop :=
  out = Specs.PoseidonOptimized.poseidon params #v[input.1, input.2, 1]

instance elaborated (params : Specs.PoseidonOptimized.Params p 4) :
    ElaboratedCircuit (F p) fieldPair field (main params) := by
  elaborate_circuit_with {
    localLength _ := 129 + params.nPartial * 8
    output _ i₀ := var { index := i₀ + (128 + params.nPartial * 8) }
  } using by
    refine ⟨fun _ => rfl, fun _ _ => rfl, List.Subset.refl _⟩

theorem soundness (params : Specs.PoseidonOptimized.Params p 4) :
    Soundness (F p) (main params) (fun _ => True) (Spec params) := by
  circuit_proof_start [p3Norm, poseidonNorm]
  obtain ⟨h1, h2⟩ := Prod.mk.inj h_input
  simp only [h1, h2] at h_holds
  exact h_holds

theorem completeness (params : Specs.PoseidonOptimized.Params p 4) :
    Completeness (F p) (main params) (fun _ => True) := by
  circuit_proof_start [p3Norm, poseidonNorm]

def circuit (params : Specs.PoseidonOptimized.Params p 4) : FormalCircuit (F p) fieldPair field where
  main := main params
  elaborated := elaborated params
  Spec := Spec params
  soundness := soundness params
  completeness := completeness params
  computableWitnesses := by
    have hlt : 128 + params.nPartial * 8 < 129 + params.nPartial * 8 := by omega
    computable_witnesses [p3Norm, poseidonNorm]

/-- BN254 Poseidon `SMTHash1` (`smthash_poseidon.circom`). -/
def circuitBN254 : FormalCircuit (F pBN254) fieldPair field :=
  circuit Specs.PoseidonOptimized.params_t4

/-- BLS12-381 Poseidon `SMTHash1`. -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) fieldPair field :=
  circuit Specs.PoseidonOptimized.BLS12_381.params_t4

end Poseidon

namespace MiMC

def main (input : Var fieldPair (F p)) : Circuit (F p) (Var field (F p)) :=
  MultiMiMC7.circuit91 2 { ins := #v[input.1, input.2], k := 1 }

def Spec (input : F p × F p) (out : F p) : Prop :=
  out = Specs.MiMC.multiMiMC7 (Specs.MiMC.mimc7Constants p) #v[input.1, input.2] 1

instance elaborated : ElaboratedCircuit (F p) fieldPair field (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 730
    output _ i₀ := var { index := i₀ + 729 }
  } using by
    refine ⟨fun _ => rfl, fun _ i₀ => ?_, List.Subset.refl _⟩
    change var { index := i₀ + (2 - 1) * (91 * 4 + 1) + 91 * 4 } = var { index := i₀ + 729 }
    congr 2

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start [MultiMiMC7.circuit91, MultiMiMC7.circuit, MultiMiMC7.Spec]
  obtain ⟨h1, h2⟩ := Prod.mk.inj h_input
  simp only [h1, h2] at h_holds
  have h729 : i₀ + 729 = i₀ + (2 - 1) * (91 * 4 + 1) + 91 * 4 := by omega
  rw [h729]
  exact h_holds

theorem completeness : Completeness (F p) (main (p := p)) (fun _ => True) := by
  circuit_proof_start [MultiMiMC7.circuit91, MultiMiMC7.circuit]

/-- MiMC7 `SMTHash1` (`smthash_mimc.circom`, generic over any prime field `F p`). -/
def circuit : FormalCircuit (F p) fieldPair field where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by
    computable_witnesses [MultiMiMC7.circuit91]

end MiMC

end SMTHash1

/- `SMTHash2` (`smthash_poseidon.circom`, `smthash_mimc.circom`): internal node hash `H(L, R)`. -/
namespace SMTHash2

namespace Poseidon

def p2Norm (params : Specs.PoseidonOptimized.Params p 3) :
    FormalCircuit (F p) (fields 2) field :=
  poseidonNorm params (97 + params.nPartial * 7) (96 + params.nPartial * 7)
    (fun _ => by
      change 3 + (3 * (3 * 3 + 3) + (3 * 3 + 3 + (params.nPartial * 7 +
        (3 * (3 * 3 + 3) + (3 * 3 + 1))))) = 97 + params.nPartial * 7
      omega)
    (fun _ i₀ => by
      change var { index := i₀ + 3 + 3 * (3 * 3 + 3) + (3 * 3 + 3) + params.nPartial * 7 +
        3 * (3 * 3 + 3) + 3 * 3 } = var { index := i₀ + (96 + params.nPartial * 7) }
      congr 2; omega)

def main (params : Specs.PoseidonOptimized.Params p 3) (input : Var fieldPair (F p)) :
    Circuit (F p) (Var field (F p)) :=
  p2Norm params #v[input.1, input.2]

def Spec (params : Specs.PoseidonOptimized.Params p 3) (input : F p × F p) (out : F p) : Prop :=
  out = Specs.PoseidonOptimized.poseidon params #v[input.1, input.2]

instance elaborated (params : Specs.PoseidonOptimized.Params p 3) :
    ElaboratedCircuit (F p) fieldPair field (main params) := by
  elaborate_circuit_with {
    localLength _ := 97 + params.nPartial * 7
    output _ i₀ := var { index := i₀ + (96 + params.nPartial * 7) }
  } using by
    refine ⟨fun _ => rfl, fun _ _ => rfl, List.Subset.refl _⟩

theorem soundness (params : Specs.PoseidonOptimized.Params p 3) :
    Soundness (F p) (main params) (fun _ => True) (Spec params) := by
  circuit_proof_start [p2Norm, poseidonNorm]
  obtain ⟨h1, h2⟩ := Prod.mk.inj h_input
  simp only [h1, h2] at h_holds
  exact h_holds

theorem completeness (params : Specs.PoseidonOptimized.Params p 3) :
    Completeness (F p) (main params) (fun _ => True) := by
  circuit_proof_start [p2Norm, poseidonNorm]

def circuit (params : Specs.PoseidonOptimized.Params p 3) : FormalCircuit (F p) fieldPair field where
  main := main params
  elaborated := elaborated params
  Spec := Spec params
  soundness := soundness params
  completeness := completeness params
  computableWitnesses := by
    have hlt : 96 + params.nPartial * 7 < 97 + params.nPartial * 7 := by omega
    computable_witnesses [p2Norm, poseidonNorm]

/-- BN254 Poseidon `SMTHash2` (`smthash_poseidon.circom`). -/
def circuitBN254 : FormalCircuit (F pBN254) fieldPair field :=
  circuit Specs.PoseidonOptimized.params_t3

/-- BLS12-381 Poseidon `SMTHash2`. -/
def circuitBLS12_381 : FormalCircuit (F pBLS12_381) fieldPair field :=
  circuit Specs.PoseidonOptimized.BLS12_381.params_t3

end Poseidon

namespace MiMC

def main (input : Var fieldPair (F p)) : Circuit (F p) (Var field (F p)) :=
  MultiMiMC7.circuit91 2 { ins := #v[input.1, input.2], k := 0 }

def Spec (input : F p × F p) (out : F p) : Prop :=
  out = Specs.MiMC.multiMiMC7 (Specs.MiMC.mimc7Constants p) #v[input.1, input.2] 0

instance elaborated : ElaboratedCircuit (F p) fieldPair field (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 730
    output _ i₀ := var { index := i₀ + 729 }
  } using by
    refine ⟨fun _ => rfl, fun _ i₀ => ?_, List.Subset.refl _⟩
    change var { index := i₀ + (2 - 1) * (91 * 4 + 1) + 91 * 4 } = var { index := i₀ + 729 }
    congr 2

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start [MultiMiMC7.circuit91, MultiMiMC7.circuit, MultiMiMC7.Spec]
  obtain ⟨h1, h2⟩ := Prod.mk.inj h_input
  simp only [h1, h2] at h_holds
  have h729 : i₀ + 729 = i₀ + (2 - 1) * (91 * 4 + 1) + 91 * 4 := by omega
  rw [h729]
  exact h_holds

theorem completeness : Completeness (F p) (main (p := p)) (fun _ => True) := by
  circuit_proof_start [MultiMiMC7.circuit91, MultiMiMC7.circuit]

/-- MiMC7 `SMTHash2` (`smthash_mimc.circom`, generic over any prime field `F p`). -/
def circuit : FormalCircuit (F p) fieldPair field where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by
    computable_witnesses [MultiMiMC7.circuit91]

end MiMC

end SMTHash2

/-- Poseidon SMT hash pair for arbitrary width-4 (`SMTHash1`) and width-3 (`SMTHash2`) parameters. -/
def smtHashPoseidon (p4 : Specs.PoseidonOptimized.Params p 4)
    (p3 : Specs.PoseidonOptimized.Params p 3) : SMTHashPair p where
  h1 k v := Specs.PoseidonOptimized.poseidon p4 #v[k, v, 1]
  h2 l r := Specs.PoseidonOptimized.poseidon p3 #v[l, r]
  hash1 := SMTHash1.Poseidon.circuit p4
  hash2 := SMTHash2.Poseidon.circuit p3
  h1_assumptions := rfl
  h2_assumptions := rfl
  h1_spec := rfl
  h2_spec := rfl
  h1_channels := rfl
  h2_channels := rfl
  len1 := 129 + p4.nPartial * 8
  outIdx1 := 128 + p4.nPartial * 8
  outIdx1_lt := by omega
  localLength1_eq _ := rfl
  output1_eq _ _ := rfl
  len2 := 97 + p3.nPartial * 7
  outIdx2 := 96 + p3.nPartial * 7
  outIdx2_lt := by omega
  localLength2_eq _ := rfl
  output2_eq _ _ := rfl

/-- Standard BN254 Poseidon SMT hash pair (`smthash_poseidon.circom`). -/
def smtHashPoseidonBN254 : SMTHashPair pBN254 :=
  smtHashPoseidon Specs.PoseidonOptimized.params_t4 Specs.PoseidonOptimized.params_t3

/-- Standard BLS12-381 Poseidon SMT hash pair. -/
def smtHashPoseidonBLS12_381 : SMTHashPair pBLS12_381 :=
  smtHashPoseidon Specs.PoseidonOptimized.BLS12_381.params_t4 Specs.PoseidonOptimized.BLS12_381.params_t3

/-- MiMC7 SMT hash pair (`smthash_mimc.circom`, generic over any prime field `F p`). -/
def smtHashMiMC : SMTHashPair p where
  h1 k v := Specs.MiMC.multiMiMC7 (Specs.MiMC.mimc7Constants p) #v[k, v] 1
  h2 l r := Specs.MiMC.multiMiMC7 (Specs.MiMC.mimc7Constants p) #v[l, r] 0
  hash1 := SMTHash1.MiMC.circuit
  hash2 := SMTHash2.MiMC.circuit
  h1_assumptions := rfl
  h2_assumptions := rfl
  h1_spec := rfl
  h2_spec := rfl
  h1_channels := rfl
  h2_channels := rfl
  len1 := 730
  outIdx1 := 729
  outIdx1_lt := by decide
  localLength1_eq _ := rfl
  output1_eq _ _ := rfl
  len2 := 730
  outIdx2 := 729
  outIdx2_lt := by decide
  localLength2_eq _ := rfl
  output2_eq _ _ := rfl

/-! ## Shared Normalized Inductive Bundle Helper -/

/-- Generic closed-form bundle for inductive chain circuits (eliminates elaboration overhead
across recursive definitions). -/
structure NormCircuit (p : ℕ) [Fact p.Prime] (Input Output : TypeMap)
    [ProvableType Input] [ProvableType Output]
    (Assump : Input (F p) → Prop) (Sp : Input (F p) → Output (F p) → Prop)
    (len : ℕ) (outFn : Var Input (F p) → ℕ → Var Output (F p)) where
  fc : FormalCircuit (F p) Input Output
  assumptions_eq : fc.Assumptions = Assump
  spec_eq : fc.Spec = Sp
  channels_eq : fc.channelsWithRequirements = []
  localLength_eq : ∀ inp, fc.elaborated.localLength inp = len
  output_eq : ∀ inp i₀, fc.elaborated.output inp i₀ = outFn inp i₀

def NormCircuit.toFormalCircuit {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) :
    FormalCircuit (F p) Input Output :=
  let elab' : ElaboratedCircuit (F p) Input Output b.fc.main :=
    b.fc.elaborated.withData {
      localLength := fun _ => len
      output := outFn
    } ⟨b.localLength_eq, b.output_eq, List.Subset.refl _⟩
  { b.fc with
    elaborated := elab'
    Assumptions := Assump
    Spec := Sp
    channelsWithRequirements := []
    requirementsChannelsLawful := by
      intro inp ofs
      have hl := b.fc.requirementsChannelsLawful inp ofs
      rw [b.channels_eq] at hl; exact hl
    soundness := by
      intro ofs env iv inp hin ha hc
      have ha' : b.fc.Assumptions inp := by rw [b.assumptions_eq]; exact ha
      have hs := b.fc.soundness ofs env iv inp hin ha' hc
      rw [b.spec_eq] at hs
      have hout : elab'.output iv ofs = b.fc.elaborated.output iv ofs := by
        rw [← elab'.output_eq, b.fc.elaborated.output_eq]
      rw [hout]; exact hs
    completeness := by
      intro ofs env iv henv inp hin ha
      have ha' : b.fc.Assumptions inp := by rw [b.assumptions_eq]; exact ha
      exact b.fc.completeness ofs env iv henv inp hin ha' }

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_localLength {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) (inp : Var Input (F p)) :
    b.toFormalCircuit.localLength inp = len := rfl

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_main_localLength {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) (inp : Var Input (F p)) :
    @ElaboratedCircuit.localLength (F p) Input Output _ _ _
      b.toFormalCircuit.main b.toFormalCircuit.elaborated inp = len := rfl

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_output {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) (inp : Var Input (F p)) (i₀ : ℕ) :
    b.toFormalCircuit.output inp i₀ = outFn inp i₀ := rfl

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_main_output {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) (inp : Var Input (F p)) (i₀ : ℕ) :
    @ElaboratedCircuit.output (F p) Input Output _ _ _
      b.toFormalCircuit.main b.toFormalCircuit.elaborated inp i₀ = outFn inp i₀ := rfl

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_Assumptions {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) :
    b.toFormalCircuit.Assumptions = Assump := rfl

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_Spec {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) :
    b.toFormalCircuit.Spec = Sp := rfl

@[circuit_norm]
lemma NormCircuit.toFormalCircuit_channels {Input Output : TypeMap}
    [ProvableType Input] [ProvableType Output]
    {Assump : Input (F p) → Prop} {Sp : Input (F p) → Output (F p) → Prop}
    {len : ℕ} {outFn : Var Input (F p) → ℕ → Var Output (F p)}
    (b : NormCircuit p Input Output Assump Sp len outFn) :
    b.toFormalCircuit.channelsWithRequirements = [] := rfl

/-- Drop the last element of a length-`(m + 1)` expression vector. -/
def initVec {α : Type} {m : ℕ} (v : Vector α (m + 1)) : Vector α m :=
  Vector.ofFn fun (i : Fin m) => v[i.val]'(by omega)

@[local computable_witnesses_law]
lemma eval_initVec {m : ℕ} (v : Vector (Expression (F p)) (m + 1)) (env : Environment (F p)) :
    eval env (initVec v) = initVec (eval env v) := by
  apply Vector.ext; intro i hi
  simp only [initVec, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

/-! ## `SMTLevIns` (`smtlevins.circom`) -/

namespace SMTLevIns

/- Elementwise `IsZero` over a vector of `k` field elements, built inductively with closed-form layout. -/
namespace IsZeroVec

def Spec (k : ℕ) (xs out : Vector (F p) k) : Prop :=
  ∀ i (hi : i < k), out[i] = if xs[i] = 0 then 1 else 0

def outFn (k : ℕ) (_ : Var (fields k) (F p)) (i₀ : ℕ) : Var (fields k) (F p) :=
  Vector.mapRange k fun i => var { index := i₀ + 2 * i + 1 }

namespace Base

def main (_ : Var (fields 0) (F p)) : Circuit (F p) (Var (fields 0) (F p)) := pure #v[]

instance elaborated : ElaboratedCircuit (F p) (fields 0) (fields 0) (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 0
    output := outFn 0
  } using by
    refine ⟨fun _ => rfl, fun _ _ => by apply Vector.ext; intro i hi; omega, List.Subset.refl _⟩

def bundle : NormCircuit p (fields 0) (fields 0) (fun _ => True) (Spec 0) 0 (outFn 0) where
  fc := {
    main := main
    elaborated := elaborated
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

def main (m : ℕ) (prev : NormCircuit p (fields m) (fields m) (fun _ => True) (Spec m) (2 * m) (outFn m))
    (xs : Var (fields (m + 1)) (F p)) : Circuit (F p) (Var (fields (m + 1)) (F p)) := do
  let zs ← prev.toFormalCircuit (initVec xs)
  let zm ← IsZero.circuit xs[m]
  return zs.push zm

instance elaborated (m : ℕ)
    (prev : NormCircuit p (fields m) (fields m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    ElaboratedCircuit (F p) (fields (m + 1)) (fields (m + 1)) (main m prev) := by
  elaborate_circuit_with {
    localLength _ := 2 * (m + 1)
    output := outFn (m + 1)
  } using by
    refine ⟨fun _ => by change 2 * m + 2 = 2 * (m + 1); omega, fun inp i₀ => ?_, List.Subset.refl _⟩
    change (outFn m (initVec inp) i₀).push (var { index := i₀ + 2 * m + 1 }) = outFn (m + 1) inp i₀
    apply Vector.ext; intro i hi
    simp only [outFn, Vector.getElem_push, Vector.getElem_mapRange]
    split_ifs with hlt
    · rfl
    · have him : i = m := by omega
      subst him; rfl

theorem soundness (m : ℕ)
    (prev : NormCircuit p (fields m) (fields m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    Soundness (F p) (main m prev) (fun _ => True) (Spec (m + 1)) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, IsZero.circuit, outFn]
  obtain ⟨hprev, hlast⟩ := h_holds
  intro i hi
  by_cases hlt : i < m
  · have hi' := hprev i hlt
    have hxi := congrArg (fun v => v[i]'(by omega)) h_input
    simp only [initVec, eval_fields, Vector.getElem_map, Vector.getElem_ofFn,
      Vector.getElem_mapRange] at hi' hxi
    rw [hxi] at hi'
    exact hi'
  · have him : i = m := by omega
    subst him
    exact hlast

theorem completeness (m : ℕ)
    (prev : NormCircuit p (fields m) (fields m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    Completeness (F p) (main m prev) (fun _ => True) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, IsZero.circuit]

def bundle (m : ℕ)
    (prev : NormCircuit p (fields m) (fields m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    NormCircuit p (fields (m + 1)) (fields (m + 1)) (fun _ => True) (Spec (m + 1))
      (2 * (m + 1)) (outFn (m + 1)) where
  fc := {
    main := main m prev
    elaborated := elaborated m prev
    Spec := Spec (m + 1)
    soundness := soundness m prev
    completeness := completeness m prev
    computableWitnesses := by
      have hmul0 : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
      computable_witnesses [NormCircuit.toFormalCircuit, IsZero.circuit, initVec, outFn, hmul0]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundle : (k : ℕ) →
    NormCircuit p (fields k) (fields k) (fun _ => True) (Spec k) (2 * k) (outFn k)
  | 0 => Base.bundle
  | m + 1 => Step.bundle m (circuitBundle m)

def circuit (k : ℕ) : FormalCircuit (F p) (fields k) (fields k) :=
  (circuitBundle k).toFormalCircuit

end IsZeroVec

/- Single step of the backward `done` / `levIns` scan in `SMTLevIns`. -/
namespace BackScanStep

structure Inputs (F : Type) where
  done : F
  isZeroPrev : F
deriving ProvableStruct

structure Outputs (F : Type) where
  levIns : F
  doneNext : F
deriving ProvableStruct

def main (input : Var Inputs (F p)) : Circuit (F p) (Var Outputs (F p)) := do
  let levIns <== (1 - input.done) * (1 - input.isZeroPrev)
  let doneNext <== levIns + input.done
  return ⟨levIns, doneNext⟩

def Spec (input : Inputs (F p)) (output : Outputs (F p)) : Prop :=
  output.levIns = (1 - input.done) * (1 - input.isZeroPrev) ∧
  output.doneNext = output.levIns + input.done

instance elaborated : ElaboratedCircuit (F p) Inputs Outputs (main (p := p)) := by
  elaborate_circuit

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start
  obtain ⟨h1, h2⟩ := h_holds
  exact ⟨h1, h2⟩

theorem completeness : Completeness (F p) (main (p := p)) (fun _ => True) := by
  circuit_proof_start
  exact h_env

def circuit : FormalCircuit (F p) Inputs Outputs where
  main := main
  elaborated := elaborated
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by computable_witnesses

end BackScanStep

/- Backward scan of `k` steps computing `levIns[nLevels - 2], ..., levIns[nLevels - 1 - k]`
and `done` flag from `isZeros[nLevels - 3], ..., isZeros[nLevels - 2 - k]`. -/
namespace BackScan

structure Inputs (k : ℕ) (F : Type) where
  initDone : F
  isZeroPrevs : Vector F k
deriving ProvableStruct

structure Outputs (k : ℕ) (F : Type) where
  levInsRev : Vector F k
  doneOut : F
deriving ProvableStruct

/-- Pure specification of `k` backward scan steps given `initDone` and reversed `isZeroPrevs`. -/
def scanDone : {k : ℕ} → F p → Vector (F p) k → F p
  | 0, d, _ => d
  | m + 1, d, zs =>
    let dPrev := scanDone d (initVec zs)
    (1 - dPrev) * (1 - zs[m]) + dPrev

def scanLevIns : {k : ℕ} → F p → Vector (F p) k → Vector (F p) k
  | 0, _, _ => #v[]
  | m + 1, d, zs =>
    let prevZs := initVec zs
    let dPrev := scanDone d prevZs
    (scanLevIns d prevZs).push ((1 - dPrev) * (1 - zs[m]))

def Spec (k : ℕ) (inp : Inputs k (F p)) (out : Outputs k (F p)) : Prop :=
  out.levInsRev = scanLevIns inp.initDone inp.isZeroPrevs ∧
  out.doneOut = scanDone inp.initDone inp.isZeroPrevs

def outDoneExpr (k : ℕ) (initDone : Expression (F p)) (i₀ : ℕ) : Expression (F p) :=
  match k with
  | 0 => initDone
  | m + 1 => var { index := i₀ + 2 * m + 1 }

def outFn (k : ℕ) (inp : Var (Inputs k) (F p)) (i₀ : ℕ) : Var (Outputs k) (F p) :=
  ⟨Vector.mapRange k fun j => var { index := i₀ + 2 * j }, outDoneExpr k inp.initDone i₀⟩

namespace Base

def main (inp : Var (Inputs 0) (F p)) : Circuit (F p) (Var (Outputs 0) (F p)) :=
  pure ⟨#v[], inp.initDone⟩

instance elaborated : ElaboratedCircuit (F p) (Inputs 0) (Outputs 0) (main (p := p)) := by
  elaborate_circuit_with {
    localLength _ := 0
    output := outFn 0
  } using by
    refine ⟨fun _ => rfl, fun _ _ => ?_, List.Subset.refl _⟩
    dsimp only [outFn, outDoneExpr]
    congr 1

def bundle : NormCircuit p (Inputs 0) (Outputs 0) (fun _ => True) (Spec 0) 0 (outFn 0) where
  fc := {
    main := main
    elaborated := elaborated
    Spec := Spec 0
    soundness := by
      circuit_proof_start [Spec, outFn, outDoneExpr, scanLevIns, scanDone]
      rfl
    completeness := by circuit_proof_start
    computableWitnesses := by computable_witnesses [outFn, outDoneExpr]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Base

namespace Step

def main (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (2 * m) (outFn m))
    (inp : Var (Inputs (m + 1)) (F p)) : Circuit (F p) (Var (Outputs (m + 1)) (F p)) := do
  let prevOut ← prev.toFormalCircuit ⟨inp.initDone, initVec inp.isZeroPrevs⟩
  let step ← BackScanStep.circuit ⟨prevOut.doneOut, inp.isZeroPrevs[m]⟩
  return ⟨prevOut.levInsRev.push step.levIns, step.doneNext⟩

instance elaborated (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    ElaboratedCircuit (F p) (Inputs (m + 1)) (Outputs (m + 1)) (main m prev) := by
  elaborate_circuit_with {
    localLength _ := 2 * (m + 1)
    output := outFn (m + 1)
  } using by
    refine ⟨fun _ => by change 2 * m + 2 = 2 * (m + 1); omega, fun inp i₀ => ?_, List.Subset.refl _⟩
    change (⟨(Vector.mapRange m fun j => var { index := i₀ + 2 * j }).push
        (var { index := i₀ + 2 * m }), var { index := i₀ + 2 * m + 1 }⟩ :
        Var (Outputs (m + 1)) (F p)) = outFn (m + 1) inp i₀
    rfl

theorem soundness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    Soundness (F p) (main m prev) (fun _ => True) (Spec (m + 1)) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, BackScanStep.circuit, BackScanStep.Spec,
    outFn, outDoneExpr, scanLevIns, scanDone]
  obtain ⟨⟨hprevL, hprevD⟩, ⟨hstepL, hstepD⟩⟩ := h_holds
  dsimp only at hprevL hprevD
  have hinit_eq : eval env (initVec input_var_isZeroPrevs) = initVec input_isZeroPrevs := by
    rw [eval_initVec, h_input.2]
  rw [hinit_eq] at hprevL hprevD
  rw [hprevD] at hstepL hstepD
  refine ⟨?_, ?_⟩
  · apply Vector.ext; intro i hi
    simp only [Vector.getElem_mapRange, Vector.getElem_push]
    by_cases hlt : i < m
    · simp only [hlt, ↓reduceDIte]
      have hi' := congrArg (fun v => v[i]'hlt) hprevL
      simp only [Vector.getElem_mapRange] at hi'
      exact hi'
    · simp only [hlt, ↓reduceDIte]
      have him : i = m := by omega
      rw [him]; exact hstepL
  · rw [hstepD, hstepL]

theorem completeness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    Completeness (F p) (main m prev) (fun _ => True) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, BackScanStep.circuit]

def bundle (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (2 * m) (outFn m)) :
    NormCircuit p (Inputs (m + 1)) (Outputs (m + 1)) (fun _ => True) (Spec (m + 1))
      (2 * (m + 1)) (outFn (m + 1)) where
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
        computable_witnesses [NormCircuit.toFormalCircuit, BackScanStep.circuit,
          initVec, outFn, outDoneExpr, hmul0]
      | succ m' =>
        computable_witnesses [NormCircuit.toFormalCircuit, BackScanStep.circuit,
          initVec, outFn, outDoneExpr, hmul0]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundle : (k : ℕ) →
    NormCircuit p (Inputs k) (Outputs k) (fun _ => True) (Spec k) (2 * k) (outFn k)
  | 0 => Base.bundle
  | m + 1 => Step.bundle m (circuitBundle m)

def circuit (k : ℕ) : FormalCircuit (F p) (Inputs k) (Outputs k) :=
  (circuitBundle k).toFormalCircuit

end BackScan

structure Inputs (nLevels : ℕ) (F : Type) where
  enabled : F
  siblings : Vector F nLevels
deriving ProvableStruct

/-- Slice `isZeros[nLevels - 3], ..., isZeros[0]` in reverse order for the `nLevels - 2` scan steps. -/
def revIsZeroPrevs (nLevels : ℕ) (isZeros : Vector (Expression (F p)) nLevels) :
    Vector (Expression (F p)) (nLevels - 2) :=
  Vector.ofFn fun (j : Fin (nLevels - 2)) => isZeros[nLevels - 3 - j.val]'(by omega)

/-- Assemble the `nLevels`-element `levIns` output from `lev0`, `scanRev` (indices `nLevels-2` down to `1`),
and `levLast` (index `nLevels-1`). -/
def packLevIns (nLevels : ℕ) (hn : 2 ≤ nLevels)
    (lev0 : Expression (F p)) (scanRev : Vector (Expression (F p)) (nLevels - 2))
    (levLast : Expression (F p)) : Vector (Expression (F p)) nLevels :=
  Vector.ofFn fun (i : Fin nLevels) =>
    if h0 : i.val = 0 then lev0
    else if hL : i.val = nLevels - 1 then levLast
    else scanRev[nLevels - 2 - i.val]'(by omega)

@[local computable_witnesses_law]
private lemma eval_revIsZeroPrevs (nLevels : ℕ) (isZeros : Vector (Expression (F p)) nLevels)
    (env : Environment (F p)) :
    eval env (revIsZeroPrevs nLevels isZeros) =
      Vector.ofFn fun (j : Fin (nLevels - 2)) => (eval env isZeros)[nLevels - 3 - j.val]'(by omega) := by
  apply Vector.ext; intro j hj
  simp only [revIsZeroPrevs, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

@[local computable_witnesses_law]
private lemma eval_packLevIns (nLevels : ℕ) (hn : 2 ≤ nLevels)
    (lev0 : Expression (F p)) (scanRev : Vector (Expression (F p)) (nLevels - 2))
    (levLast : Expression (F p)) (env : Environment (F p)) :
    eval env (packLevIns nLevels hn lev0 scanRev levLast) =
      Vector.ofFn fun (i : Fin nLevels) =>
        if h0 : i.val = 0 then lev0.eval env
        else if hL : i.val = nLevels - 1 then levLast.eval env
        else (eval env scanRev)[nLevels - 2 - i.val]'(by omega) := by
  apply Vector.ext; intro i hi
  simp only [packLevIns, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]
  split_ifs <;> rfl

def main (nLevels : ℕ) (hn : 2 ≤ nLevels) (input : Var (Inputs nLevels) (F p)) :
    Circuit (F p) (Var (fields nLevels) (F p)) := do
  let isZeros ← IsZeroVec.circuit nLevels input.siblings
  (isZeros[nLevels - 1] - 1) * input.enabled === 0
  let levLast <== 1 - isZeros[nLevels - 2]
  let doneLast <== levLast
  let scan ← BackScan.circuit (nLevels - 2) ⟨doneLast, revIsZeroPrevs nLevels isZeros⟩
  let lev0 <== 1 - scan.doneOut
  return packLevIns nLevels hn lev0 scan.levInsRev levLast

def Assumptions {nLevels : ℕ} (input : Inputs nLevels (F p)) : Prop :=
  IsBool input.enabled

def ProverAssumptions {nLevels : ℕ} (hn : 2 ≤ nLevels) (input : Inputs nLevels (F p)) : Prop :=
  IsBool input.enabled ∧ (input.enabled = 1 → input.siblings[nLevels - 1]'(by omega) = 0)

def Spec {nLevels : ℕ} (hn : 2 ≤ nLevels) (input : Inputs nLevels (F p))
    (output : Vector (F p) nLevels) : Prop :=
  (input.enabled = 1 → input.siblings[nLevels - 1]'(by omega) = 0) ∧
  ∀ i (hi : i < nLevels), output[i] = if i = smtInsLevel input.siblings then 1 else 0

instance elaborated (nLevels : ℕ) (hn : 2 ≤ nLevels) :
    ElaboratedCircuit (F p) (Inputs nLevels) (fields nLevels) (main nLevels hn) := by
  elaborate_circuit_with {
    localLength _ := 2 * nLevels + 2 + 2 * (nLevels - 2) + 1
    output _ i₀ :=
      packLevIns nLevels hn
        (var { index := i₀ + 2 * nLevels + 2 + 2 * (nLevels - 2) })
        (Vector.mapRange (nLevels - 2) fun j => var { index := i₀ + 2 * nLevels + 2 + 2 * j })
        (var { index := i₀ + 2 * nLevels })
  } using by
    refine ⟨fun _ => ?_, fun _ i₀ => ?_, List.Subset.refl _⟩
    · simp +arith only [circuit_norm]
    · simp +arith only [circuit_norm, BackScan.outFn]

private lemma scanDone_eq_indicator {nLevels : ℕ} (hn : 2 ≤ nLevels)
    (siblings : Vector (F p) nLevels) :
    ∀ k (_ : k ≤ nLevels - 2),
      let initD : F p := if siblings[nLevels - 2]'(by omega) = 0 then 0 else 1
      let zs : Vector (F p) k := Vector.ofFn fun (j : Fin k) =>
        if siblings[nLevels - 3 - j.val]'(by omega) = 0 then 1 else 0
      BackScan.scanDone initD zs =
        (if smtInsLevel siblings ≥ nLevels - 1 - k then 1 else 0) ∧
      ∀ j (hj : j < k),
        (BackScan.scanLevIns initD zs)[j] =
          if nLevels - 2 - j = smtInsLevel siblings then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    dsimp only
    have hspec : smtInsLevel siblings ≥ nLevels - 1 ↔ siblings[nLevels - 2]'(by omega) ≠ 0 := by
      have hlt := smtInsLevel_lt (by omega : 1 ≤ nLevels) siblings
      rw [ge_iff_le]
      constructor
      · intro hge
        have heq : smtInsLevel siblings = nLevels - 1 := by omega
        obtain ⟨_, _, hprev⟩ :=
          (smtInsLevelFrom_eq_iff siblings (nLevels - 1) (by omega) (nLevels - 1)).mp heq
        have h2 := hprev (by omega)
        have hidx : nLevels - 1 - 1 = nLevels - 2 := by omega
        simp only [hidx] at h2; exact h2
      · intro hne
        have heq : smtInsLevel siblings = nLevels - 1 := by
          rw [smtInsLevel, smtInsLevelFrom_eq_iff siblings (nLevels - 1) (by omega)]
          refine ⟨Nat.le_refl _, fun j hj hge => absurd hj (by omega), fun _ => ?_⟩
          have hidx : nLevels - 1 - 1 = nLevels - 2 := by omega
          simp only [hidx]; exact hne
        omega
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    simp only [BackScan.scanDone]
    by_cases hz : siblings[nLevels - 2]'(by omega) = 0
    · have hng : ¬ (smtInsLevel siblings ≥ nLevels - 1) := by rw [hspec]; exact not_not.mpr hz
      simp [hz, hng]
    · have hg : smtInsLevel siblings ≥ nLevels - 1 := hspec.mpr hz
      simp [hz, hg]
  | succ m ih =>
    intro hm
    have ⟨ihDone, ihLev⟩ := ih (by omega)
    dsimp only at ihDone ihLev ⊢
    set initD : F p := if siblings[nLevels - 2]'(by omega) = 0 then 0 else 1
    set zsS : Vector (F p) (m + 1) := Vector.ofFn fun (j : Fin (m + 1)) =>
      if siblings[nLevels - 3 - j.val]'(by omega) = 0 then 1 else 0
    set zsM : Vector (F p) m := Vector.ofFn fun (j : Fin m) =>
      if siblings[nLevels - 3 - j.val]'(by omega) = 0 then 1 else 0
    have hslice : initVec zsS = zsM := by
      apply Vector.ext; intro i hi
      simp [initVec, zsS, zsM]
    have hzm : zsS[m] = if siblings[nLevels - 3 - m]'(by omega) = 0 then 1 else 0 := by
      simp [zsS]
    have hstep_val :
        (1 - BackScan.scanDone initD zsM) * (1 - zsS[m]) =
          if nLevels - 2 - m = smtInsLevel siblings then 1 else 0 := by
      rw [ihDone, hzm]
      obtain ⟨_, hzero, hprev⟩ :=
        (smtInsLevelFrom_eq_iff siblings (nLevels - 1) (by omega) (smtInsLevel siblings)).mp rfl
      by_cases hge : smtInsLevel siblings ≥ nLevels - 1 - m
      · have hne : nLevels - 2 - m ≠ smtInsLevel siblings := by omega
        simp [hge, hne]
      · simp only [hge, ↓reduceIte, sub_zero, one_mul]
        by_cases hz : siblings[nLevels - 3 - m]'(by omega) = 0
        · have hne : nLevels - 2 - m ≠ smtInsLevel siblings := by
            intro heq
            have hpr := hprev (by omega)
            have hidx : smtInsLevel siblings - 1 = nLevels - 3 - m := by omega
            simp only [hidx] at hpr
            exact hpr hz
          simp [hz, hne]
        · have heq : nLevels - 2 - m = smtInsLevel siblings := by
            by_contra hne
            have hlt : smtInsLevel siblings ≤ nLevels - 3 - m := by omega
            exact hz (hzero (nLevels - 3 - m) (by omega) hlt)
          simp [hz, heq]
    refine ⟨?_, ?_⟩
    · simp only [BackScan.scanDone, hslice]
      rw [hstep_val, ihDone]
      by_cases hge : smtInsLevel siblings ≥ nLevels - 1 - m
      · have hne : nLevels - 2 - m ≠ smtInsLevel siblings := by omega
        have hge2 : smtInsLevel siblings ≥ nLevels - 1 - (m + 1) := by omega
        simp [hge, hne, hge2]
      · by_cases heq : nLevels - 2 - m = smtInsLevel siblings
        · have hge2 : smtInsLevel siblings ≥ nLevels - 1 - (m + 1) := by omega
          simp [hge, heq, hge2]
        · have hng2 : ¬ (smtInsLevel siblings ≥ nLevels - 1 - (m + 1)) := by omega
          simp [hge, heq, hng2]
    · intro j hj
      simp only [BackScan.scanLevIns, hslice, Vector.getElem_push]
      by_cases hlt : j < m
      · simp only [hlt, ↓reduceDIte]
        exact ihLev j hlt
      · simp only [hlt, ↓reduceDIte]
        have hjm : j = m := by omega
        subst hjm; exact hstep_val

theorem soundness (nLevels : ℕ) (hn : 2 ≤ nLevels) :
    GeneralFormalCircuit.Soundness (F p) (main nLevels hn)
      (fun inp _ => Assumptions inp) (fun inp out _ => Spec hn inp out) := by
  circuit_proof_start [IsZeroVec.circuit, IsZeroVec.Spec, IsZeroVec.outFn,
    BackScan.circuit, BackScan.Spec, BackScan.outFn, NormCircuit.toFormalCircuit]
  obtain ⟨hIz, hLastZ, hLevLast, hDoneLast, ⟨hScanL, hScanD⟩, hLev0⟩ := h_holds
  have hLastSib : input_enabled = 1 → input_siblings[nLevels - 1]'(by omega) = 0 := by
    intro hen1
    have hizL := hIz (nLevels - 1) (by omega)
    rw [hizL, hen1, mul_one] at hLastZ
    by_contra hne
    simp only [hne, ↓reduceIte, zero_sub] at hLastZ
    exact one_ne_zero (neg_eq_zero.mp hLastZ)
  have hizLast2 : env.get (i₀ + 2 * (nLevels - 2) + 1) =
      if input_siblings[nLevels - 2]'(by omega) = 0 then 1 else 0 :=
    hIz (nLevels - 2) (by omega)
  have hLevLast_eq : env.get (i₀ + 2 * nLevels) =
      if input_siblings[nLevels - 2]'(by omega) = 0 then 0 else 1 := by
    rw [hLevLast, hizLast2]
    split_ifs <;> ring
  have hDoneLast_eq : env.get (i₀ + 2 * nLevels + 1) =
      if input_siblings[nLevels - 2]'(by omega) = 0 then 0 else 1 := by
    rw [hDoneLast, hLevLast_eq]
  have hRev_eq : eval env (revIsZeroPrevs nLevels
      (Vector.mapRange nLevels fun i => (var { index := i₀ + 2 * i + 1 } : Expression (F p)))) =
      Vector.ofFn fun (j : Fin (nLevels - 2)) =>
        if input_siblings[nLevels - 3 - j.val]'(by omega) = 0 then 1 else 0 := by
    rw [eval_revIsZeroPrevs]
    apply Vector.ext; intro j hj
    simp only [eval_fields, Vector.getElem_map, Vector.getElem_mapRange, Vector.getElem_ofFn,
      Expression.eval]
    exact hIz (nLevels - 3 - j) (by omega)
  rw [hDoneLast_eq, hRev_eq] at hScanL hScanD
  have ⟨hIndDone, hIndLev⟩ := scanDone_eq_indicator hn input_siblings (nLevels - 2) (Nat.le_refl _)
  have hsub1 : nLevels - 1 - (nLevels - 2) = 1 := by omega
  rw [hsub1] at hIndDone
  have h2eq : i₀ + 2 * nLevels + 2 = i₀ + 2 * nLevels + 1 + 1 := by omega
  have hDone0_eq : env.get (i₀ + 2 * nLevels + 2 + 2 * (nLevels - 2)) =
      if 0 = smtInsLevel input_siblings then 1 else 0 := by
    have hscan_eval : Expression.eval env (BackScan.outDoneExpr (nLevels - 2)
        (var { index := i₀ + 2 * nLevels + 1 }) (i₀ + 2 * nLevels + 1 + 1)) =
        if smtInsLevel input_siblings ≥ 1 then 1 else 0 := by
      rw [hScanD, hIndDone]
    rw [h2eq, hLev0, hscan_eval]
    by_cases h0 : 0 = smtInsLevel input_siblings
    · have hng : ¬ (smtInsLevel input_siblings ≥ 1) := by omega
      simp [h0, hng]
    · have hg : smtInsLevel input_siblings ≥ 1 := by omega
      simp [h0, hg]
  refine ⟨hLastSib, fun i hi => ?_⟩
  rw [eval_packLevIns]
  simp only [Vector.getElem_ofFn, eval_fields, Vector.getElem_map, Vector.getElem_mapRange,
    Expression.eval]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceDIte]
    exact hDone0_eq
  · by_cases hL : i = nLevels - 1
    · subst hL
      simp only [h0, ↓reduceDIte]
      rw [hLevLast_eq]
      by_cases hz : input_siblings[nLevels - 2]'(by omega) = 0
      · have hne : nLevels - 1 ≠ smtInsLevel input_siblings := by
          intro heq
          obtain ⟨_, _, hprev⟩ :=
            (smtInsLevelFrom_eq_iff input_siblings (nLevels - 1) (by omega) (nLevels - 1)).mp heq.symm
          have h2 := hprev (by omega)
          have hidx : nLevels - 1 - 1 = nLevels - 2 := by omega
          simp only [hidx] at h2; exact h2 hz
        simp [hz, hne]
      · have heq : nLevels - 1 = smtInsLevel input_siblings := by
          symm; rw [smtInsLevel, smtInsLevelFrom_eq_iff input_siblings (nLevels - 1) (by omega)]
          refine ⟨Nat.le_refl _, fun j hj hge => absurd hj (by omega), fun _ => ?_⟩
          have hidx : nLevels - 1 - 1 = nLevels - 2 := by omega
          simp only [hidx]; exact hz
        simp [hz, heq]
    · simp only [h0, hL, ↓reduceDIte]
      have hj_lt : nLevels - 2 - i < nLevels - 2 := by omega
      have hbi := congrArg (fun v => v[nLevels - 2 - i]'hj_lt) hScanL
      simp only [Vector.getElem_mapRange] at hbi
      rw [h2eq, hbi, hIndLev (nLevels - 2 - i) hj_lt]
      have hidx : nLevels - 2 - (nLevels - 2 - i) = i := by omega
      rw [hidx]

theorem completeness (nLevels : ℕ) (hn : 2 ≤ nLevels) :
    GeneralFormalCircuit.Completeness (F p) (main nLevels hn)
      (fun inp _ _ => ProverAssumptions hn inp) (fun _ _ _ => True) := by
  circuit_proof_start [IsZeroVec.circuit, IsZeroVec.Spec, IsZeroVec.outFn,
    BackScan.circuit, BackScan.outFn, NormCircuit.toFormalCircuit]
  obtain ⟨hen_b, hLastSib⟩ := h_assumptions
  obtain ⟨hIz, hLevLast, hDoneLast, _, hLev0⟩ := h_env
  refine ⟨?_, hLevLast, hDoneLast, hLev0⟩
  have hizL := hIz (nLevels - 1) (by omega)
  rw [hizL]
  rcases hen_b with h0 | h1
  · rw [h0, mul_zero]
  · rw [hLastSib h1, h1]; simp

def circuit (nLevels : ℕ) (hn : 2 ≤ nLevels) :
    GeneralFormalCircuit (F p) (Inputs nLevels) (fields nLevels) where
  main := main nLevels hn
  elaborated := elaborated nLevels hn
  Assumptions inp _ := Assumptions inp
  ProverAssumptions inp _ _ := ProverAssumptions hn inp
  Spec inp out _ := Spec hn inp out
  soundness := soundness nLevels hn
  completeness := completeness nLevels hn
  computableWitnesses := by
    have hmul0 : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    cases hm : nLevels - 2 with
    | zero =>
      computable_witnesses [IsZeroVec.circuit, BackScan.circuit, NormCircuit.toFormalCircuit,
        IsZeroVec.outFn, BackScan.outFn, revIsZeroPrevs, packLevIns, BackScan.outDoneExpr,
        hmul0, hm]
    | succ m =>
      computable_witnesses [IsZeroVec.circuit, BackScan.circuit, NormCircuit.toFormalCircuit,
        IsZeroVec.outFn, BackScan.outFn, revIsZeroPrevs, packLevIns, BackScan.outDoneExpr,
        hmul0, hm]

end SMTLevIns

/-! ## `SMTVerifierSM` (`smtverifiersm.circom`) & Chain -/

namespace SMTVerifierSM

structure State (F : Type) where
  top : F
  i0 : F
  iold : F
  inew : F
  na : F
deriving ProvableStruct

structure Inputs (F : Type) where
  is0 : F
  levIns : F
  fnc : F
  prev : State F
deriving ProvableStruct

/-- Pure semantic transition of `SMTVerifierSM` (matching `smtverifiersm.circom`). -/
def step (is0 levIns fnc : F p) (prev : State (F p)) : State (F p) :=
  let t := prev.top * levIns
  let tf := t * fnc
  { top := prev.top - t
    i0 := t * is0
    iold := tf * (1 - is0)
    inew := t - tf
    na := prev.na + prev.inew + prev.iold + prev.i0 }

def main (input : Var Inputs (F p)) : Circuit (F p) (Var State (F p)) := do
  let prev_top_lev_ins <== input.prev.top * input.levIns
  let prev_top_lev_ins_fnc <== prev_top_lev_ins * input.fnc
  let st_top <== input.prev.top - prev_top_lev_ins
  let st_inew <== prev_top_lev_ins - prev_top_lev_ins_fnc
  let st_iold <== prev_top_lev_ins_fnc * (1 - input.is0)
  let st_i0 <== prev_top_lev_ins * input.is0
  let st_na <== input.prev.na + input.prev.inew + input.prev.iold + input.prev.i0
  return ⟨st_top, st_i0, st_iold, st_inew, st_na⟩

def Spec (input : Inputs (F p)) (output : State (F p)) : Prop :=
  output = step input.is0 input.levIns input.fnc input.prev

instance elaborated : ElaboratedCircuit (F p) Inputs State (main (p := p)) := by
  elaborate_circuit

theorem soundness : Soundness (F p) (main (p := p)) (fun _ => True) Spec := by
  circuit_proof_start [step]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h_holds
  rw [h1] at h2 h3 h4 h6
  rw [h2] at h4 h5
  exact ⟨h3, h6, h5, h4, h7⟩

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

end SMTVerifierSM

/- Iterates `SMTVerifierSM` over `k` levels, returning all `k` per-level states and the final state. -/
namespace SMTVerifierSMChain

structure Inputs (k : ℕ) (F : Type) where
  is0 : F
  fnc : F
  levIns : Vector F k
  init : SMTVerifierSM.State F
deriving ProvableStruct

structure Outputs (k : ℕ) (F : Type) where
  states : Vector (SMTVerifierSM.State F) k
  last : SMTVerifierSM.State F
deriving ProvableStruct

def runLast : {k : ℕ} → F p → F p → Vector (F p) k → SMTVerifierSM.State (F p) → SMTVerifierSM.State (F p)
  | 0, _, _, _, st => st
  | m + 1, is0, fnc, levIns, st =>
    let prev := runLast is0 fnc (initVec levIns) st
    SMTVerifierSM.step is0 levIns[m] fnc prev

def runStates : {k : ℕ} → F p → F p → Vector (F p) k → SMTVerifierSM.State (F p) →
    Vector (SMTVerifierSM.State (F p)) k
  | 0, _, _, _, _ => #v[]
  | m + 1, is0, fnc, levIns, st =>
    let pref := initVec levIns
    let prev := runLast is0 fnc pref st
    (runStates is0 fnc pref st).push (SMTVerifierSM.step is0 levIns[m] fnc prev)

def Spec (k : ℕ) (inp : Inputs k (F p)) (out : Outputs k (F p)) : Prop :=
  out.states = runStates inp.is0 inp.fnc inp.levIns inp.init ∧
  out.last = runLast inp.is0 inp.fnc inp.levIns inp.init

def stepStateExpr (base : ℕ) : Var SMTVerifierSM.State (F p) :=
  ⟨var { index := base + 2 }, var { index := base + 5 }, var { index := base + 4 },
   var { index := base + 3 }, var { index := base + 6 }⟩

def lastStateExpr (k : ℕ) (init : Var SMTVerifierSM.State (F p)) (i₀ : ℕ) :
    Var SMTVerifierSM.State (F p) :=
  match k with
  | 0 => init
  | m + 1 => stepStateExpr (i₀ + 7 * m)

def outFn (k : ℕ) (inp : Var (Inputs k) (F p)) (i₀ : ℕ) : Var (Outputs k) (F p) :=
  ⟨Vector.mapRange k fun j => stepStateExpr (i₀ + 7 * j), lastStateExpr k inp.init i₀⟩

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
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (7 * m) (outFn m))
    (inp : Var (Inputs (m + 1)) (F p)) : Circuit (F p) (Var (Outputs (m + 1)) (F p)) := do
  let prevOut ← prev.toFormalCircuit ⟨inp.is0, inp.fnc, initVec inp.levIns, inp.init⟩
  let nextSt ← SMTVerifierSM.circuit ⟨inp.is0, inp.levIns[m], inp.fnc, prevOut.last⟩
  return ⟨prevOut.states.push nextSt, nextSt⟩

instance elaborated (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (7 * m) (outFn m)) :
    ElaboratedCircuit (F p) (Inputs (m + 1)) (Outputs (m + 1)) (main m prev) := by
  elaborate_circuit_with {
    localLength _ := 7 * (m + 1)
    output := outFn (m + 1)
  } using by
    refine ⟨fun _ => by change 7 * m + 7 = 7 * (m + 1); omega, fun inp i₀ => ?_, List.Subset.refl _⟩
    change (⟨(Vector.mapRange m fun j => stepStateExpr (i₀ + 7 * j)).push
        (stepStateExpr (i₀ + 7 * m)), stepStateExpr (i₀ + 7 * m)⟩ :
        Var (Outputs (m + 1)) (F p)) = outFn (m + 1) inp i₀
    rfl

theorem soundness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (7 * m) (outFn m)) :
    Soundness (F p) (main m prev) (fun _ => True) (Spec (m + 1)) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, SMTVerifierSM.circuit, SMTVerifierSM.Spec,
    outFn, stepStateExpr, lastStateExpr, runStates, runLast]
  obtain ⟨⟨hprevS, hprevL⟩, hstep⟩ := h_holds
  dsimp only at hprevS hprevL
  have hinit_eq : eval env (initVec input_var_levIns) = initVec input_levIns := by
    rw [eval_initVec, h_input.2.2.1]
  rw [hinit_eq] at hprevS hprevL
  rw [hprevL] at hstep
  refine ⟨?_, hstep⟩
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_mapRange, Vector.getElem_push]
  by_cases hlt : i < m
  · simp only [hlt, ↓reduceDIte]
    have hi' := congrArg (fun v => v[i]'hlt) hprevS
    simp only [Vector.getElem_mapRange] at hi'
    exact hi'
  · simp only [hlt, ↓reduceDIte]
    have him : i = m := by omega
    rw [him]; exact hstep

theorem completeness (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (7 * m) (outFn m)) :
    Completeness (F p) (main m prev) (fun _ => True) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, SMTVerifierSM.circuit]

def bundle (m : ℕ)
    (prev : NormCircuit p (Inputs m) (Outputs m) (fun _ => True) (Spec m) (7 * m) (outFn m)) :
    NormCircuit p (Inputs (m + 1)) (Outputs (m + 1)) (fun _ => True) (Spec (m + 1))
      (7 * (m + 1)) (outFn (m + 1)) where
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
        computable_witnesses [NormCircuit.toFormalCircuit, SMTVerifierSM.circuit,
          initVec, outFn, lastStateExpr, stepStateExpr, hmul0]
      | succ m' =>
        computable_witnesses [NormCircuit.toFormalCircuit, SMTVerifierSM.circuit,
          initVec, outFn, lastStateExpr, stepStateExpr, hmul0]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundle : (k : ℕ) →
    NormCircuit p (Inputs k) (Outputs k) (fun _ => True) (Spec k) (7 * k) (outFn k)
  | 0 => Base.bundle
  | m + 1 => Step.bundle m (circuitBundle m)

def circuit (k : ℕ) : FormalCircuit (F p) (Inputs k) (Outputs k) :=
  (circuitBundle k).toFormalCircuit

end SMTVerifierSMChain

/-! ## `SMTVerifierLevel` (`smtverifierlevel.circom`) & Bottom-Up Fold -/

namespace SMTVerifierLevel

structure Inputs (F : Type) where
  st : SMTVerifierSM.State F
  sibling : F
  old1leaf : F
  new1leaf : F
  lrbit : F
  child : F
deriving ProvableStruct

def main (hash : SMTHashPair p) (input : Var Inputs (F p)) : Circuit (F p) (Var field (F p)) := do
  let sw ← Switcher.circuit ⟨input.lrbit, input.child, input.sibling⟩
  let h ← hash.hash2Circuit (sw.outL, sw.outR)
  let aux0 <== h * input.st.top
  let aux1 <== input.old1leaf * input.st.iold
  let root <== aux0 + aux1 + input.new1leaf * input.st.inew
  return root

def Assumptions (input : Inputs (F p)) : Prop :=
  IsBool input.lrbit

def Spec (H2 : F p → F p → F p) (input : Inputs (F p)) (root : F p) : Prop :=
  root = smtHashLR H2 input.lrbit input.child input.sibling * input.st.top +
    input.old1leaf * input.st.iold + input.new1leaf * input.st.inew

instance elaborated (hash : SMTHashPair p) :
    ElaboratedCircuit (F p) Inputs field (main hash) := by
  elaborate_circuit_with {
    localLength _ := 3 + hash.len2 + 3
    output _ i₀ := var { index := i₀ + (3 + hash.len2 + 2) }
  } using by
    refine ⟨fun _ => ?_, fun _ i₀ => ?_, List.Subset.refl _⟩
    · simp +arith only [circuit_norm]
    · simp +arith only [circuit_norm]

theorem soundness (hash : SMTHashPair p) :
    Soundness (F p) (main hash) Assumptions (Spec hash.h2) := by
  circuit_proof_start [Switcher.circuit, SMTHashPair.hash2Circuit, smtHashLR]
  obtain ⟨hsw, hh, ha0, ha1, hroot⟩ := h_holds
  obtain ⟨hL, hR⟩ := hsw h_assumptions
  rw [hL, hR] at hh
  have hi : i₀ + (3 + hash.len2 + 2) = i₀ + 3 + hash.len2 + 1 + 1 := by omega
  rw [hi, hroot, ha0, ha1, hh]
  rcases h_assumptions with h0 | h0 <;> simp [h0]

theorem completeness (hash : SMTHashPair p) :
    Completeness (F p) (main hash) Assumptions := by
  circuit_proof_start [Switcher.circuit, SMTHashPair.hash2Circuit]
  obtain ⟨_, _, h2, h3, h4⟩ := h_env
  exact ⟨h_assumptions, h2, h3, h4⟩

def circuit (hash : SMTHashPair p) : FormalCircuit (F p) Inputs field where
  main := main hash
  elaborated := elaborated hash
  Assumptions := Assumptions
  Spec := Spec hash.h2
  soundness := soundness hash
  completeness := completeness hash
  computableWitnesses := by
    have hlt2 : hash.outIdx2 < hash.len2 := hash.outIdx2_lt
    computable_witnesses [Switcher.circuit, SMTHashPair.hash2Circuit]

end SMTVerifierLevel

/- Bottom-up fold of `SMTVerifierLevel` from depth `nLevels - 1` down to `0`. -/
namespace SMTVerifierLevelLoop

structure Inputs (k : ℕ) (F : Type) where
  states : Vector (SMTVerifierSM.State F) k
  siblings : Vector F k
  lrbits : Vector F k
  old1leaf : F
  new1leaf : F
deriving ProvableStruct

/-- Pure bottom-up evaluation of `SMTVerifierLevel` over `m` levels from bottom (`k - 1` up to `k - m`). -/
def evalBottomUp (H2 : F p → F p → F p) {k : ℕ}
    (states : Vector (SMTVerifierSM.State (F p)) k)
    (siblings lrbits : Vector (F p) k) (old1leaf new1leaf : F p) : ℕ → F p
  | 0 => 0
  | m + 1 =>
    let child := evalBottomUp H2 states siblings lrbits old1leaf new1leaf m
    if h : k - 1 - m < k then
      let i := k - 1 - m
      let st := states[i]'h
      smtHashLR H2 (lrbits[i]'h) child (siblings[i]'h) * st.top +
        old1leaf * st.iold + new1leaf * st.inew
    else child

def Assumptions {k : ℕ} (inp : Inputs k (F p)) : Prop :=
  ∀ i (_ : i < k), IsBool inp.lrbits[i]

def SpecAt (H2 : F p → F p → F p) {n : ℕ} (k : ℕ) (inp : Inputs n (F p)) (out : F p) : Prop :=
  out = evalBottomUp H2 inp.states inp.siblings inp.lrbits inp.old1leaf inp.new1leaf k

def Spec (H2 : F p → F p → F p) {k : ℕ} (inp : Inputs k (F p)) (out : F p) : Prop :=
  SpecAt H2 k inp out

def outExpr (hash : SMTHashPair p) (k : ℕ) (i₀ : ℕ) : Expression (F p) :=
  match k with
  | 0 => 0
  | m + 1 => var { index := i₀ + m * (3 + hash.len2 + 3) + (3 + hash.len2 + 2) }

def outFn (hash : SMTHashPair p) (n k : ℕ) (_ : Var (Inputs n) (F p)) (i₀ : ℕ) : Var field (F p) :=
  outExpr hash k i₀

namespace Base

def main (n : ℕ) (_ : Var (Inputs n) (F p)) : Circuit (F p) (Var field (F p)) := pure 0

instance elaborated (n : ℕ) :
    ElaboratedCircuit (F p) (Inputs n) field (main n) := by
  elaborate_circuit_with {
    localLength _ := 0
    output _ _ := 0
  } using by
    refine ⟨fun _ => rfl, fun _ _ => rfl, List.Subset.refl _⟩

def bundle (hash : SMTHashPair p) (n : ℕ) :
    NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 0)
      (0 * (3 + hash.len2 + 3)) (outFn hash n 0) where
  fc := {
    main := main n
    elaborated := elaborated n
    Assumptions := Assumptions
    Spec := SpecAt hash.h2 0
    soundness := by circuit_proof_start [SpecAt, evalBottomUp]
    completeness := by circuit_proof_start
    computableWitnesses := by computable_witnesses
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := by change 0 = 0 * _; simp
  output_eq _ _ := rfl

end Base

namespace Step

def main (hash : SMTHashPair p) (n m : ℕ) (hm : m + 1 ≤ n)
    (prev : NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 m)
      (m * (3 + hash.len2 + 3)) (outFn hash n m))
    (inp : Var (Inputs n) (F p)) : Circuit (F p) (Var field (F p)) := do
  let child ← prev.toFormalCircuit inp
  SMTVerifierLevel.circuit hash
    ⟨inp.states[n - 1 - m]'(by omega), inp.siblings[n - 1 - m]'(by omega),
      inp.old1leaf, inp.new1leaf, inp.lrbits[n - 1 - m]'(by omega), child⟩

instance elaborated (hash : SMTHashPair p) (n m : ℕ) (hm : m + 1 ≤ n)
    (prev : NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 m)
      (m * (3 + hash.len2 + 3)) (outFn hash n m)) :
    ElaboratedCircuit (F p) (Inputs n) field (main hash n m hm prev) := by
  elaborate_circuit_with {
    localLength _ := (m + 1) * (3 + hash.len2 + 3)
    output := outFn hash n (m + 1)
  } using by
    refine ⟨fun _ => ?_, fun _ _ => rfl, List.Subset.refl _⟩
    change m * (3 + hash.len2 + 3) + (3 + hash.len2 + 3) = (m + 1) * (3 + hash.len2 + 3)
    ring

theorem soundness (hash : SMTHashPair p) (n m : ℕ) (hm : m + 1 ≤ n)
    (prev : NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 m)
      (m * (3 + hash.len2 + 3)) (outFn hash n m)) :
    Soundness (F p) (main hash n m hm prev) Assumptions (SpecAt hash.h2 (m + 1)) := by
  circuit_proof_start [NormCircuit.toFormalCircuit, SMTVerifierLevel.circuit,
    SMTVerifierLevel.Assumptions, SMTVerifierLevel.Spec, SpecAt, outFn, outExpr, evalBottomUp]
  obtain ⟨hprev, hstep⟩ := h_holds
  have hchild := hprev h_assumptions
  have hidx : n - 1 - m < n := by omega
  have hstep' := hstep (h_assumptions (n - 1 - m) hidx)
  rw [hchild] at hstep'
  simp only [hidx, ↓reduceDIte] at hstep' ⊢
  exact hstep'

theorem completeness (hash : SMTHashPair p) (n m : ℕ) (hm : m + 1 ≤ n)
    (prev : NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 m)
      (m * (3 + hash.len2 + 3)) (outFn hash n m)) :
    Completeness (F p) (main hash n m hm prev) Assumptions := by
  circuit_proof_start [NormCircuit.toFormalCircuit, SMTVerifierLevel.circuit,
    SMTVerifierLevel.Assumptions]
  exact ⟨h_assumptions, h_assumptions (n - 1 - m) (by omega)⟩

def bundle (hash : SMTHashPair p) (n m : ℕ) (hm : m + 1 ≤ n)
    (prev : NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 m)
      (m * (3 + hash.len2 + 3)) (outFn hash n m)) :
    NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 (m + 1))
      ((m + 1) * (3 + hash.len2 + 3)) (outFn hash n (m + 1)) where
  fc := {
    main := main hash n m hm prev
    elaborated := elaborated hash n m hm prev
    Assumptions := Assumptions
    Spec := SpecAt hash.h2 (m + 1)
    soundness := soundness hash n m hm prev
    completeness := completeness hash n m hm prev
    computableWitnesses := by
      have hmul0 : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
      have hmul : ∀ a : ℕ, (a + 1) * (3 + hash.len2 + 3) =
          a * (3 + hash.len2 + 3) + (3 + hash.len2 + 3) := fun a => by ring
      cases m with
      | zero =>
        computable_witnesses [NormCircuit.toFormalCircuit, SMTVerifierLevel.circuit,
          outFn, outExpr, hmul0, hmul]
      | succ m' =>
        computable_witnesses [NormCircuit.toFormalCircuit, SMTVerifierLevel.circuit,
          outFn, outExpr, hmul0, hmul]
  }
  assumptions_eq := rfl
  spec_eq := rfl
  channels_eq := rfl
  localLength_eq _ := rfl
  output_eq _ _ := rfl

end Step

def circuitBundle (hash : SMTHashPair p) (n : ℕ) : (k : ℕ) → (hk : k ≤ n) →
    NormCircuit p (Inputs n) field Assumptions (SpecAt hash.h2 k)
      (k * (3 + hash.len2 + 3)) (outFn hash n k)
  | 0, _ => Base.bundle hash n
  | m + 1, hm => Step.bundle hash n m hm (circuitBundle hash n m (by omega))

def circuit (hash : SMTHashPair p) (nLevels : ℕ) :
    FormalCircuit (F p) (Inputs nLevels) field :=
  (circuitBundle hash nLevels nLevels (Nat.le_refl _)).toFormalCircuit

end SMTVerifierLevelLoop

/-! ## `SMTVerifier` (`smtverifier.circom`) -/

/- Pure subcircuit computing `MultiAND(4)(fnc, 1 - isOld0, IsEqual(oldKey, key), enabled)`. -/
namespace SMTVerifierKeyCheck

variable [Fact (p > 2)]

structure Inputs (F : Type) where
  fnc : F
  isOld0 : F
  oldKey : F
  key : F
  enabled : F
deriving ProvableStruct

def main (input : Var Inputs (F p)) : Circuit (F p) (Var field (F p)) := do
  let areEq ← IsEqual.circuit (input.oldKey, input.key)
  MultiAND.circuit 4 #v[input.fnc, 1 - input.isOld0, areEq, input.enabled]

def Assumptions (input : Inputs (F p)) : Prop :=
  IsBool input.fnc ∧ IsBool input.isOld0 ∧ IsBool input.enabled

def Spec (input : Inputs (F p)) (out : F p) : Prop :=
  out = if input.fnc = 1 ∧ input.isOld0 = 0 ∧ input.oldKey = input.key ∧ input.enabled = 1
        then 1 else 0

instance elaborated : ElaboratedCircuit (F p) Inputs field (main (p := p)) := by
  elaborate_circuit

omit [Fact (p > 2)] in
theorem soundness : Soundness (F p) (main (p := p)) Assumptions Spec := by
  circuit_proof_start [IsEqual.circuit, MultiAND.circuit, MultiAND.Assumptions, MultiAND.Spec]
  obtain ⟨hf_b, hi0_b, hen_b⟩ := h_assumptions
  obtain ⟨heq, hand⟩ := h_holds
  have h1m : IsBool (1 - input_isOld0) := by rcases hi0_b with h | h <;> simp [IsBool, h]
  have heq_b : IsBool (env.get (i₀ + 1)) := by
    rw [heq]; split_ifs <;> simp [IsBool]
  have hall : ∀ i (hi : i < 4), IsBool (#v[input_fnc, 1 - input_isOld0, env.get (i₀ + 1), input_enabled])[i] := by
    intro i hi
    match i with
    | 0 => exact hf_b
    | 1 => exact h1m
    | 2 => exact heq_b
    | 3 => exact hen_b
  obtain ⟨hval, hout_b⟩ := hand hall
  simp only [Vector.foldl_mk, List.foldl_toArray', List.foldl_cons, List.foldl_nil, heq] at hval
  rcases hf_b with hf | hf <;> rcases hi0_b with hi0 | hi0 <;> rcases hen_b with hen | hen <;>
    by_cases hk : input_oldKey = input_key
  all_goals (
    simp only [hf, hi0, hen, hk, ↓reduceIte, zero_ne_one, one_ne_zero, and_false, and_true,
      sub_zero, sub_self, ZMod.val_zero, ZMod.val_one] at hval ⊢
    rcases hout_b with ho | ho
    · rw [ho] at hval; simp only [ZMod.val_zero] at hval
      first | exact ho | exact absurd hval (by decide)
    · rw [ho] at hval; simp only [ZMod.val_one] at hval
      first | exact ho | exact absurd hval (by decide))

omit [Fact (p > 2)] in
theorem completeness : Completeness (F p) (main (p := p)) Assumptions := by
  circuit_proof_start [IsEqual.circuit, MultiAND.circuit, MultiAND.Assumptions]
  obtain ⟨hf_b, hi0_b, hen_b⟩ := h_assumptions
  obtain ⟨heq, _⟩ := h_env
  intro i hi
  match i with
  | 0 => exact hf_b
  | 1 => rcases hi0_b with h | h <;> simp [IsBool, h]
  | 2 => simp only [heq]; split_ifs <;> simp [IsBool]
  | 3 => exact hen_b

def circuit : FormalCircuit (F p) Inputs field where
  main := main
  elaborated := elaborated
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness
  completeness := completeness
  computableWitnesses := by
    computable_witnesses [IsEqual.circuit, MultiAND.circuit, AND.circuit]

end SMTVerifierKeyCheck

/-! ## Shared Leaf-Hash & Key-Bit Preparation (`SMTLeafAndKeys`) -/

/- Shared subcircuit computing `H1(oldKey, oldValue)`, `H1(newKey, newValue)`, and the
first `nLevels` canonical bits of `oldKey` and `newKey` (used by both `SMTVerifier` and
`SMTProcessor`). -/
namespace SMTLeafAndKeys

variable [Fact (p > 2)]

structure Inputs (F : Type) where
  oldKey : F
  oldValue : F
  newKey : F
  newValue : F
deriving ProvableStruct

structure Outputs (nLevels : ℕ) (F : Type) where
  old1leaf : F
  new1leaf : F
  oldBits : Vector F nLevels
  newBits : Vector F nLevels
deriving ProvableStruct

/-- Extract the first `nLevels` bits from an `nBits`-bit key decomposition. -/
def prefixBits (nLevels nBits : ℕ) (h : nLevels ≤ nBits) (bits : Vector (Expression (F p)) nBits) :
    Vector (Expression (F p)) nLevels :=
  Vector.ofFn fun (i : Fin nLevels) => bits[i.val]'(by omega)

omit [Fact (p > 2)] in
@[local computable_witnesses_law]
private lemma eval_prefixBits (nLevels nBits : ℕ) (h : nLevels ≤ nBits)
    (bits : Vector (Expression (F p)) nBits) (env : Environment (F p)) :
    eval env (prefixBits nLevels nBits h bits) =
      Vector.ofFn fun (i : Fin nLevels) => (eval env bits)[i.val]'(by omega) := by
  apply Vector.ext; intro i hi
  simp only [prefixBits, eval_fields, Vector.getElem_map, Vector.getElem_ofFn]

/-- Witness length of `Num2Bits_strict.circuitN nBits`. -/
def n2bLen (nBits : ℕ) : ℕ :=
  nBits + CompConstant.numPairs nBits + CompConstant.sumBits (CompConstant.numPairs nBits) + 2

def main (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (input : Var Inputs (F p)) : Circuit (F p) (Var (Outputs nLevels) (F p)) := do
  let hash1Old ← hash.hash1Circuit (input.oldKey, input.oldValue)
  let hash1New ← hash.hash1Circuit (input.newKey, input.newValue)
  let n2bOld ← Num2Bits_strict.circuitN nBits (by omega) hp_lt hp_sum input.oldKey
  let n2bNew ← Num2Bits_strict.circuitN nBits (by omega) hp_lt hp_sum input.newKey
  return ⟨hash1Old, hash1New,
    prefixBits nLevels nBits hlev n2bOld, prefixBits nLevels nBits hlev n2bNew⟩

def Spec (H1 : F p → F p → F p) (nLevels nBits : ℕ) (hlev : nLevels ≤ nBits)
    (input : Inputs (F p)) (out : Outputs nLevels (F p)) : Prop :=
  out.old1leaf = H1 input.oldKey input.oldValue ∧
  out.new1leaf = H1 input.newKey input.newValue ∧
  out.oldBits = smtKeyBits nLevels nBits hlev input.oldKey ∧
  out.newBits = smtKeyBits nLevels nBits hlev input.newKey

def outFn (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (_ : Var Inputs (F p)) (i₀ : ℕ) : Var (Outputs nLevels) (F p) :=
  ⟨var { index := i₀ + hash.outIdx1 },
   var { index := i₀ + hash.len1 + hash.outIdx1 },
   Vector.ofFn fun (j : Fin nLevels) => var { index := i₀ + hash.len1 + hash.len1 + j.val },
   Vector.ofFn fun (j : Fin nLevels) =>
     var { index := i₀ + hash.len1 + hash.len1 + n2bLen nBits + j.val }⟩

instance elaborated (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    ElaboratedCircuit (F p) Inputs (Outputs nLevels)
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum) := by
  elaborate_circuit_with {
    localLength _ := hash.len1 + hash.len1 + n2bLen nBits + n2bLen nBits
    output := outFn hash nLevels nBits
  } using by
    refine ⟨fun _ => ?_, fun _ i₀ => ?_, List.Subset.refl _⟩
    · simp only [circuit_norm, n2bLen]
      omega
    · simp only [circuit_norm, outFn, prefixBits, n2bLen]
      congr 1
      funext j
      congr 2; omega

omit [Fact (p > 2)] in
theorem soundness (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    Soundness (F p) (main hash nLevels nBits hn2 hlev hp_lt hp_sum)
      (fun _ => True) (Spec hash.h1 nLevels nBits hlev) := by
  circuit_proof_start [SMTHashPair.hash1Circuit, Num2Bits_strict.circuitN, outFn, n2bLen]
  obtain ⟨hH1Old, hH1New, hOldBits, hNewBits⟩ := h_holds
  refine ⟨hH1Old, hH1New, ?_, ?_⟩
  · apply Vector.ext; intro i hi
    simp only [smtKeyBits, Vector.getElem_ofFn]
    have hb := congrArg (fun v => v[i]'(by omega)) hOldBits
    simp only [Vector.getElem_mapRange] at hb
    exact hb
  · apply Vector.ext; intro i hi
    simp only [smtKeyBits, Vector.getElem_ofFn]
    have hb := congrArg (fun v => v[i]'(by omega)) hNewBits
    simp only [Vector.getElem_mapRange] at hb
    have hidx : i₀ + hash.len1 + hash.len1 +
        (nBits + CompConstant.numPairs nBits +
          CompConstant.sumBits (CompConstant.numPairs nBits) + 2) + i =
        i₀ + hash.len1 + hash.len1 +
          (nBits + (CompConstant.numPairs nBits +
            (1 + (CompConstant.sumBits (CompConstant.numPairs nBits) + 1)))) + i := by omega
    rw [hidx]
    exact hb

omit [Fact (p > 2)] in
theorem completeness (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    Completeness (F p) (main hash nLevels nBits hn2 hlev hp_lt hp_sum) (fun _ => True) := by
  circuit_proof_start [SMTHashPair.hash1Circuit, Num2Bits_strict.circuitN]

def circuit (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalCircuit (F p) Inputs (Outputs nLevels) where
  main := main hash nLevels nBits hn2 hlev hp_lt hp_sum
  elaborated := elaborated hash nLevels nBits hn2 hlev hp_lt hp_sum
  Spec := Spec hash.h1 nLevels nBits hlev
  soundness := soundness hash nLevels nBits hn2 hlev hp_lt hp_sum
  completeness := completeness hash nLevels nBits hn2 hlev hp_lt hp_sum
  computableWitnesses := by
    have hlt1 : hash.outIdx1 < hash.len1 := hash.outIdx1_lt
    computable_witnesses [outFn, prefixBits, n2bLen]

end SMTLeafAndKeys

namespace SMTVerifier

variable [Fact (p > 2)]

structure Inputs (nLevels : ℕ) (F : Type) where
  enabled : F
  root : F
  siblings : Vector F nLevels
  oldKey : F
  oldValue : F
  isOld0 : F
  key : F
  value : F
  fnc : F
deriving ProvableStruct

def main (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits))
    (input : Var (Inputs nLevels) (F p)) : Circuit (F p) Unit := do
  let prep ← SMTLeafAndKeys.circuit hash nLevels nBits hn2 hlev hp_lt hp_sum
    ⟨input.oldKey, input.oldValue, input.key, input.value⟩
  let levIns ← SMTLevIns.circuit nLevels hn2 ⟨input.enabled, input.siblings⟩
  let sm ← SMTVerifierSMChain.circuit nLevels
    ⟨input.isOld0, input.fnc, levIns, ⟨input.enabled, 0, 0, 0, 1 - input.enabled⟩⟩
  sm.last.na + sm.last.iold + sm.last.inew + sm.last.i0 === 1
  let compRoot ← SMTVerifierLevelLoop.circuit hash nLevels
    ⟨sm.states, input.siblings, prep.newBits, prep.old1leaf, prep.new1leaf⟩
  let keysOk ← SMTVerifierKeyCheck.circuit
    ⟨input.fnc, input.isOld0, input.oldKey, input.key, input.enabled⟩
  keysOk === 0
  ForceEqualIfEnabled.circuit ⟨input.enabled, (compRoot, input.root)⟩

def Assumptions {nLevels : ℕ} (input : Inputs nLevels (F p)) : Prop :=
  IsBool input.enabled ∧ IsBool input.isOld0 ∧ IsBool input.fnc

/-- High-level semantic Sparse Merkle Tree verification contract:
when `enabled = 1`, the deepest sibling is `0` and, letting `d = smtInsLevel siblings` and
`keyBits` be the first `nLevels` bits of `key`:
- if `fnc = 0` (inclusion): `isOld0 = 0` and `root = smtRootFrom H2 keyBits siblings d (H1 key value)`;
- if `fnc = 1` and `isOld0 = 1` (empty-leaf non-inclusion):
  `root = smtRootFrom H2 keyBits siblings d 0`;
- if `fnc = 1` and `isOld0 = 0` (occupied-leaf non-inclusion):
  `key ≠ oldKey` and `root = smtRootFrom H2 keyBits siblings d (H1 oldKey oldValue)`. -/
def Spec (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ} (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (input : Inputs nLevels (F p)) : Prop :=
  input.enabled = 1 →
    let d := smtInsLevel input.siblings
    let keyBits := smtKeyBits nLevels nBits hlev input.key
    input.siblings[nLevels - 1]'(by omega) = 0 ∧
    (input.fnc = 0 → input.isOld0 = 0 ∧
      input.root = smtRootFrom H2 keyBits input.siblings d (H1 input.key input.value)) ∧
    (input.fnc = 1 → input.isOld0 = 1 →
      input.root = smtRootFrom H2 keyBits input.siblings d 0) ∧
    (input.fnc = 1 → input.isOld0 = 0 →
      input.key ≠ input.oldKey ∧
      input.root = smtRootFrom H2 keyBits input.siblings d (H1 input.oldKey input.oldValue))

instance elaborated (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    ElaboratedCircuit (F p) (Inputs nLevels) unit
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum) := by
  elaborate_circuit

/- Pure algebraic characterization of `SMTVerifierSMChain` on a one-hot `levIns` vector. -/
omit [Fact (p > 2)] in
private lemma runStates_of_oneHot {nLevels : ℕ} (is0 fnc en : F p) (hen : IsBool en) (d : ℕ)
    (levIns : Vector (F p) nLevels)
    (hlev : ∀ i (hi : i < nLevels), levIns[i] = if i = d then 1 else 0) :
    ∀ k (hk : k ≤ nLevels),
      let pref : Vector (F p) k := Vector.ofFn fun (i : Fin k) => levIns[i.val]'(by omega)
      let init : SMTVerifierSM.State (F p) := ⟨en, 0, 0, 0, 1 - en⟩
      SMTVerifierSMChain.runLast is0 fnc pref init =
        (if en = 0 then ⟨0, 0, 0, 0, 1⟩
         else if k ≤ d then ⟨1, 0, 0, 0, 0⟩
         else if k = d + 1 then ⟨0, is0, fnc * (1 - is0), 1 - fnc, 0⟩
         else ⟨0, 0, 0, 0, 1 - fnc + fnc * (1 - is0) + is0⟩) ∧
      ∀ i (hi : i < k),
        (SMTVerifierSMChain.runStates is0 fnc pref init)[i] =
          if en = 0 then ⟨0, 0, 0, 0, 1⟩
          else if i < d then ⟨1, 0, 0, 0, 0⟩
          else if i = d then ⟨0, is0, fnc * (1 - is0), 1 - fnc, 0⟩
          else ⟨0, 0, 0, 0, 1 - fnc + fnc * (1 - is0) + is0⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    simp only [SMTVerifierSMChain.runLast]
    rcases hen with h0 | h1
    · simp [h0]
    · simp [h1]
  | succ m ih =>
    intro hm
    have ⟨ihLast, ihStates⟩ := ih (by omega)
    dsimp only at ihLast ihStates ⊢
    set prefS : Vector (F p) (m + 1) := Vector.ofFn fun (i : Fin (m + 1)) => levIns[i.val]'(by omega)
    set prefM : Vector (F p) m := Vector.ofFn fun (i : Fin m) => levIns[i.val]'(by omega)
    have hslice : initVec prefS = prefM := by
      apply Vector.ext; intro i hi; simp [initVec, prefS, prefM]
    have hlm : prefS[m] = if m = d then 1 else 0 := by
      simp only [prefS, Vector.getElem_ofFn]; exact hlev m (by omega)
    have hstep_eq :
        SMTVerifierSM.step is0 prefS[m] fnc (SMTVerifierSMChain.runLast is0 fnc prefM ⟨en, 0, 0, 0, 1 - en⟩) =
        (if en = 0 then ⟨0, 0, 0, 0, 1⟩
         else if m + 1 ≤ d then ⟨1, 0, 0, 0, 0⟩
         else if m + 1 = d + 1 then ⟨0, is0, fnc * (1 - is0), 1 - fnc, 0⟩
         else ⟨0, 0, 0, 0, 1 - fnc + fnc * (1 - is0) + is0⟩) := by
      rw [ihLast, hlm]
      rcases hen with h0 | h1
      · simp [h0, SMTVerifierSM.step]
      · simp only [h1, one_ne_zero, ↓reduceIte]
        by_cases hmd : m < d
        · have hle : m ≤ d := by omega
          have hle2 : m + 1 ≤ d := by omega
          have hne : m ≠ d := by omega
          simp [hle, hle2, hne, SMTVerifierSM.step]
        · by_cases hmeq : m = d
          · rw [hmeq]
            simp only [Nat.le_refl, ↓reduceIte, show ¬ (d + 1 ≤ d) by omega, SMTVerifierSM.step]
            congr 1 <;> ring
          · have hng : ¬ (m ≤ d) := by omega
            have hng2 : ¬ (m + 1 ≤ d) := by omega
            have hne2 : m + 1 ≠ d + 1 := by omega
            by_cases hmd1 : m = d + 1
            · simp only [hng, hng2, hmeq, hne2, ↓reduceIte]
              simp only [hmd1, ↓reduceIte, SMTVerifierSM.step]
              congr 1 <;> ring
            · simp only [hng, hng2, hmeq, hne2, hmd1, ↓reduceIte, SMTVerifierSM.step]
              congr 1 <;> ring
    refine ⟨?_, ?_⟩
    · simp only [SMTVerifierSMChain.runLast, hslice]
      exact hstep_eq
    · intro i hi
      simp only [SMTVerifierSMChain.runStates, hslice, Vector.getElem_push]
      by_cases hlt : i < m
      · simp only [hlt, ↓reduceDIte]
        exact ihStates i hlt
      · simp only [hlt, ↓reduceDIte]
        have him : i = m := by omega
        rw [him, hstep_eq]
        rcases hen with h0 | h1
        · simp [h0]
        · by_cases hmd : m < d
          · have hle2 : m + 1 ≤ d := by omega
            simp [h1, hmd, hle2]
          · by_cases hmeq : m = d
            · rw [hmeq]
              simp [h1, show ¬ (d + 1 ≤ d) by omega]
            · have hng2 : ¬ (m + 1 ≤ d) := by omega
              simp [h1, hmd, hmeq, hng2]

/- Pure evaluation of `SMTVerifierLevelLoop.evalBottomUp` on the states produced by `SMTVerifierSMChain`
when `enabled = 1`: yields `smtRootFrom H2 lrbits siblings d leaf`. -/
omit [Fact (p > 2)] in
private lemma evalBottomUp_of_verifierStates (H2 : F p → F p → F p) {nLevels : ℕ}
    (d : ℕ) (hd : d < nLevels) (is0 fnc : F p)
    (states : Vector (SMTVerifierSM.State (F p)) nLevels)
    (siblings lrbits : Vector (F p) nLevels) (old1leaf new1leaf : F p)
    (hst : ∀ i (hi : i < nLevels), states[i] =
      if i < d then ⟨1, 0, 0, 0, 0⟩
      else if i = d then ⟨0, is0, fnc * (1 - is0), 1 - fnc, 0⟩
      else ⟨0, 0, 0, 0, 1 - fnc + fnc * (1 - is0) + is0⟩) :
    let leaf := old1leaf * (fnc * (1 - is0)) + new1leaf * (1 - fnc)
    ∀ m (_hm : m ≤ nLevels),
      (m < nLevels - d →
        SMTVerifierLevelLoop.evalBottomUp H2 states siblings lrbits old1leaf new1leaf m = 0) ∧
      (nLevels - d ≤ m →
        smtRootFrom H2 lrbits siblings (nLevels - m)
          (SMTVerifierLevelLoop.evalBottomUp H2 states siblings lrbits old1leaf new1leaf m) =
        smtRootFrom H2 lrbits siblings d leaf) := by
  intro leaf m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ => rfl, fun hge => absurd hge (by omega)⟩
  | succ k ih =>
    intro hk
    have ⟨ihZero, ihRoot⟩ := ih (by omega)
    have hidx_lt : nLevels - 1 - k < nLevels := by omega
    have hstep_def :
        SMTVerifierLevelLoop.evalBottomUp H2 states siblings lrbits old1leaf new1leaf (k + 1) =
        smtHashLR H2 (lrbits[nLevels - 1 - k]'hidx_lt)
          (SMTVerifierLevelLoop.evalBottomUp H2 states siblings lrbits old1leaf new1leaf k)
          (siblings[nLevels - 1 - k]'hidx_lt) * (states[nLevels - 1 - k]'hidx_lt).top +
        old1leaf * (states[nLevels - 1 - k]'hidx_lt).iold +
        new1leaf * (states[nLevels - 1 - k]'hidx_lt).inew := by
      simp only [SMTVerifierLevelLoop.evalBottomUp, hidx_lt, ↓reduceDIte]
    rw [hst (nLevels - 1 - k) hidx_lt] at hstep_def
    constructor
    · intro hlt
      have hgt_d : ¬ (nLevels - 1 - k < d) := by omega
      have hne_d : nLevels - 1 - k ≠ d := by omega
      simp only [hgt_d, hne_d, ↓reduceIte] at hstep_def
      rw [hstep_def]; ring
    · intro hge
      by_cases heq : k + 1 = nLevels - d
      · have hidx_eq : nLevels - 1 - k = d := by omega
        have hrem_eq : nLevels - (k + 1) = d := by omega
        simp only [hidx_eq, lt_self_iff_false, ↓reduceIte] at hstep_def
        rw [hrem_eq, hstep_def]
        congr 1; simp [leaf]
      · have hgt : nLevels - d ≤ k := by omega
        have hlt_d : nLevels - 1 - k < d := by omega
        simp only [hlt_d, ↓reduceIte, mul_one, mul_zero, add_zero] at hstep_def
        have hrem : nLevels - k = (nLevels - (k + 1)) + 1 := by omega
        have hih := ihRoot hgt
        rw [hrem] at hih
        simp only [smtRootFrom, show nLevels - (k + 1) < nLevels by omega, ↓reduceDIte] at hih
        have hidx_eq : nLevels - (k + 1) = nLevels - 1 - k := by omega
        rw [hstep_def, ← hih]
        simp only [hidx_eq]

omit [Fact (p > 2)] in
theorem soundness (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalAssertion.Soundness (F p)
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum)
      Assumptions (Spec hash.h1 hash.h2 hn2 hlev) := by
  circuit_proof_start [SMTLeafAndKeys.circuit, SMTLeafAndKeys.Spec, SMTLeafAndKeys.outFn,
    SMTLevIns.circuit, SMTLevIns.Assumptions, SMTLevIns.Spec,
    SMTVerifierSMChain.circuit, SMTVerifierSMChain.Spec, SMTVerifierSMChain.outFn,
    SMTVerifierLevelLoop.circuit, SMTVerifierLevelLoop.Assumptions,
    SMTVerifierLevelLoop.SpecAt, SMTVerifierLevelLoop.outFn,
    SMTVerifierKeyCheck.circuit, SMTVerifierKeyCheck.Assumptions, SMTVerifierKeyCheck.Spec,
    ForceEqualIfEnabled.circuit]
  obtain ⟨hen_b, hi0_b, hf_b⟩ := h_assumptions
  obtain ⟨⟨hH1Old, hH1New, _hOldBits, hNewBits⟩, hLevIns, hSM, hSum1, hLoop, hKeyChk, hKey0, hEqRoot⟩ :=
    h_holds
  intro hen1
  obtain ⟨hLastSib, hLevInd⟩ := hLevIns hen_b
  have hLast0 : input_siblings[nLevels - 1]'(by omega) = 0 := hLastSib hen1
  set d := smtInsLevel input_siblings
  have hd_lt : d < nLevels := smtInsLevel_lt (by omega : 1 ≤ nLevels) input_siblings
  obtain ⟨hStates, hLast⟩ := hSM
  have hchar := runStates_of_oneHot input_isOld0 input_fnc input_enabled hen_b d
    (eval env (SMTLevIns.packLevIns nLevels hn2 _ _ _)) hLevInd nLevels (Nat.le_refl _)
  have hpref_eq (v : Vector (F p) nLevels) :
      (Vector.ofFn fun (i : Fin nLevels) => v[i.val]'i.isLt) = v := by
    apply Vector.ext; intro i hi; simp
  rw [hpref_eq] at hchar
  rw [hchar.1] at hLast
  have hFnc0_isOld0 : input_fnc = 0 → input_isOld0 = 0 := by
    intro hf0
    rw [hLast] at hSum1
    have hng : ¬ (nLevels ≤ d) := by omega
    simp only [hen1, one_ne_zero, hng, ↓reduceIte, hf0, zero_mul, sub_zero] at hSum1
    split_ifs at hSum1 <;> linear_combination hSum1
  have hLrBool : ∀ i (_hi : i < nLevels),
      IsBool (env.get (i₀ + hash.len1 + hash.len1 + SMTLeafAndKeys.n2bLen nBits + i)) := by
    intro i hi
    have hb := congrArg (fun v => v[i]'hi) hNewBits
    simp only [Vector.getElem_ofFn] at hb
    rw [hb]
    exact smtKeyBits_isBool nLevels nBits hlev input_key i hi
  have hLoop_eq := hLoop hLrBool
  rw [hStates, hNewBits, hH1Old, hH1New] at hLoop_eq
  have hRootEval := (evalBottomUp_of_verifierStates hash.h2 d hd_lt input_isOld0 input_fnc
    _ input_siblings (smtKeyBits nLevels nBits hlev input_key)
    (hash.h1 input_oldKey input_oldValue) (hash.h1 input_key input_value)
    (fun i hi => by rw [hchar.2 i hi]; simp [hen1]) nLevels (Nat.le_refl _)).2 (by omega)
  simp only [Nat.sub_self, smtRootFrom] at hRootEval
  rw [hRootEval] at hLoop_eq
  have hCompRootEq : input_root =
      smtRootFrom hash.h2 (smtKeyBits nLevels nBits hlev input_key) input_siblings d
        (hash.h1 input_oldKey input_oldValue * (input_fnc * (1 - input_isOld0)) +
          hash.h1 input_key input_value * (1 - input_fnc)) := by
    have heq := hEqRoot hen_b hen1
    rw [← heq, hLoop_eq]
  have hKeySpec := hKeyChk ⟨hf_b, hi0_b, hen_b⟩
  refine ⟨hLast0, fun hf0 => ?_, fun hf1 hi01 => ?_, fun hf1 hi00 => ?_⟩
  · have hi00 := hFnc0_isOld0 hf0
    refine ⟨hi00, ?_⟩
    rw [hCompRootEq, hf0, hi00]; simp
  · rw [hCompRootEq, hf1, hi01]; simp
  · refine ⟨fun hkeq => ?_, ?_⟩
    · rw [hKeySpec] at hKey0
      simp only [hf1, hi00, hkeq.symm, hen1, and_self, ↓reduceIte] at hKey0
      exact one_ne_zero hKey0
    · rw [hCompRootEq, hf1, hi00]; simp

omit [Fact (p > 2)] in
theorem completeness (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalAssertion.Completeness (F p)
      (main hash nLevels nBits hn2 hlev hp_lt hp_sum)
      Assumptions (Spec hash.h1 hash.h2 hn2 hlev) := by
  circuit_proof_start [SMTLeafAndKeys.circuit, SMTLeafAndKeys.Spec, SMTLeafAndKeys.outFn,
    SMTLevIns.circuit, SMTLevIns.Assumptions, SMTLevIns.ProverAssumptions, SMTLevIns.Spec,
    SMTVerifierSMChain.circuit, SMTVerifierSMChain.Spec, SMTVerifierSMChain.outFn,
    SMTVerifierLevelLoop.circuit, SMTVerifierLevelLoop.Assumptions,
    SMTVerifierLevelLoop.SpecAt, SMTVerifierLevelLoop.outFn,
    SMTVerifierKeyCheck.circuit, SMTVerifierKeyCheck.Assumptions, SMTVerifierKeyCheck.Spec,
    ForceEqualIfEnabled.circuit]
  obtain ⟨hen_b, hi0_b, hf_b⟩ := h_assumptions
  obtain ⟨⟨hH1Old, hH1New, _hOldBits, hNewBits⟩, hLevIns, hSM, hLoop, hKeyChk⟩ := h_env
  have hLastSib_prov : input_enabled = 1 → input_siblings[nLevels - 1]'(by omega) = 0 :=
    fun hen1 => (h_spec hen1).1
  obtain ⟨_, hLevInd⟩ := hLevIns ⟨hen_b, hLastSib_prov⟩ hen_b
  set d := smtInsLevel input_siblings
  have hd_lt : d < nLevels := smtInsLevel_lt (by omega : 1 ≤ nLevels) input_siblings
  obtain ⟨hStates, hLast⟩ := hSM
  have hchar := runStates_of_oneHot input_isOld0 input_fnc input_enabled hen_b d
    (eval env.toEnvironment (SMTLevIns.packLevIns nLevels hn2 _ _ _)) hLevInd nLevels (Nat.le_refl _)
  have hpref_eq (v : Vector (F p) nLevels) :
      (Vector.ofFn fun (i : Fin nLevels) => v[i.val]'i.isLt) = v := by
    apply Vector.ext; intro i hi; simp
  rw [hpref_eq] at hchar
  rw [hchar.1] at hLast
  have hLrBool : ∀ i (_hi : i < nLevels),
      IsBool (env.toEnvironment.get (i₀ + hash.len1 + hash.len1 +
        SMTLeafAndKeys.n2bLen nBits + i)) := by
    intro i hi
    have hb := congrArg (fun v => v[i]'hi) hNewBits
    simp only [Vector.getElem_ofFn] at hb
    rw [hb]
    exact smtKeyBits_isBool nLevels nBits hlev input_key i hi
  have hLoop_eq := hLoop hLrBool
  rw [hStates, hNewBits, hH1Old, hH1New] at hLoop_eq
  have hKeySpec := hKeyChk ⟨hf_b, hi0_b, hen_b⟩
  refine ⟨⟨hen_b, hLastSib_prov⟩, ?_, hLrBool, ⟨hf_b, hi0_b, hen_b⟩, ?_, ⟨hen_b, fun hen1 => ?_⟩⟩
  · rw [hLast]
    rcases hen_b with h0 | h1
    · simp [h0]
    · have hng : ¬ (nLevels ≤ d) := by omega
      simp only [h1, one_ne_zero, hng, ↓reduceIte]
      rcases hf_b with hf0 | hf1
      · have hi00 := ((h_spec h1).2.1 hf0).1
        split_ifs <;> simp [hf0, hi00]
      · rcases hi0_b with hi0 | hi0 <;> (split_ifs <;> simp [hf1, hi0])
  · rw [hKeySpec]
    rcases hen_b with h0 | h1
    · simp [h0]
    · rcases hf_b with hf0 | hf1
      · simp [hf0]
      · rcases hi0_b with hi00 | hi01
        · have hne : input_key ≠ input_oldKey := ((h_spec h1).2.2.2 hf1 hi00).1
          have hne' : input_oldKey ≠ input_key := fun h => hne h.symm
          simp [hf1, hi00, hne']
        · simp [hi01]
  · have hRootEval := (evalBottomUp_of_verifierStates hash.h2 d hd_lt input_isOld0 input_fnc
      _ input_siblings (smtKeyBits nLevels nBits hlev input_key)
      (hash.h1 input_oldKey input_oldValue) (hash.h1 input_key input_value)
      (fun i hi => by rw [hchar.2 i hi]; simp [hen1]) nLevels (Nat.le_refl _)).2 (by omega)
    simp only [Nat.sub_self, smtRootFrom] at hRootEval
    rw [hRootEval] at hLoop_eq
    have htarget : input_root =
        smtRootFrom hash.h2 (smtKeyBits nLevels nBits hlev input_key) input_siblings d
          (hash.h1 input_oldKey input_oldValue * (input_fnc * (1 - input_isOld0)) +
            hash.h1 input_key input_value * (1 - input_fnc)) := by
      rcases hf_b with hf0 | hf1
      · obtain ⟨hi00, hr⟩ := (h_spec hen1).2.1 hf0
        rw [hr, hf0, hi00]; simp
      · rcases hi0_b with hi00 | hi01
        · obtain ⟨_, hr⟩ := (h_spec hen1).2.2.2 hf1 hi00
          rw [hr, hf1, hi00]; simp
        · have hr := (h_spec hen1).2.2.1 hf1 hi01
          rw [hr, hf1, hi01]; simp
    rw [hLoop_eq, htarget]

def circuit (hash : SMTHashPair p) (nLevels nBits : ℕ)
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits) (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalAssertion (F p) (Inputs nLevels) where
  main := main hash nLevels nBits hn2 hlev hp_lt hp_sum
  elaborated := elaborated hash nLevels nBits hn2 hlev hp_lt hp_sum
  Assumptions := Assumptions
  Spec := Spec hash.h1 hash.h2 hn2 hlev
  soundness := soundness hash nLevels nBits hn2 hlev hp_lt hp_sum
  completeness := completeness hash nLevels nBits hn2 hlev hp_lt hp_sum
  computableWitnesses := by
    have hlt1 : hash.outIdx1 < hash.len1 := hash.outIdx1_lt
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : nLevels ≠ 0) with ⟨m, rfl⟩
    computable_witnesses [SMTLeafAndKeys.outFn, SMTLevIns.packLevIns,
      SMTVerifierSMChain.outFn, SMTVerifierSMChain.lastStateExpr,
      SMTVerifierSMChain.stepStateExpr, SMTVerifierLevelLoop.outFn, SMTVerifierLevelLoop.outExpr]

/-- BN254 Poseidon `SMTVerifier(nLevels)` (`smtverifier.circom`, for `2 ≤ nLevels ≤ 254`). -/
def circuitPoseidonBN254 (nLevels : ℕ) (hn2 : 2 ≤ nLevels) (hn254 : nLevels ≤ 254) :
    FormalAssertion (F pBN254) (Inputs nLevels) :=
  circuit smtHashPoseidonBN254 nLevels 254 hn2 hn254
    (inferInstance : Fact (pBN254 < 2 ^ 254)).elim CompConstant.hp_sumBits_254

/-- BLS12-381 Poseidon `SMTVerifier(nLevels)` (for `2 ≤ nLevels ≤ 255`). -/
def circuitPoseidonBLS12_381 (nLevels : ℕ) (hn2 : 2 ≤ nLevels) (hn255 : nLevels ≤ 255) :
    FormalAssertion (F pBLS12_381) (Inputs nLevels) :=
  circuit smtHashPoseidonBLS12_381 nLevels 255 hn2 hn255
    (inferInstance : Fact (pBLS12_381 < 2 ^ 255)).elim CompConstant.hp_sumBits_255

/-- MiMC7 `SMTVerifier(nLevels)` for any prime field `F p` (`2 ≤ nLevels ≤ nBits`). -/
def circuitMiMC (nLevels nBits : ℕ) (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (hp_lt : p < 2 ^ nBits)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs nBits)) :
    FormalAssertion (F p) (Inputs nLevels) :=
  circuit smtHashMiMC nLevels nBits hn2 hlev hp_lt hp_sum

end SMTVerifier

end Circomlib
