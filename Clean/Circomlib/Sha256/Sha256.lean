module

public import Clean.Circuit
public import Clean.Utils.Tactics
public import Clean.Utils.Bits
public import Clean.Utils.Bitwise
public import Clean.Utils.Fin
public import Clean.Gadgets.Boolean
public import Clean.Circomlib.Bitify
public import Clean.Circomlib.BinSum
public import Clean.Circomlib.Sha256.Primitives
public import Clean.Circomlib.Sha256.Compression
public import Clean.Specs.SHA256

@[expose] public section

open Clean

/-
Original source code (LGPL-3.0):
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/sha256/
  - sha256.circom
  - sha256_2.circom
-/

namespace Circomlib
open Utils.Bits

namespace Sha256

open Specs.SHA256 (unpackWordsLE unpackWordsBE packWordsBE packWordsLE reverseWords32
  numBlocks padBits sha256Bits digestWordsToNat sha256_2MessageBits sha256_2)

variable {p : ℕ} [Fact p.Prime] [Fact (p > 2)]

/-! ## Sha256 (`sha256/sha256.circom`) -/

def paddedExpr (nBits : ℕ) (inp : Vector (Expression (F p)) nBits) :
    Vector (Expression (F p)) (numBlocks nBits * 512) :=
  let totalBits := numBlocks nBits * 512
  Vector.mapFinRange totalBits fun k =>
    if h : k.val < nBits then inp[k.val]'h
    else if k.val = nBits then (1 : Expression (F p))
    else if k.val < totalBits - 64 then (0 : Expression (F p))
    else Expression.const (((nBits >>> (totalBits - 1 - k.val)) &&& 1 : ℕ) : F p)

def blockSlice {α : Type} (nBlocks : ℕ) (padded : Vector α (nBlocks * 512))
    (b : Fin nBlocks) : Vector α 512 :=
  Vector.mapFinRange 512 fun k => padded[b.val * 512 + k.val]'(by omega)

def blockStep (hp : 2 ^ 35 < p) (nBits : ℕ)
    (padded : Vector (Expression (F p)) (numBlocks nBits * 512))
    (s : Vector (Expression (F p)) 256) (b : Fin (numBlocks nBits)) :
    Circuit (F p) (Var (fields 256) (F p)) :=
  Sha256compression.circuit hp {
    hin := reverseWords32 8 s
    inp := blockSlice (numBlocks nBits) padded b
  }

@[implicit_reducible]
def blockConstantLength (hp : 2 ^ 35 < p) (nBits : ℕ)
    (padded : Vector (Expression (F p)) (numBlocks nBits * 512)) :
    Circuit.ConstantLength (fun (x : Vector (Expression (F p)) 256 × Fin (numBlocks nBits)) =>
      blockStep hp nBits padded x.1 x.2) where
  localLength := 54504
  localLength_eq _ _ := by
    simp only [blockStep, circuit_norm, Sha256compression.circuit]

def main (hp : 2 ^ 35 < p) (nBits : ℕ) (inp : Var (fields nBits) (F p)) :
    Circuit (F p) (Var (fields 256) (F p)) := do
  let h0 ← H.circuit 0 ()
  let h1 ← H.circuit 1 ()
  let h2 ← H.circuit 2 ()
  let h3 ← H.circuit 3 ()
  let h4 ← H.circuit 4 ()
  let h5 ← H.circuit 5 ()
  let h6 ← H.circuit 6 ()
  let h7 ← H.circuit 7 ()
  let initOut := packWordsBE 8 #v[h0, h1, h2, h3, h4, h5, h6, h7]
  let padded := paddedExpr nBits inp
  Circuit.foldlRangeDynamic (numBlocks nBits) initOut (blockStep hp nBits padded)
    (blockConstantLength hp nBits padded)

def initOutExpr (i₀ : ℕ) : Vector (Expression (F p)) 256 :=
  packWordsBE 8
    #v[Vector.mapRange 32 fun i => var { index := i₀ + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 32 + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 64 + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 96 + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 128 + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 160 + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 192 + i },
       Vector.mapRange 32 fun i => var { index := i₀ + 224 + i }]

def outVar (i₀ : ℕ) : ℕ → Vector (Expression (F p)) 256
  | 0 => initOutExpr i₀
  | k + 1 => packWordsBE 8 (Sha256compression.finalWordsExpr (i₀ + 256 + k * 54504))

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma fin_foldl_eq_outVar (i₀ : ℕ) (k : ℕ) :
    Fin.foldl k
      (fun (_ : Vector (Expression (F p)) 256) (i : Fin k) =>
        packWordsBE 8 (Sha256compression.finalWordsExpr (i₀ + 256 + i.val * 54504)))
      (initOutExpr i₀) = outVar i₀ k := by
  cases k with
  | zero => simp [outVar, Fin.foldl_zero]
  | succ k =>
    rw [Fin.foldl_succ_last, outVar]
    simp [Fin.val_last]

omit [Fact (p > 2)] in
private lemma foldlAcc_eq_outVar (hp : 2 ^ 35 < p) (nBits : ℕ)
    (padded : Vector (Expression (F p)) (numBlocks nBits * 512))
    (i₀ : ℕ) (k : ℕ) (hk : k < numBlocks nBits) :
    Circuit.FoldlM.foldlAcc (i₀ + 256) (Vector.finRange (numBlocks nBits))
      (blockStep hp nBits padded) (initOutExpr i₀) ⟨k, hk⟩ =
    outVar i₀ k := by
  simp only [Circuit.FoldlM.foldlAcc, blockStep, Vector.getElem_finRange, circuit_norm,
    Sha256compression.circuit]
  exact fin_foldl_eq_outVar i₀ k

def Assumptions {nBits : ℕ} (input : fields nBits (F p)) : Prop :=
  AllBool input

def Spec {nBits : ℕ} (input : fields nBits (F p)) (output : fields 256 (F p)) : Prop :=
  AllBool output ∧
  wordsToNat (unpackWordsBE 8 output) = sha256Bits nBits (input.map ZMod.val)

omit [Fact (p > 2)] in
private lemma allBool_paddedExpr {nBits : ℕ} (env : Environment (F p))
    {inpVar : Var (fields nBits) (F p)} {inp : fields nBits (F p)}
    (h_in : eval env inpVar = inp) (h_bool : AllBool inp) :
    AllBool (eval env (paddedExpr nBits inpVar)) := by
  intro k hk
  simp only [paddedExpr, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
  split_ifs with h1 h2 h3
  · have h_el : Expression.eval env inpVar[k] = inp[k] := by
      have := congrArg (fun v => v[k]'h1) h_in
      rw [eval_fields, Vector.getElem_map] at this
      exact this
    rw [h_el]
    exact h_bool k h1
  · exact Or.inr rfl
  · exact Or.inl rfl
  · simp only [Expression.eval]
    rcases Nat.and_one_is_mod (nBits >>> (numBlocks nBits * 512 - 1 - k)) ▸
      Nat.mod_two_eq_zero_or_one (nBits >>> (numBlocks nBits * 512 - 1 - k)) with h | h <;>
      simp [IsBool, h]

omit [Fact (p > 2)] in
private lemma wordsToNat_blockSlice_paddedExpr {nBits : ℕ} (env : Environment (F p))
    {inpVar : Var (fields nBits) (F p)} {inp : fields nBits (F p)}
    (h_in : eval env inpVar = inp) (b : Fin (numBlocks nBits)) :
    wordsToNat (unpackWordsBE 16 (eval env (blockSlice (numBlocks nBits) (paddedExpr nBits inpVar) b))) =
      (padBits nBits (inp.map ZMod.val))[b] := by
  apply Vector.ext; intro w hw
  simp only [wordsToNat, unpackWordsBE, padBits, bitsVal, fromBits, Vector.getElem_map,
    Vector.getElem_mapFinRange, Fin.getElem_fin]
  congr 1; funext acc k
  simp only [eval_fields, blockSlice, paddedExpr, Vector.getElem_map, Vector.getElem_mapFinRange]
  congr 1; congr 1
  have haux : ∀ i1 i2 (_ : i1 = i2),
      ZMod.val (Expression.eval env
        (if h : i1 < nBits then inpVar[i1]'h
        else if i1 = nBits then 1
        else if i1 < numBlocks nBits * 512 - 64 then 0
        else Expression.const (((nBits >>> (numBlocks nBits * 512 - 1 - i1)) &&& 1 : ℕ) : F p))) =
      (if h : i2 < nBits then inp[i2].val
       else if i2 = nBits then 1
       else if i2 < numBlocks nBits * 512 - 64 then 0
       else (nBits >>> (numBlocks nBits * 512 - 1 - i2)) &&& 1) := by
    rintro i1 _ rfl
    by_cases h1 : i1 < nBits
    · simp only [h1, ↓reduceDIte]
      have h_el : Expression.eval env inpVar[i1] = inp[i1] := by
        have := congrArg (fun v => v[i1]'h1) h_in
        rw [eval_fields, Vector.getElem_map] at this
        exact this
      rw [h_el]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i1 = nBits
      · simp only [h2, ↓reduceIte, Expression.eval, ZMod.val_one]
      · simp only [h2, ↓reduceIte]
        by_cases h3 : i1 < numBlocks nBits * 512 - 64
        · simp only [h3, ↓reduceIte, Expression.eval, ZMod.val_zero]
        · simp only [h3, ↓reduceIte, Expression.eval]
          have hlt : ((nBits >>> (numBlocks nBits * 512 - 1 - i1)) &&& 1) < p := by
            have hle : ((nBits >>> (numBlocks nBits * 512 - 1 - i1)) &&& 1) < 2 := by
              rw [Nat.and_one_is_mod]; exact Nat.mod_lt _ (by omega)
            exact lt_of_lt_of_le hle (Nat.Prime.two_le Fact.out)
          exact ZMod.val_natCast_of_lt hlt
  exact haux _ _ (by omega)

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma initOut_eq (i₀ : ℕ) :
    packWordsBE (α := Expression (F p)) 8
      #v[Vector.mapRange 32 fun i => var { index := i₀ + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + 32 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + 32 + 32 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 32 + 32 + 32 + 32 + 32 + 32 + 32 + i }] =
      initOutExpr i₀ := rfl

omit [Fact (p > 2)] in
private lemma constWord_elaborated_localLength (c : ℕ) (hc : c < 2 ^ 32) :
    (ConstWord.circuit (p := p) c hc).elaborated.localLength () = 32 := rfl

omit [Fact (p > 2)] in
private lemma constWord_elaborated_output (c : ℕ) (hc : c < 2 ^ 32) (n : ℕ) :
    (ConstWord.circuit (p := p) c hc).elaborated.output () n =
      Vector.mapRange 32 fun i => var { index := n + i } := rfl

omit [Fact (p > 2)] in
private lemma h_localLength (x : Fin 8) :
    (H.circuit (p := p) x).localLength () = 32 := rfl

omit [Fact (p > 2)] in
private lemma h_output (x : Fin 8) (n : ℕ) :
    (H.circuit (p := p) x).output () n = Vector.mapRange 32 fun i => var { index := n + i } := rfl

attribute [local circuit_norm] h_localLength h_output blockStep

omit [Fact (p > 2)] in
private lemma constWord_spec (c : ℕ) (hc : c < 2 ^ 32) (u : unit (F p)) (out : fields 32 (F p)) :
    (ConstWord.circuit (p := p) c hc).Spec u out = (AllBool out ∧ bitsVal out = c) := rfl

omit [Fact (p > 2)] in
private lemma constWord_assumptions (c : ℕ) (hc : c < 2 ^ 32) (u : unit (F p)) :
    (ConstWord.circuit (p := p) c hc).Assumptions u = True := rfl

@[reducible]
instance elaborated (hp : 2 ^ 35 < p) (nBits : ℕ) :
    ElaboratedCircuit (F p) (fields nBits) (fields 256) (main hp nBits) := by
  elaborate_circuit_with {
    localLength _ := 256 + numBlocks nBits * 54504
    output _ i₀ := outVar i₀ (numBlocks nBits)
  } using by
    simp only [circuit_norm, constWord_elaborated_localLength, constWord_elaborated_output]
    constructor
    · have hnb : 0 < numBlocks nBits := Nat.succ_pos _
      simp only [hnb, ↓reduceIte]
      omega
    · intro i₀
      have h256 : i₀ + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 = i₀ + 256 := by omega
      rw [initOut_eq, h256]
      exact fin_foldl_eq_outVar i₀ (numBlocks nBits)

omit [Fact (p > 2)] in
private lemma sha256comp_eval_mk (env : Environment (F p))
    (hin : Vector (Expression (F p)) 256) (inp : Vector (Expression (F p)) 512) :
    ProvableStruct.Clean.eval env (Sha256compression.Inputs.mk hin inp) =
      Sha256compression.Inputs.mk (eval env hin) (eval env inp) := rfl

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ 35 < p) (nBits : ℕ) :
    Soundness (F p) (main hp nBits) Assumptions Spec := by
  circuit_proof_start [h_localLength, h_output, constWord_spec, constWord_assumptions]
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hfold⟩ := h_holds
  have h256 : i₀ + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 = i₀ + 256 := by omega
  rw [h256, initOut_eq] at hfold
  simp only [add_assoc, Nat.reduceAdd] at hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7
  have h_init_vec : ∀ (k : ℕ) (hk : k < 8),
      (eval (Var := StateWords (Expression (F p))) env
        #v[Vector.mapRange 32 fun i => var { index := i₀ + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 32 + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 64 + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 96 + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 128 + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 160 + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 192 + i },
           Vector.mapRange 32 fun i => var { index := i₀ + 224 + i }])[k]'hk =
        Vector.mapRange 32 fun i => env.get (i₀ + (k * 32 + i)) := by
    intro k hk
    rw [← getElem_eval_vector (α := fields 32)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ, eval_fields];
       apply Vector.ext; intro t ht;
       simp only [Vector.getElem_map, Vector.getElem_mapRange, Expression.eval];
       congr 1; omega)
  have h_init_bool : AllBool (eval env (initOutExpr (p := p) i₀)) := by
    rw [initOutExpr, eval_packWordsBE]
    apply allBool_packWordsBE
    intro j
    rw [Fin.getElem_fin, h_init_vec j.val j.isLt]
    fin_cases j <;> simp only [Nat.reduceMul, Nat.zero_add]
    · exact hh0.1
    · exact hh1.1
    · exact hh2.1
    · exact hh3.1
    · exact hh4.1
    · exact hh5.1
    · exact hh6.1
    · exact hh7.1
  have h_init_val : wordsToNat (unpackWordsBE 8 (eval env (initOutExpr (p := p) i₀))) = Specs.SHA256.H0 := by
    rw [initOutExpr, eval_packWordsBE, unpackWordsBE_packWordsBE]
    apply Vector.ext; intro j hj
    simp only [wordsToNat, Vector.getElem_map]
    rw [h_init_vec j hj]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.zero_add]
    · exact hh0.2
    · exact hh1.2
    · exact hh2.2
    · exact hh3.2
    · exact hh4.2
    · exact hh5.2
    · exact hh6.2
    · exact hh7.2
  have h_pad_bool := allBool_paddedExpr env h_input h_assumptions
  have h_inv : ∀ (k : ℕ) (hk : k ≤ numBlocks nBits),
      AllBool (eval env (outVar (p := p) i₀ k)) ∧
      wordsToNat (unpackWordsBE 8 (eval env (outVar (p := p) i₀ k))) =
        Fin.foldl k
          (fun state (i : Fin k) =>
            Specs.SHA256.compressBlock state ((padBits nBits (input.map ZMod.val))[i.val]'(by omega)))
          Specs.SHA256.H0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [outVar, Fin.foldl_zero]
      exact ⟨h_init_bool, h_init_val⟩
    | succ k ih =>
      have hk_lt : k < numBlocks nBits := by omega
      obtain ⟨ih_bool, ih_val⟩ := ih (by omega)
      specialize hfold ⟨k, hk_lt⟩
      rw [foldlAcc_eq_outVar hp nBits (paddedExpr nBits input_var) i₀ k hk_lt] at hfold
      have hslice_bool : AllBool (eval env (blockSlice (numBlocks nBits) (paddedExpr nBits input_var) ⟨k, hk_lt⟩)) := by
        intro j hj
        have := h_pad_bool (k * 512 + j) (by omega)
        simp only [blockSlice, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange] at this ⊢
        exact this
      have hrev_bool : AllBool (eval env (reverseWords32 8 (outVar (p := p) i₀ k))) := by
        rw [eval_reverseWords32]
        intro j hj
        simp only [reverseWords32, Vector.getElem_mapFinRange]
        exact ih_bool _ (by omega)
      simp only [circuit_norm] at hfold
      have hc : Sha256compression.Spec
          { hin := eval env (reverseWords32 8 (outVar i₀ k)),
            inp := eval env (blockSlice (numBlocks nBits) (paddedExpr nBits input_var) ⟨k, hk_lt⟩) }
          (eval env (outVar i₀ (k + 1))) :=
        hfold ⟨hrev_bool, hslice_bool⟩
      refine ⟨hc.1, ?_⟩
      rw [Fin.foldl_succ_last, hc.2, eval_reverseWords32, unpackWordsLE_reverseWords32,
        wordsToNat_blockSlice_paddedExpr env h_input ⟨k, hk_lt⟩]
      rw [show Fin.foldl k
          (fun state (i : Fin k) =>
            Specs.SHA256.compressBlock state ((padBits nBits (input.map ZMod.val))[i.castSucc.val]'(by omega)))
          Specs.SHA256.H0 =
        Fin.foldl k
          (fun state (i : Fin k) =>
            Specs.SHA256.compressBlock state ((padBits nBits (input.map ZMod.val))[i.val]'(by omega)))
          Specs.SHA256.H0 from rfl, ← ih_val]
      simp [Fin.val_last]
  exact ⟨h_inv (numBlocks nBits) (le_refl _), fun _ => by simp [circuit_norm, Sha256compression.circuit]⟩

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ 35 < p) (nBits : ℕ) :
    Completeness (F p) (main hp nBits) Assumptions := by
  circuit_proof_start [h_localLength, h_output, constWord_spec, constWord_assumptions]
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hfold⟩ := h_env
  have h256 : i₀ + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 = i₀ + 256 := by omega
  rw [h256, initOut_eq] at hfold ⊢
  simp only [add_assoc, Nat.reduceAdd] at hh0 hh1 hh2 hh3 hh4 hh5 hh6 hh7
  have h_init_bool : AllBool (eval env.toEnvironment (initOutExpr (p := p) i₀)) := by
    rw [initOutExpr, eval_packWordsBE]
    apply allBool_packWordsBE
    intro j
    rw [Fin.getElem_fin, ← getElem_eval_vector (α := fields 32)]
    fin_cases j <;>
      (simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ, eval_fields, Vector.map_mapRange, Expression.eval, add_assoc])
    · exact hh0.1
    · exact hh1.1
    · exact hh2.1
    · exact hh3.1
    · exact hh4.1
    · exact hh5.1
    · exact hh6.1
    · exact hh7.1
  have h_pad_bool := allBool_paddedExpr env.toEnvironment h_input h_assumptions
  have h_inv : ∀ (k : ℕ) (hk : k ≤ numBlocks nBits),
      AllBool (eval env.toEnvironment (outVar (p := p) i₀ k)) := by
    intro k hk
    induction k with
    | zero => exact h_init_bool
    | succ k ih =>
      have hk_lt : k < numBlocks nBits := by omega
      have ih_bool := ih (by omega)
      specialize hfold ⟨k, hk_lt⟩
      rw [foldlAcc_eq_outVar hp nBits (paddedExpr nBits input_var) i₀ k hk_lt] at hfold
      have hslice_bool : AllBool (eval env.toEnvironment (blockSlice (numBlocks nBits) (paddedExpr nBits input_var) ⟨k, hk_lt⟩)) := by
        intro j hj
        have := h_pad_bool (k * 512 + j) (by omega)
        simp only [blockSlice, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange] at this ⊢
        exact this
      have hrev_bool : AllBool (eval env.toEnvironment (reverseWords32 8 (outVar (p := p) i₀ k))) := by
        rw [eval_reverseWords32]
        intro j hj
        simp only [reverseWords32, Vector.getElem_mapFinRange]
        exact ih_bool _ (by omega)
      simp only [circuit_norm] at hfold
      exact (hfold ⟨hrev_bool, hslice_bool⟩).1
  intro k
  rw [foldlAcc_eq_outVar hp nBits (paddedExpr nBits input_var) i₀ k.val k.isLt]
  simp only [circuit_norm, Sha256compression.circuit, Sha256compression.Assumptions]
  refine ⟨?_, ?_⟩
  · rw [eval_reverseWords32]
    intro j hj
    simp only [reverseWords32, Vector.getElem_mapFinRange]
    exact h_inv k.val (by omega) _ (by omega)
  · intro j hj
    have := h_pad_bool (k.val * 512 + j) (by omega)
    simp only [blockSlice, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange] at this ⊢
    exact this

omit [Fact (p > 2)] in
private lemma eval_paddedExpr (nBits : ℕ) (env env' : ProverEnvironment (F p))
    (inp : Vector (Expression (F p)) nBits)
    (h : eval env.toEnvironment inp = eval env'.toEnvironment inp) :
    eval env.toEnvironment (paddedExpr nBits inp) = eval env'.toEnvironment (paddedExpr nBits inp) := by
  apply Vector.ext; intro k hk
  simp only [paddedExpr, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
  split_ifs with h1 _ _
  · have := congrArg (fun v => v[k]'h1) h
    simp only [eval_fields, Vector.getElem_map] at this
    exact this
  · rfl
  · rfl
  · rfl

omit [Fact (p > 2)] in
private lemma eval_blockSlice (nBlocks : ℕ) (env : Environment (F p))
    (padded : Vector (Expression (F p)) (nBlocks * 512)) (b : Fin nBlocks) :
    eval env (blockSlice nBlocks padded b) = blockSlice nBlocks (eval env padded) b := by
  apply Vector.ext; intro k hk
  simp only [blockSlice, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]

omit [Fact (p > 2)] in
private lemma eval_outVar_eq {env env' : ProverEnvironment (F p)} {n k : ℕ}
    (h : env.AgreesBelow (n + 256 + k * 54504) env') :
    eval env.toEnvironment (outVar (p := p) n k) =
    eval env'.toEnvironment (outVar (p := p) n k) := by
  cases k with
  | zero =>
    unfold outVar initOutExpr
    apply Sha256compression.eval_packWordsBE_8_eq <;>
      (apply Vector.ext; intro i hi;
       simp only [eval_fields, Vector.getElem_map, Vector.getElem_mapRange, Expression.eval];
       exact h.get_eq (by omega))
  | succ k =>
    unfold outVar Sha256compression.finalWordsExpr
    apply Sha256compression.eval_packWordsBE_8_eq <;>
      (apply Vector.ext; intro i hi;
       simp only [eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange, Expression.eval];
       exact h.get_eq (by omega))

def circuit (hp : 2 ^ 35 < p) (nBits : ℕ) :
    FormalCircuit (F p) (fields nBits) (fields 256) where
  main := main hp nBits
  elaborated := elaborated hp nBits
  Assumptions := Assumptions
  Spec := Spec
  soundness := soundness hp nBits
  completeness := completeness hp nBits
  computableWitnesses := by
    intro n input env env'
    simp only [main, circuit_norm]
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 0) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 1) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 2) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 3) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 4) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 5) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 6) rfl (fun _ => rfl)
      · intro _; exact FormalCircuit.toSubcircuit_computableWitnesses (H.circuit 7) rfl (fun _ => rfl)
      · intro i h
        have hlen : ∀ x, (Sha256compression.circuit hp).localLength x = 54504 := fun _ => rfl
        simp only [hlen, Nat.add_zero]
        have h256 : n + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 = n + 256 := by omega
        rw [initOut_eq, h256, foldlAcc_eq_outVar hp nBits (paddedExpr nBits input) n i.val i.isLt]
        exact FormalCircuit.toSubcircuit_computableWitnesses (Sha256compression.circuit hp) rfl
          fun hagrees => by
            simp only [circuit_norm, eval_blockSlice, eval_paddedExpr nBits env env' input h]
            rw [eval_reverseWords32, eval_reverseWords32, eval_outVar_eq hagrees]
    · intro h hagrees
      have hlen : ∀ x, (Sha256compression.circuit hp).localLength x = 54504 := fun _ => rfl
      have h256 : n + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 = n + 256 := by omega
      have hnb : 0 < numBlocks nBits := Nat.succ_pos _
      simp only [hlen, hnb, ↓reduceDIte] at hagrees ⊢
      rw [initOut_eq, h256]
      have hfold_eq : Fin.foldl (numBlocks nBits)
          (fun acc (i : Fin (numBlocks nBits)) =>
            (Sha256compression.circuit hp).output
              { hin := reverseWords32 8 acc,
                inp := blockSlice (numBlocks nBits) (paddedExpr nBits input) i }
              (n + 256 + i.val * 54504))
          (initOutExpr (p := p) n) = outVar (p := p) n (numBlocks nBits) :=
        fin_foldl_eq_outVar n (numBlocks nBits)
      trans eval env.toEnvironment (outVar (p := p) n (numBlocks nBits))
      · exact congrArg (eval env.toEnvironment) hfold_eq
      · rw [eval_outVar_eq (hagrees.of_le (by omega))]
        exact (congrArg (eval env'.toEnvironment) hfold_eq).symm

/-! ## Sha256_2 (`sha256/sha256_2.circom`) -/

namespace Sha256_2

structure Inputs (F : Type) where
  a : F
  b : F
deriving ProvableStruct

lemma hp35_of_hp216 {q : ℕ} (hp : 2 ^ 216 < q) : 2 ^ 35 < q :=
  lt_of_le_of_lt (by decide) hp

/-- Padded 512-bit SHA-256 input block for `Sha256_2` from 216-bit decompositions of `a` and `b`. -/
def paddedBlock (bitsA bitsB : Vector (Expression (F p)) 216) : Vector (Expression (F p)) 512 :=
  Vector.mapFinRange 512 fun i =>
    if h1 : i.val < 216 then bitsA[215 - i.val]'(by omega)
    else if h2 : i.val < 432 then bitsB[431 - i.val]'(by omega)
    else if i.val = 432 then (1 : Expression (F p))
    else if i.val < 503 then (0 : Expression (F p))
    else Expression.const (((432 >>> (511 - i.val)) &&& 1 : ℕ) : F p)

def lowBits216 (digest : Vector (Expression (F p)) 256) : Vector (Expression (F p)) 216 :=
  Vector.mapFinRange 216 fun i => digest[255 - i.val]'(by omega)

def main (hp : 2 ^ 216 < p) (input : Var Inputs (F p)) :
    Circuit (F p) (Var field (F p)) := do
  let bitsA ← Num2Bits.circuit 216 hp input.a
  let bitsB ← Num2Bits.circuit 216 hp input.b
  let h0 ← H.circuit 0 ()
  let h1 ← H.circuit 1 ()
  let h2 ← H.circuit 2 ()
  let h3 ← H.circuit 3 ()
  let h4 ← H.circuit 4 ()
  let h5 ← H.circuit 5 ()
  let h6 ← H.circuit 6 ()
  let h7 ← H.circuit 7 ()
  let hin := packWordsLE 8 #v[h0, h1, h2, h3, h4, h5, h6, h7]
  let digest ← Sha256compression.circuit (hp35_of_hp216 hp) { hin := hin, inp := paddedBlock bitsA bitsB }
  Bits2Num.circuit 216 (lowBits216 digest)

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma testBit_add_mul_two_pow {a b n : ℕ} (ha : a < 2 ^ n) (k : ℕ) :
    (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  rw [Nat.testBit, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  split_ifs with hk
  · have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, show b * (2 ^ k * 2 ^ (n - k)) = b * 2 ^ (n - k) * 2 ^ k by ring,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    have h2 : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨c, hc⟩
    rw [hc, show b * (2 * c) = b * c * 2 by ring, Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two,
      Nat.add_mul_mod_self_right]
  · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n),
      Nat.div_eq_of_lt ha, Nat.zero_add]

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma testBit_digestWordsToNat (w : Vector ℕ 8) (hw : ∀ i : Fin 8, w[i] < 2 ^ 32) (k : ℕ) :
    (digestWordsToNat w).testBit k =
      if hk : k < 256 then (w[7 - k / 32]'(by omega)).testBit (k % 32) else false := by
  have haux : ∀ (m : ℕ) (hm : m ≤ 8) (k : ℕ),
      (∑ j ∈ Finset.range m, (if hj : 7 - j < 8 then w[7 - j]'hj else 0) * 2 ^ (32 * j)).testBit k =
        if hk : k < 32 * m then (w[7 - k / 32]'(by omega)).testBit (k % 32) else false := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [Finset.sum_range_succ]
      have hlt : ∑ j ∈ Finset.range m, (if hj : 7 - j < 8 then w[7 - j]'hj else 0) * 2 ^ (32 * j) < 2 ^ (32 * m) := by
        have hm8 : m ≤ 8 := by omega
        clear k ih hm
        revert hm8
        induction m with
        | zero => intro _; simp
        | succ m' ih' =>
          intro hm'
          rw [Finset.sum_range_succ]
          have h7m' : 7 - m' < 8 := by omega
          simp only [h7m', ↓reduceDIte]
          have h1 := ih' (by omega)
          have h2 : w[7 - m']'h7m' < 2 ^ 32 := hw ⟨7 - m', h7m'⟩
          calc _ < 2 ^ (32 * m') + w[7 - m']'h7m' * 2 ^ (32 * m') := Nat.add_lt_add_right h1 _
            _ = (1 + w[7 - m']'h7m') * 2 ^ (32 * m') := by ring
            _ ≤ 2 ^ 32 * 2 ^ (32 * m') := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (32 * (m' + 1)) := by rw [← pow_add]; congr 1; omega
      rw [testBit_add_mul_two_pow hlt]
      by_cases hk : k < 32 * m
      · have hk' : k < 32 * (m + 1) := by omega
        simp only [hk, hk', ↓reduceIte, ↓reduceDIte]
        rw [ih (by omega) k]
        simp only [hk, ↓reduceDIte]
      · simp only [hk, ↓reduceIte]
        have h7m : 7 - m < 8 := by omega
        simp only [h7m, ↓reduceDIte]
        by_cases hk' : k < 32 * (m + 1)
        · simp only [hk', ↓reduceDIte]
          have hdiv : k / 32 = m := by omega
          have hmod : k % 32 = k - 32 * m := by omega
          simp only [hdiv, hmod]
        · simp only [hk', ↓reduceDIte]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hw ⟨7 - m, h7m⟩) (Nat.pow_le_pow_right (by omega) (by omega)))
  have hrev : digestWordsToNat w =
      ∑ j ∈ Finset.range 8, (if hj : 7 - j < 8 then w[7 - j]'hj else 0) * 2 ^ (32 * j) := by
    have hfold : digestWordsToNat w = ∑ i : Fin 8, w[i] * 2 ^ (32 * (7 - i.val)) := by
      simp only [digestWordsToNat, Fin.foldl_succ_last, Fin.foldl_zero, Fin.sum_univ_eight,
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, Fin.val_last,
        Fin.getElem_fin, zero_add]
      rfl
    rw [hfold]
    rw [← Equiv.sum_comp (Fin.revPerm (n := 8))]
    trans ∑ j : Fin 8, (if hj : 7 - j.val < 8 then w[7 - j.val]'hj else 0) * 2 ^ (32 * j.val)
    · apply Finset.sum_congr rfl; intro j _
      have h7j : 7 - j.val < 8 := by omega
      simp only [h7j, ↓reduceDIte, Fin.revPerm_apply, Fin.val_rev, Fin.getElem_fin]
      have hsub : 8 - (j.val + 1) = 7 - j.val := by omega
      have hmul : 7 - (7 - j.val) = j.val := by omega
      simp only [hsub, hmul]
    · exact Fin.sum_univ_eq_sum_range (fun j => (if hj : 7 - j < 8 then w[7 - j]'hj else 0) * 2 ^ (32 * j)) 8
  rw [hrev, haux 8 (le_refl 8) k]

omit [Fact (p > 2)] in
private lemma digest_low216_eq {out : Vector (F p) 256} (hout : AllBool out) :
    bitsVal (Vector.mapFinRange 216 fun i => out[255 - i.val]'(by omega)) =
      digestWordsToNat (wordsToNat (unpackWordsBE 8 out)) % 2 ^ 216 := by
  have hlow_bool : AllBool (Vector.mapFinRange 216 fun i => out[255 - i.val]'(by omega)) := by
    intro i hi; simp only [Vector.getElem_mapFinRange]; exact hout (255 - i) (by omega)
  have hw_lt : ∀ i : Fin 8, (wordsToNat (unpackWordsBE 8 out))[i] < 2 ^ 32 := by
    intro i
    rw [Fin.getElem_fin]
    simp only [wordsToNat, unpackWordsBE, Vector.getElem_map, Vector.getElem_mapFinRange]
    exact bitsVal_lt fun j hj => by
      simp only [Vector.getElem_mapFinRange]; exact hout _ (by omega)
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_bitsVal hlow_bool k, Nat.testBit_mod_two_pow,
    testBit_digestWordsToNat _ hw_lt k]
  by_cases hk : k < 216
  · have hk256 : k < 256 := by omega
    simp only [hk, hk256, ↓reduceDIte, decide_true, Bool.true_and, Vector.getElem_mapFinRange]
    have hword_bool : AllBool (unpackWordsBE 8 out)[7 - k / 32] := by
      intro j hj; simp only [unpackWordsBE, Vector.getElem_mapFinRange]; exact hout _ (by omega)
    simp only [wordsToNat, Vector.getElem_map]
    rw [testBit_bitsVal hword_bool (k % 32)]
    have hmod32 : k % 32 < 32 := Nat.mod_lt _ (by omega)
    simp only [hmod32, ↓reduceDIte, unpackWordsBE, Vector.getElem_mapFinRange]
    have hidx : (7 - k / 32) * 32 + 31 - k % 32 = 255 - k := by omega
    simp only [hidx]
  · simp [hk]

omit [Fact (p > 2)] in
private lemma eval_packWordsLE_8 (env : Environment (F p))
    (v : Vector (Vector (Expression (F p)) 32) 8) :
    eval (Var := Var (fields 256) (F p)) env (packWordsLE 8 v) =
      packWordsLE 8 (eval (Var := StateWords (Expression (F p))) env v) :=
  eval_packWordsLE env v

omit [Fact (p > 2)] in
@[local computable_witnesses_law]
private lemma eval_packWordsLE_8_eq {env env' : ProverEnvironment (F p)}
    {w0 w1 w2 w3 w4 w5 w6 w7 : Vector (Expression (F p)) 32}
    (h0 : eval env.toEnvironment w0 = eval env'.toEnvironment w0)
    (h1 : eval env.toEnvironment w1 = eval env'.toEnvironment w1)
    (h2 : eval env.toEnvironment w2 = eval env'.toEnvironment w2)
    (h3 : eval env.toEnvironment w3 = eval env'.toEnvironment w3)
    (h4 : eval env.toEnvironment w4 = eval env'.toEnvironment w4)
    (h5 : eval env.toEnvironment w5 = eval env'.toEnvironment w5)
    (h6 : eval env.toEnvironment w6 = eval env'.toEnvironment w6)
    (h7 : eval env.toEnvironment w7 = eval env'.toEnvironment w7) :
    eval env.toEnvironment (packWordsLE 8 #v[w0, w1, w2, w3, w4, w5, w6, w7]) =
    eval env'.toEnvironment (packWordsLE 8 #v[w0, w1, w2, w3, w4, w5, w6, w7]) := by
  apply Vector.ext; intro i hi
  simp only [eval_fields, packWordsLE, Vector.getElem_map, Vector.getElem_mapFinRange]
  rcases (by omega : i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 ∨
      i / 32 = 4 ∨ i / 32 = 5 ∨ i / 32 = 6 ∨ i / 32 = 7) with
    h | h | h | h | h | h | h | h <;>
    simp only [h, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ]
  · have := congrArg (fun w => w[i % 32]'(by omega)) h0; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h1; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h2; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h3; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h4; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h5; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h6; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun w => w[i % 32]'(by omega)) h7; simp only [eval_fields, Vector.getElem_map] at this; exact this

omit [Fact (p > 2)] in
@[local computable_witnesses_law]
private lemma eval_paddedBlock_eq {env env' : ProverEnvironment (F p)}
    {bitsA bitsB : Vector (Expression (F p)) 216}
    (ha : eval env.toEnvironment bitsA = eval env'.toEnvironment bitsA)
    (hb : eval env.toEnvironment bitsB = eval env'.toEnvironment bitsB) :
    eval env.toEnvironment (paddedBlock bitsA bitsB) =
    eval env'.toEnvironment (paddedBlock bitsA bitsB) := by
  apply Vector.ext; intro k hk
  simp only [paddedBlock, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
  split_ifs with h1 h2 _ _
  · have := congrArg (fun v => v[215 - k]'(by omega)) ha; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · have := congrArg (fun v => v[431 - k]'(by omega)) hb; simp only [eval_fields, Vector.getElem_map] at this; exact this
  · rfl
  · rfl
  · rfl

omit [Fact (p > 2)] in
@[local computable_witnesses_law]
private lemma eval_lowBits216_eq {env env' : ProverEnvironment (F p)}
    {dig : Vector (Expression (F p)) 256}
    (hd : eval env.toEnvironment dig = eval env'.toEnvironment dig) :
    eval env.toEnvironment (lowBits216 dig) =
    eval env'.toEnvironment (lowBits216 dig) := by
  apply Vector.ext; intro k hk
  simp only [lowBits216, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
  have := congrArg (fun v => v[255 - k]'(by omega)) hd
  simp only [eval_fields, Vector.getElem_map] at this
  exact this

def ProverAssumptions (input : Inputs (F p)) (_ : ProverData (F p)) (_ : ProverHint (F p)) : Prop :=
  input.a.val < 2 ^ 216 ∧ input.b.val < 2 ^ 216

def Spec (input : Inputs (F p)) (output : F p) (_ : ProverData (F p)) : Prop :=
  input.a.val < 2 ^ 216 ∧ input.b.val < 2 ^ 216 ∧
  output.val = sha256_2 input.a.val input.b.val

omit [Fact (p > 2)] in
private lemma h_elaborated_localLength (x : Fin 8) :
    (ConstWord.circuit (p := p) Specs.SHA256.H0[x] (h0_lt_two_pow_32 x)).elaborated.localLength () = 32 := rfl

@[reducible]
instance elaborated (hp : 2 ^ 216 < p) :
    ElaboratedCircuit (F p) Inputs field (main hp) := by
  elaborate_circuit_with {
    localLength _ := 55193
    output _ i₀ := var { index := i₀ + 55192 }
  } using by
    refine ⟨?_, ?_, ?_⟩
    · intro _; dsimp only
      have h55 : 216 + (216 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + 54505))))))))) = 55193 := by omega
      rw [← h55, h_elaborated_localLength 0, h_elaborated_localLength 1, h_elaborated_localLength 2,
        h_elaborated_localLength 3, h_elaborated_localLength 4, h_elaborated_localLength 5,
        h_elaborated_localLength 6, h_elaborated_localLength 7]
    · intro _ i₀; dsimp only
      have h55 : i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 54504 = i₀ + 55192 := by omega
      rw [← h55, varFromOffset_field, h_elaborated_localLength 0, h_elaborated_localLength 1,
        h_elaborated_localLength 2, h_elaborated_localLength 3, h_elaborated_localLength 4,
        h_elaborated_localLength 5, h_elaborated_localLength 6, h_elaborated_localLength 7]
    · simp only [circuit_norm]

omit [Fact (p > 2)] in
private lemma num2Bits_spec (n : ℕ) (hn : 2 ^ n < p) (x : F p) (bits : fields n (F p))
    (d : ProverData (F p)) :
    (Num2Bits.circuit n hn).Spec x bits d = (x.val < 2 ^ n ∧ bits = fieldToBits n x) := rfl

omit [Fact (p > 2)] in
private lemma num2Bits_proverAssumptions (n : ℕ) (hn : 2 ^ n < p) (x : F p)
    (d : ProverData (F p)) (h : ProverHint (F p)) :
    (Num2Bits.circuit n hn).ProverAssumptions x d h = (x.val < 2 ^ n) := rfl

omit [Fact (p > 2)] in
private lemma num2Bits_assumptions (n : ℕ) (hn : 2 ^ n < p) (x : F p) (d : ProverData (F p)) :
    (Num2Bits.circuit n hn).Assumptions x d = True := rfl

omit [Fact (p > 2)] in
private lemma num2Bits_localLength (n : ℕ) (hn : 2 ^ n < p) (x : Var field (F p)) :
    (Num2Bits.circuit n hn).localLength x = n := rfl

omit [Fact (p > 2)] in
private lemma num2Bits_output (n : ℕ) (hn : 2 ^ n < p) (x : Var field (F p)) (i₀ : ℕ) :
    (Num2Bits.circuit n hn).output x i₀ = Vector.mapRange n fun i => var { index := i₀ + i } := rfl

attribute [local circuit_norm] num2Bits_localLength num2Bits_output num2Bits_assumptions

omit [Fact (p > 2)] in
private lemma wordsToNat_paddedBlock (env : Environment (F p))
    {bitsA bitsB : Vector (Expression (F p)) 216} {a b : F p}
    (ha_bits : eval env bitsA = fieldToBits 216 a)
    (hb_bits : eval env bitsB = fieldToBits 216 b) :
    wordsToNat (unpackWordsBE 16 (eval env (paddedBlock (p := p) bitsA bitsB))) =
      (padBits 432 (sha256_2MessageBits a.val b.val))[0]'(Nat.succ_pos _) := by
  apply Vector.ext; intro w hw
  unfold padBits
  simp only [wordsToNat, unpackWordsBE, bitsVal, fromBits, Vector.getElem_map, Vector.getElem_mapFinRange]
  congr 1; funext acc k
  simp only [eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange, paddedBlock, sha256_2MessageBits]
  congr 1; congr 1
  have hnb432 : numBlocks 432 = 1 := by decide
  have haux : ∀ i1 i2 (_ : i1 = i2) (_ : i1 < 512),
      ZMod.val (Expression.eval env
        (if h1 : i1 < 216 then bitsA[215 - i1]'(by omega)
        else if h2 : i1 < 432 then bitsB[431 - i1]'(by omega)
        else if i1 = 432 then (1 : Expression (F p))
        else if i1 < 503 then (0 : Expression (F p))
        else Expression.const (((432 >>> (511 - i1)) &&& 1 : ℕ) : F p))) =
      (if h : i2 < 432 then
         if i2 < 216 then (a.val >>> (215 - i2)) &&& 1 else (b.val >>> (431 - i2)) &&& 1
       else if i2 = 432 then 1
       else if i2 < numBlocks 432 * 512 - 64 then 0
       else (432 >>> (numBlocks 432 * 512 - 1 - i2)) &&& 1) := by
    rintro idx _ rfl hidx
    rw [hnb432]
    by_cases h1 : idx < 216
    · have h432 : idx < 432 := by omega
      simp only [h1, h432, ↓reduceDIte, ↓reduceIte]
      have hk' := congrArg (fun (v : Vector (F p) 216) => v[215 - idx]'(by omega)) ha_bits
      simp only [eval_fields, Vector.getElem_map, getElem_fieldToBits] at hk'
      rw [hk', Nat.and_one_is_mod]
      rcases Nat.mod_two_eq_zero_or_one (a.val >>> (215 - idx)) with h | h <;>
        simp [h, ZMod.val_zero, ZMod.val_one]
    · by_cases h2 : idx < 432
      · simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        have hk' := congrArg (fun (v : Vector (F p) 216) => v[431 - idx]'(by omega)) hb_bits
        simp only [eval_fields, Vector.getElem_map, getElem_fieldToBits] at hk'
        rw [hk', Nat.and_one_is_mod]
        rcases Nat.mod_two_eq_zero_or_one (b.val >>> (431 - idx)) with h | h <;>
          simp [h, ZMod.val_zero, ZMod.val_one]
      · simp only [h1, h2, ↓reduceDIte]
        by_cases h3 : idx = 432
        · simp [h3, Expression.eval, ZMod.val_one]
        · simp only [h3, ↓reduceIte]
          by_cases h4 : idx < 503
          · simp only [h4, ↓reduceIte, Expression.eval, ZMod.val_zero]
            by_cases h448 : idx < 1 * 512 - 64
            · simp [h448]
            · simp only [h448, ↓reduceIte]
              have hge9 : 1 * 512 - 1 - idx ≥ 9 := by omega
              have hlt : 432 < 2 ^ (1 * 512 - 1 - idx) :=
                lt_of_lt_of_le (by decide : 432 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) hge9)
              rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
          · have hge : ¬ idx < 1 * 512 - 64 := by omega
            have h511 : 1 * 512 - 1 - idx = 511 - idx := by omega
            simp only [h4, hge, h511, ↓reduceIte, Expression.eval]
            rcases Nat.and_one_is_mod (432 >>> (511 - idx)) ▸
              Nat.mod_two_eq_zero_or_one (432 >>> (511 - idx)) with h | h <;>
              simp [h, ZMod.val_zero, ZMod.val_one]
  exact haux _ _ (by omega) (by omega)

omit [Fact (p > 2)] in
private lemma allBool_packWordsLE_8 (env : Environment (F p))
    {w0 w1 w2 w3 w4 w5 w6 w7 : Vector (Expression (F p)) 32}
    (h0 : AllBool (eval env w0)) (h1 : AllBool (eval env w1))
    (h2 : AllBool (eval env w2)) (h3 : AllBool (eval env w3))
    (h4 : AllBool (eval env w4)) (h5 : AllBool (eval env w5))
    (h6 : AllBool (eval env w6)) (h7 : AllBool (eval env w7)) :
    AllBool (eval env (packWordsLE (α := Expression (F p)) 8 #v[w0, w1, w2, w3, w4, w5, w6, w7])) := by
  rw [eval_packWordsLE_8]
  apply allBool_packWordsLE
  intro j
  rw [Fin.getElem_fin, ← getElem_eval_vector (α := fields 32)]
  fin_cases j <;>
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

omit [Fact (p > 2)] in
private lemma wordsToNat_packWordsLE_8 (env : Environment (F p))
    {w0 w1 w2 w3 w4 w5 w6 w7 : Vector (Expression (F p)) 32}
    (h0 : bitsVal (eval env w0) = Specs.SHA256.H0[0])
    (h1 : bitsVal (eval env w1) = Specs.SHA256.H0[1])
    (h2 : bitsVal (eval env w2) = Specs.SHA256.H0[2])
    (h3 : bitsVal (eval env w3) = Specs.SHA256.H0[3])
    (h4 : bitsVal (eval env w4) = Specs.SHA256.H0[4])
    (h5 : bitsVal (eval env w5) = Specs.SHA256.H0[5])
    (h6 : bitsVal (eval env w6) = Specs.SHA256.H0[6])
    (h7 : bitsVal (eval env w7) = Specs.SHA256.H0[7]) :
    wordsToNat (unpackWordsLE 8 (eval env (packWordsLE (α := Expression (F p)) 8
      #v[w0, w1, w2, w3, w4, w5, w6, w7]))) = Specs.SHA256.H0 := by
  rw [eval_packWordsLE_8, unpackWordsLE_packWordsLE]
  apply Vector.ext; intro j hj
  simp only [wordsToNat, Vector.getElem_map]
  rw [← getElem_eval_vector (α := fields 32)]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

omit [Fact (p > 2)] in
private lemma allBool_paddedBlock (env : Environment (F p))
    {bitsA bitsB : Vector (Expression (F p)) 216} {a b : F p}
    (ha_bits : eval env bitsA = fieldToBits 216 a)
    (hb_bits : eval env bitsB = fieldToBits 216 b) :
    AllBool (eval env (paddedBlock (p := p) bitsA bitsB)) := by
  intro k hk
  simp only [paddedBlock, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
  split_ifs with h1 h2 h3 h4
  · have hk' := congrArg (fun (v : Vector (F p) 216) => v[215 - k]'(by omega)) ha_bits
    simp only [eval_fields, Vector.getElem_map, getElem_fieldToBits] at hk'
    rw [hk']
    rcases Nat.mod_two_eq_zero_or_one (a.val >>> (215 - k)) with h | h <;> simp [IsBool, h]
  · have hk' := congrArg (fun (v : Vector (F p) 216) => v[431 - k]'(by omega)) hb_bits
    simp only [eval_fields, Vector.getElem_map, getElem_fieldToBits] at hk'
    rw [hk']
    rcases Nat.mod_two_eq_zero_or_one (b.val >>> (431 - k)) with h | h <;> simp [IsBool, h]
  · exact Or.inr rfl
  · exact Or.inl rfl
  · simp only [Expression.eval]
    rcases Nat.and_one_is_mod (432 >>> (511 - k)) ▸ Nat.mod_two_eq_zero_or_one (432 >>> (511 - k)) with h | h <;>
      simp [IsBool, h]

omit [Fact (p > 2)] in
private lemma eval_lowBits216 (env : Environment (F p)) (dig : Vector (Expression (F p)) 256) :
    eval env (lowBits216 dig) =
      Vector.mapFinRange 216 fun j => (eval env dig)[255 - j.val]'(by omega) := by
  apply Vector.ext; intro i hi
  simp only [lowBits216, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]

omit [Fact (Nat.Prime p)] [Fact (p > 2)] in
private lemma sha256Bits_432 (a b : ℕ) :
    sha256Bits 432 (sha256_2MessageBits a b) =
      Specs.SHA256.compressBlock Specs.SHA256.H0
        ((padBits 432 (sha256_2MessageBits a b))[0]'(Nat.succ_pos _)) := by
  unfold sha256Bits
  change Fin.foldl 1
    (fun state (i : Fin 1) => Specs.SHA256.compressBlock state
      ((padBits 432 (sha256_2MessageBits a b))[i.val]'(Nat.lt_of_lt_of_le i.isLt (by decide))))
    Specs.SHA256.H0 = _
  rw [Fin.foldl_succ_last, Fin.foldl_zero]
  rfl

omit [Fact (p > 2)] in
private lemma eval_mapRange_var (env : Environment (F p)) (n ofs : ℕ) :
    eval (Var := fields n (Expression (F p))) env (Vector.mapRange n fun i => var { index := ofs + i }) =
      Vector.mapRange n fun i => env.get (ofs + i) := by
  simp only [eval_fields, Vector.map_mapRange, Expression.eval]

omit [Fact (p > 2)] in
theorem soundness (hp : 2 ^ 216 < p) :
    GeneralFormalCircuit.Soundness (F p) (main hp) (fun _ _ => True) Spec := by
  circuit_proof_start [num2Bits_spec, num2Bits_proverAssumptions,
    constWord_spec, constWord_assumptions,
    Sha256compression.circuit, Sha256compression.Assumptions, Sha256compression.Spec,
    Bits2Num.circuit]
  obtain ⟨⟨ha_lt, ha_bits⟩, ⟨hb_lt, hb_bits⟩, hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hcomp, hnum⟩ := h_holds
  have hha : eval (Var := fields 216 (Expression (F p))) env (Vector.mapRange 216 fun i => var { index := i₀ + i }) =
      fieldToBits 216 input_a := by rw [eval_mapRange_var]; exact ha_bits
  have hhb : eval (Var := fields 216 (Expression (F p))) env (Vector.mapRange 216 fun i => var { index := i₀ + 216 + i }) =
      fieldToBits 216 input_b := by rw [eval_mapRange_var]; exact hb_bits
  have hhin_bool := allBool_packWordsLE_8 env
    (by rw [eval_mapRange_var]; exact hh0.1) (by rw [eval_mapRange_var]; exact hh1.1)
    (by rw [eval_mapRange_var]; exact hh2.1) (by rw [eval_mapRange_var]; exact hh3.1)
    (by rw [eval_mapRange_var]; exact hh4.1) (by rw [eval_mapRange_var]; exact hh5.1)
    (by rw [eval_mapRange_var]; exact hh6.1) (by rw [eval_mapRange_var]; exact hh7.1)
  have hhin_words := wordsToNat_packWordsLE_8 env
    (by rw [eval_mapRange_var]; exact hh0.2) (by rw [eval_mapRange_var]; exact hh1.2)
    (by rw [eval_mapRange_var]; exact hh2.2) (by rw [eval_mapRange_var]; exact hh3.2)
    (by rw [eval_mapRange_var]; exact hh4.2) (by rw [eval_mapRange_var]; exact hh5.2)
    (by rw [eval_mapRange_var]; exact hh6.2) (by rw [eval_mapRange_var]; exact hh7.2)
  have hinp_bool := allBool_paddedBlock env hha hhb
  have hinp_words := wordsToNat_paddedBlock env hha hhb
  obtain ⟨hdig_bool, hdig_eq⟩ := hcomp ⟨hhin_bool, hinp_bool⟩
  have hlow_ev := eval_lowBits216 env (packWordsBE 8
    (Sha256compression.finalWordsExpr (p := p) (i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32)))
  have hlow_all : AllBool (eval env (lowBits216 (packWordsBE 8
      (Sha256compression.finalWordsExpr (p := p) (i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32))))) := by
    rw [hlow_ev]
    intro i hi; simp only [Vector.getElem_mapFinRange]; exact hdig_bool (255 - i) (by omega)
  obtain ⟨hout_eq, _⟩ := hnum hlow_all
  have hout_idx : i₀ + 55192 = i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 54504 := by omega
  refine ⟨ha_lt, hb_lt, ?_⟩
  rw [hout_idx, hout_eq]
  have hlow_lt : bitsVal (eval env (lowBits216 (packWordsBE 8
      (Sha256compression.finalWordsExpr (p := p) (i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + 32))))) < p :=
    lt_trans (bitsVal_lt hlow_all) hp
  have hfb : ∀ (v : Vector (F p) 216), fieldFromBits v = (bitsVal v : F p) := fun _ => rfl
  rw [hfb, ZMod.val_natCast_of_lt hlow_lt, hlow_ev, digest_low216_eq hdig_bool, hdig_eq,
    hhin_words, hinp_words, sha256_2, sha256Bits_432]

omit [Fact (p > 2)] in
theorem completeness (hp : 2 ^ 216 < p) :
    GeneralFormalCircuit.Completeness (F p) (main hp) ProverAssumptions (fun _ _ _ => True) := by
  circuit_proof_start [num2Bits_spec, num2Bits_proverAssumptions,
    constWord_spec, constWord_assumptions,
    Sha256compression.circuit, Sha256compression.Assumptions, Sha256compression.Spec,
    Bits2Num.circuit]
  obtain ⟨ha_lt, hb_lt⟩ := h_assumptions
  obtain ⟨ha, hb, hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hcomp, _⟩ := h_env
  have ha' := ha ha_lt
  have hb' := hb hb_lt
  have hhin_bool : AllBool (eval env.toEnvironment (packWordsLE (α := Expression (F p)) 8
      #v[Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + i },
         Vector.mapRange 32 fun i => var { index := i₀ + 216 + 216 + 32 + 32 + 32 + 32 + 32 + 32 + 32 + i }])) := by
    rw [eval_packWordsLE_8]
    apply allBool_packWordsLE
    intro j
    rw [Fin.getElem_fin, ← getElem_eval_vector (α := fields 32)]
    fin_cases j <;>
      simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ, eval_fields, Vector.map_mapRange, Expression.eval]
    · exact hh0.1
    · exact hh1.1
    · exact hh2.1
    · exact hh3.1
    · exact hh4.1
    · exact hh5.1
    · exact hh6.1
    · exact hh7.1
  set inpVec := paddedBlock (p := p) (Vector.mapRange 216 fun i => var { index := i₀ + i })
    (Vector.mapRange 216 fun i => var { index := i₀ + 216 + i })
  have hinp_bool : AllBool (eval env.toEnvironment inpVec) := by
    intro k hk
    simp only [inpVec, paddedBlock, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
    split_ifs with h1 h2 h3 h4
    · have hk' := congrArg (fun (v : Vector (F p) 216) => v[215 - k]'(by omega)) ha'.1.2
      simp only [Vector.getElem_mapRange, getElem_fieldToBits] at hk'
      simp only [Vector.getElem_mapRange, Expression.eval, hk']
      rcases Nat.mod_two_eq_zero_or_one (input_a.val >>> (215 - k)) with h | h <;> simp [IsBool, h]
    · have hk' := congrArg (fun (v : Vector (F p) 216) => v[431 - k]'(by omega)) hb'.1.2
      simp only [Vector.getElem_mapRange, getElem_fieldToBits] at hk'
      simp only [Vector.getElem_mapRange, Expression.eval, hk']
      rcases Nat.mod_two_eq_zero_or_one (input_b.val >>> (431 - k)) with h | h <;> simp [IsBool, h]
    · exact Or.inr rfl
    · exact Or.inl rfl
    · simp only [Expression.eval]
      rcases Nat.and_one_is_mod (432 >>> (511 - k)) ▸ Nat.mod_two_eq_zero_or_one (432 >>> (511 - k)) with h | h <;>
        simp [IsBool, h]
  have hdig_bool := (hcomp ⟨hhin_bool, hinp_bool⟩).1
  refine ⟨ha_lt, hb_lt, ⟨hhin_bool, hinp_bool⟩, ?_⟩
  intro i hi
  simp only [lowBits216, eval_fields, Vector.getElem_map, Vector.getElem_mapFinRange]
  have := hdig_bool (255 - i) (by omega)
  simp only [IsBool, eval_fields, Vector.getElem_map] at this ⊢
  exact this

def circuit (hp : 2 ^ 216 < p) : GeneralFormalCircuit (F p) Inputs field where
  main := main hp
  elaborated := elaborated hp
  ProverAssumptions := ProverAssumptions
  Spec := Spec
  soundness := soundness hp
  completeness := completeness hp
  computableWitnesses := by
    computable_witnesses [h_localLength, h_output, sha256comp_eval_mk]

end Sha256_2

end Sha256
end Circomlib
