module

public import Clean.Utils.Field
public import Clean.Utils.Bits
public import Clean.Gadgets.Boolean

@[expose] public section

/-!
# Sparse Merkle Tree (SMT) Specifications

Pure mathematical specifications for `iden3/circomlib` Sparse Merkle Trees (`smtverifier.circom`
and `smtprocessor.circom`), parameterized by arbitrary leaf and internal-node hash functions
`H1, H2 : F p → F p → F p` (instantiated with Poseidon or MiMC7 in the circuits):

- `smtHashLR`: oriented internal-node hash (`lrbit = 0` puts child on the left).
- `smtInsLevel`: unique insertion depth `d < nLevels` determined by the trailing zero siblings.
- `smtRootFrom`: upward Merkle root computation from depth `d` to the root.
- `smtFirstDiffFrom`, `smtPushDownUp`, `smtPushDown`: key-bit divergence and subtree push-down
  when inserting into or deleting from an occupied leaf.
- `smtKeyBits`: canonical `nLevels`-bit path extracted from a field-element key.
- `verifySpec`: semantic contract for `SMTVerifier` (inclusion and empty/occupied non-inclusion).
- `processSpec`: semantic contract for `SMTProcessor` (`NOOP`, `UPDATE`, `INSERT`, `DELETE`).
-/

namespace Specs.SMT

open Clean
open Utils.Bits

section Generic

variable {p : ℕ} [Fact p.Prime]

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

omit [Fact p.Prime] in
/-- Characterization of `smtFirstDiffFrom`: `some k` means `s ≤ k < nLevels`, equal on `[s, k)`,
and different at `k`; `none` means equal on `[s, nLevels)`. -/
lemma smtFirstDiffFrom_spec {nLevels : ℕ}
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

/-- High-level semantic Sparse Merkle Tree verification contract (`smtverifier.circom`):
when `enabled = 1`, the deepest sibling is `0` and, letting `d = smtInsLevel siblings` and
`keyBits` be the first `nLevels` bits of `key`:
- if `fnc = 0` (inclusion): `isOld0 = 0` and `root = smtRootFrom H2 keyBits siblings d (H1 key value)`;
- if `fnc = 1` and `isOld0 = 1` (empty-leaf non-inclusion):
  `root = smtRootFrom H2 keyBits siblings d 0`;
- if `fnc = 1` and `isOld0 = 0` (occupied-leaf non-inclusion):
  `key ≠ oldKey` and `root = smtRootFrom H2 keyBits siblings d (H1 oldKey oldValue)`. -/
def verifySpec (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ}
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (enabled root : F p) (siblings : Vector (F p) nLevels)
    (oldKey oldValue isOld0 key value fnc : F p) : Prop :=
  enabled = 1 →
    let d := smtInsLevel siblings
    let keyBits := smtKeyBits nLevels nBits hlev key
    siblings[nLevels - 1]'(by omega) = 0 ∧
    (fnc = 0 → isOld0 = 0 ∧
      root = smtRootFrom H2 keyBits siblings d (H1 key value)) ∧
    (fnc = 1 → isOld0 = 1 →
      root = smtRootFrom H2 keyBits siblings d 0) ∧
    (fnc = 1 → isOld0 = 0 →
      key ≠ oldKey ∧
      root = smtRootFrom H2 keyBits siblings d (H1 oldKey oldValue))

/-- High-level semantic Sparse Merkle Tree state-transition contract (`smtprocessor.circom`):
- `NOOP` `(0, 0)`: `newRoot = oldRoot`;
- `UPDATE` `(0, 1)`: `oldKey = newKey`, replaces `H1 oldKey oldValue` with `H1 newKey newValue` at depth `d`;
- `INSERT` `(1, 0)`: inserts `H1 newKey newValue` at empty depth `d` (`isOld0 = 1`), or pushes down
  `old1leaf` and `new1leaf` to their first diverging key bit `k ≥ d` (`isOld0 = 0`);
- `DELETE` `(1, 1)`: exact inverse of `INSERT` (swaps `oldRoot` and `newRoot`). -/
def processSpec (H1 H2 : F p → F p → F p) {nLevels nBits : ℕ}
    (hn2 : 2 ≤ nLevels) (hlev : nLevels ≤ nBits)
    (oldRoot : F p) (siblings : Vector (F p) nLevels)
    (oldKey oldValue isOld0 newKey newValue : F p)
    (fnc : Vector (F p) 2) (newRoot : F p) : Prop :=
  let d := smtInsLevel siblings
  let oldBits := smtKeyBits nLevels nBits hlev oldKey
  let newBits := smtKeyBits nLevels nBits hlev newKey
  let old1leaf := H1 oldKey oldValue
  let new1leaf := H1 newKey newValue
  (fnc[0] = 0 ∧ fnc[1] = 0 → newRoot = oldRoot) ∧
  (fnc[0] = 0 ∧ fnc[1] = 1 →
    siblings[nLevels - 1]'(by omega) = 0 ∧
    oldKey = newKey ∧
    oldRoot = smtRootFrom H2 newBits siblings d old1leaf ∧
    newRoot = smtRootFrom H2 newBits siblings d new1leaf) ∧
  (fnc[0] = 1 ∧ fnc[1] = 0 →
    siblings[nLevels - 1]'(by omega) = 0 ∧
    (isOld0 = 1 →
      oldRoot = smtRootFrom H2 newBits siblings d 0 ∧
      newRoot = smtRootFrom H2 newBits siblings d new1leaf) ∧
    (isOld0 = 0 →
      ∃ k, smtFirstDiffFrom oldBits newBits d = some k ∧
        oldRoot = smtRootFrom H2 newBits siblings d old1leaf ∧
        newRoot = smtRootFrom H2 newBits siblings d
          (smtPushDown H2 newBits d k old1leaf new1leaf))) ∧
  (fnc[0] = 1 ∧ fnc[1] = 1 →
    siblings[nLevels - 1]'(by omega) = 0 ∧
    (isOld0 = 1 →
      oldRoot = smtRootFrom H2 newBits siblings d new1leaf ∧
      newRoot = smtRootFrom H2 newBits siblings d 0) ∧
    (isOld0 = 0 →
      ∃ k, smtFirstDiffFrom oldBits newBits d = some k ∧
        oldRoot = smtRootFrom H2 newBits siblings d
          (smtPushDown H2 newBits d k old1leaf new1leaf) ∧
        newRoot = smtRootFrom H2 newBits siblings d old1leaf))

end Generic

/-! ### Unit tests on small prime field `F 101` -/

namespace Tests

private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def testH2 (a b : F 101) : F 101 := 3 * a + 7 * b + 1

#guard smtInsLevel (p := 101) #v[0, 0, 0, 0] == 0
#guard smtInsLevel (p := 101) #v[5, 0, 0, 0] == 1
#guard smtInsLevel (p := 101) #v[0, 9, 0, 0] == 2
#guard smtInsLevel (p := 101) #v[5, 0, 12, 0] == 3

#guard smtFirstDiffFrom (p := 101) #v[1, 0, 1, 0] #v[1, 0, 0, 1] 0 == some 2
#guard smtFirstDiffFrom (p := 101) #v[1, 0, 1, 0] #v[1, 0, 1, 0] 0 == none

-- Depth-2 upward hashing: at level 1 (bit = 1 -> right) hash(sib1, leaf), then at level 0 (bit = 0 -> left) hash(lvl1, sib0).
#guard smtRootFrom (p := 101) testH2 #v[0, 1, 0, 0] #v[10, 20, 0, 0] 2 42 ==
  testH2 (testH2 20 42) 10

-- Push-down from depth 1 to divergence depth 3 with newBits = [0, 1, 0, 1]:
-- level 3 (bit 1 -> new on right): testH2 oldLeaf newLeaf
-- level 2 (bit 0 -> child on left, sib 0): testH2 lvl3 0
-- level 1 (bit 1 -> child on right, sib 0): testH2 0 lvl2
#guard smtPushDown (p := 101) testH2 #v[0, 1, 0, 1] 1 3 5 9 ==
  testH2 0 (testH2 (testH2 5 9) 0)

end Tests

end Specs.SMT
