module

public import Clean.Circuit
public import Clean.Utils.Bits
public import Clean.Circomlib.CompConstant

@[expose] public section

open Clean

/-
Original source code:
https://github.com/iden3/circomlib/blob/35e54ea21da3e8762557234298dbb553c175ea8d/circuits/aliascheck.circom
-/

namespace Circomlib
open Utils.Bits

namespace AliasCheck
/-
template AliasCheck() {

    signal input in[254];

    component  compConstant = CompConstant(-1);

    for (var i=0; i<254; i++) in[i] ==> compConstant.in[i];

    compConstant.out === 0;
}
-/

variable {p : ℕ} [Fact p.Prime]

/-- General `n`-bit `AliasCheck` circuit asserting that an `n`-bit representation
evaluates to a natural number strictly less than `p`. -/
def mainN (n : ℕ) (hn : 0 < n) (hp_lt : p < 2^n)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs n))
    (input : Vector (Expression (F p)) n) := do
  -- CompConstant(-1) means we're comparing against p-1 (since -1 ≡ p-1 mod p)
  let comp_out ← CompConstant.circuitN n hn hp_sum (p - 1) (by omega) input
  comp_out === 0

def circuitN (n : ℕ) (hn : 0 < n) (hp_lt : p < 2^n)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs n)) :
    FormalAssertion (F p) (fields n) where
  main := mainN n hn hp_lt hp_sum

  Assumptions input := ∀ i (_ : i < n), input[i] = 0 ∨ input[i] = 1

  Spec bits := fromBits (bits.map ZMod.val) < p

  soundness := by
    circuit_proof_start [mainN, CompConstant.circuitN]
    obtain ⟨ h_comp, h_eq ⟩ := h_holds
    simp_all only [implies_true, right_eq_ite_iff, zero_ne_one, imp_false, forall_const]
    have hp_pos : 0 < p := Nat.Prime.pos ‹Fact p.Prime›.elim
    omega

  completeness := by
    circuit_proof_start [mainN, CompConstant.circuitN]
    simp_all
    omega

/-- 254-bit `AliasCheck` (BN254 / circomlib default). -/
def main [Fact (p < 2^254)] [Fact (p > 2^253)] (input : Vector (Expression (F p)) 254) :=
  mainN 254 (by decide) ‹Fact (p < 2^254)›.elim CompConstant.hp_sumBits_254 input

/-- 254-bit `AliasCheck` formal assertion (BN254 / circomlib default). -/
def circuit [Fact (p < 2^254)] [Fact (p > 2^253)] : FormalAssertion (F p) (fields 254) :=
  circuitN 254 (by decide) ‹Fact (p < 2^254)›.elim CompConstant.hp_sumBits_254

/-- 255-bit `AliasCheck` formal assertion (BLS12-381). -/
def circuit255 [Fact (p < 2^255)] [Fact (p > 2^254)] : FormalAssertion (F p) (fields 255) :=
  circuitN 255 (by decide) ‹Fact (p < 2^255)›.elim CompConstant.hp_sumBits_255

end AliasCheck

end Circomlib
