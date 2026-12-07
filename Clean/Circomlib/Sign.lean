module

public import Clean.Circuit
public import Clean.Utils.Bits
public import Clean.Circomlib.CompConstant

@[expose] public section

open Clean

/-
Original source code:
https://github.com/iden3/circomlib/blob/master/circuits/sign.circom

The original Sign circuit uses a specific constant for the BN128 curve.
We generalize this to work with any prime field by using (p-1)/2.
-/

namespace Circomlib

namespace Sign
/-
template Sign() {
    signal input in[254];
    signal output sign;

    component comp = CompConstant(10944121435919637611123202872628637544274182200208017171849102093287904247808);

    var i;

    for (i=0; i<254; i++) {
        comp.in[i] <== in[i];
    }

    sign <== comp.out;
}
-/

variable {p : ℕ} [Fact p.Prime]

/-- General `n`-bit `Sign` circuit checking whether the `n`-bit input exceeds `(p - 1) / 2`. -/
def mainN (n : ℕ) (hn : 0 < n) (hp_lt : p < 2^n)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs n))
    (input : Vector (Expression (F p)) n) :=
  CompConstant.circuitN n hn hp_sum ((p - 1) / 2) (by omega) input

def circuitN (n : ℕ) (hn : 0 < n) (hp_lt : p < 2^n)
    (hp_sum : p > 2 ^ CompConstant.sumBits (CompConstant.numPairs n)) :
    FormalCircuit (F p) (fields n) field where
  main := mainN n hn hp_lt hp_sum

  Assumptions input :=
    -- Input should be binary representation of a field element
    ∀ i (_ : i < n), IsBool input[i]

  Spec input output :=
    -- The output is 1 if the input (as a number) is greater than (p-1)/2
    -- This effectively checks if the field element is in the "upper half" of the field
    output = if Utils.Bits.fromBits (input.map ZMod.val) > (p - 1) / 2 then 1 else 0

  soundness := by
    circuit_proof_start [mainN, CompConstant.circuitN]
    exact h_holds h_assumptions

  completeness := by
    circuit_proof_start [mainN, CompConstant.circuitN]
    exact h_assumptions

/-- 254-bit `Sign` (BN254 / circomlib default). -/
def main [Fact (p < 2^254)] [Fact (p > 2^253)] (input : Vector (Expression (F p)) 254) :=
  mainN 254 (by decide) ‹Fact (p < 2^254)›.elim CompConstant.hp_sumBits_254 input

/-- 254-bit `Sign` formal circuit (BN254 / circomlib default). -/
def circuit [Fact (p < 2^254)] [Fact (p > 2^253)] : FormalCircuit (F p) (fields 254) field :=
  circuitN 254 (by decide) ‹Fact (p < 2^254)›.elim CompConstant.hp_sumBits_254

/-- 255-bit `Sign` formal circuit (BLS12-381). -/
def circuit255 [Fact (p < 2^255)] [Fact (p > 2^254)] : FormalCircuit (F p) (fields 255) field :=
  circuitN 255 (by decide) ‹Fact (p < 2^255)›.elim CompConstant.hp_sumBits_255

end Sign
end Circomlib
