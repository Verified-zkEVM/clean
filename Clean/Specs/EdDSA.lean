module

public import Clean.Utils.Field
public import Clean.Utils.Bits
public import Clean.Specs.TwistedEdwards
meta import Clean.Specs.TwistedEdwards

@[expose] public section

/-!
# EdDSA Signature Verification Specifications

Pure mathematical specifications for `iden3/circomlib` EdDSA signature verifiers over Twisted
Edwards curves (`eddsaposeidon.circom`, `eddsamimc.circom`, `eddsamimcsponge.circom`, and
`eddsa.circom`):

- `verifyEquation`: cofactor-cleared Twisted Edwards verification equation
  `[8] A ≠ edId ∧ [s] base8 = R8 + [h] ([8] A)`.
- `verifyFieldSpec`: semantic contract for field-hash EdDSA verifiers (`EdDSAPoseidonVerifier`,
  `EdDSAMiMCVerifier`, `EdDSAMiMCSpongeVerifier`), parameterized by the 5-input field hash `H`
  and `gateChecks` (`true` for Poseidon, `false` for MiMC/MiMCSponge).
- `concatHashInput`: canonical `(512 + n)`-bit challenge input `R8 ++ A ++ msg`.
- `verifyBitsSpec`: semantic contract for bit-encoded EdDSA verification (`EdDSAVerifier`),
  parameterized by point bit-encoding `encodePt` and bit-vector-to-point hash `H`.
-/

namespace Specs.EdDSA

open Utils.Bits
open Specs.TwistedEdwards

section Generic

variable {p : ℕ} [Fact p.Prime]

/-- Core cofactor-cleared EdDSA verification equation on a Twisted Edwards curve `c`:
`[8] A ≠ edId` and `[s] base8 = R8 + [h] ([8] A)`. -/
def verifyEquation (c : CurveParams (F p)) (base8 A R8 : F p × F p) (s h : ℕ) : Prop :=
  c.edSMul A 8 ≠ edId ∧
  c.edSMul base8 s = c.edAdd R8 (c.edSMul (c.edSMul A 8) h)

instance (c : CurveParams (F p)) (base8 A R8 : F p × F p) (s h : ℕ) :
    Decidable (verifyEquation c base8 A R8 s h) := by
  unfold verifyEquation; infer_instance

/-- Pure specification of field-hash EdDSA signature verification (`eddsaposeidon.circom`,
`eddsamimc.circom`, `eddsamimcsponge.circom`):
- `S.val < 2 ^ nS` always holds (scalar bit-decomposition range check);
- when `gateChecks = true` (Poseidon), `S.val < subgroupOrder` and the cofactor-cleared
  verification equation `[8] A ≠ edId ∧ [S] base8 = R8 + [H(R8, A, M)] ([8] A)` are gated by
  `enabled = 1`;
- when `gateChecks = false` (MiMC / MiMCSponge), `S.val < subgroupOrder` and `[8] A ≠ edId`
  hold unconditionally, while the curve equation is gated by `enabled = 1`. -/
def verifyFieldSpec (c : CurveParams (F p)) (base8 : F p × F p)
    (nS subgroupOrder : ℕ) (H : Vector (F p) 5 → F p) (gateChecks : Bool)
    (enabled : F p) (A R8 : F p × F p) (S M : F p) : Prop :=
  let h := H #v[R8.1, R8.2, A.1, A.2, M]
  S.val < 2 ^ nS ∧
  if gateChecks then
    enabled = 1 →
      S.val < subgroupOrder ∧
      verifyEquation c base8 A R8 S.val h.val
  else
    S.val < subgroupOrder ∧
    c.edSMul A 8 ≠ edId ∧
    (enabled = 1 →
      c.edSMul base8 S.val = c.edAdd R8 (c.edSMul (c.edSMul A 8) h.val))

instance (c : CurveParams (F p)) (base8 : F p × F p)
    (nS subgroupOrder : ℕ) (H : Vector (F p) 5 → F p) (gateChecks : Bool)
    (enabled : F p) (A R8 : F p × F p) (S M : F p) :
    Decidable (verifyFieldSpec c base8 nS subgroupOrder H gateChecks enabled A R8 S M) := by
  unfold verifyFieldSpec; infer_instance

/-- Concatenate `R8 (256 bits) ++ A (256 bits) ++ msg (n bits)` into a `(512 + n)`-bit vector
for bit-encoded EdDSA challenge hashing (`eddsa.circom`). -/
def concatHashInput (n : ℕ) {α : Type} (R8 A : Vector α 256) (msg : Vector α n) :
    Vector α (512 + n) :=
  Vector.ofFn fun (i : Fin (512 + n)) =>
    if h1 : i.val < 256 then R8[i.val]'h1
    else if h2 : i.val < 512 then A[i.val - 256]'(by omega)
    else msg[i.val - 512]'(by omega)

/-- Pure specification of bit-encoded EdDSA signature verification (`eddsa.circom`),
parameterized by a 256-bit point encoding `encodePt` and bit-vector-to-point hash `H`
(instantiated with `pointToBits` and `pedersenHash` in `EdDSAVerifier`). -/
def verifyBitsSpec (c : CurveParams (F p)) (base8 : F p × F p) (n subgroupOrder : ℕ)
    (encodePt : F p × F p → Vector (F p) 256)
    (H : Vector (F p) (512 + n) → F p × F p)
    (msg : Vector (F p) n) (A R8 S : Vector (F p) 256) : Prop :=
  let sVal := fromBits (S.map ZMod.val)
  let hBits := encodePt (H (concatHashInput n R8 A msg))
  let hVal := fromBits (hBits.map ZMod.val)
  sVal < subgroupOrder ∧
  ∃ ptA ptR8 : F p × F p,
    c.onCurve ptA ∧ A = encodePt ptA ∧
    c.onCurve ptR8 ∧ R8 = encodePt ptR8 ∧
    verifyEquation c base8 ptA ptR8 sVal hVal

end Generic

/-! ### Unit tests on BN254 BabyJubjub -/

namespace Tests

private def testHash (_ : Vector (F pBN254) 5) : F pBN254 := 3

private def testA : F pBN254 × F pBN254 := babyJubjub.toCurveParams.edSMul babyJubjubBase8 7

private def testR8 : F pBN254 × F pBN254 := babyJubjub.toCurveParams.edSMul babyJubjubBase8 5

-- Valid signature: sk = 7, r = 5, h = 3, S = 5 + 3 * (8 * 7) = 173.
#guard decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash true 1 testA testR8 173 0)
#guard decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash false 1 testA testR8 173 0)

-- Tampered S fails when enabled = 1, passes when enabled = 0.
#guard !decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash true 1 testA testR8 174 0)
#guard decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash true 0 testA testR8 174 0)
#guard decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash false 0 testA testR8 174 0)

-- Weak public key A = edId: rejected when enabled = 1 (and unconditionally when gateChecks = false).
#guard !decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash true 1 edId testR8 5 0)
#guard decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash true 0 edId testR8 5 0)
#guard !decide (verifyFieldSpec babyJubjub.toCurveParams babyJubjubBase8 253 babyJubjubSubgroupOrder
  testHash false 0 edId testR8 5 0)

-- Concatenation layout R8 ++ A ++ msg.
#guard
  let r8 : Vector ℕ 256 := Vector.ofFn fun i => i.val
  let a : Vector ℕ 256 := Vector.ofFn fun i => 1000 + i.val
  let m : Vector ℕ 4 := #v[9000, 9001, 9002, 9003]
  let cat := concatHashInput 4 r8 a m
  cat[0] == 0 && cat[255] == 255 && cat[256] == 1000 && cat[511] == 1255 &&
    cat[512] == 9000 && cat[515] == 9003

end Tests

end Specs.EdDSA
