module

public import Clean.Utils.Field
public import Clean.Utils.PairingPrimes
public import CompElliptic.CoordinateSystem
public import CompElliptic.ScalarMul
public import CompElliptic.Fields.Residue
public import CompElliptic.Fields.Jubjub
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

@[expose] public section

/-!
# Twisted Edwards & Montgomery Elliptic Curve Specifications

Computable Twisted Edwards curve specifications built on `CompElliptic` in the same layered
style as `CompElliptic.CurveForms.ShortWeierstrass`:

1. **Raw computable kernel** on `F × F`: `CurveParams`, `CompleteCurveParams`, `onCurve`, `edId`,
   `edNeg`, `edAdd`, `edDbl`, `edSMul`, and the birational equivalence with Montgomery curves
   `B * v² = u³ + A * u² + u` (`A = 2(a + d)/(a - d)`, `B = 4/(a - d)`).
2. **Transport foundation**: injective group-law embedding `CompleteCurveParams.toWeierstrass`
   into Mathlib's `WeierstrassCurve.Affine.Point`.
3. **Rich bundled group & coordinate system**: `TEPoint c` (the Twisted Edwards counterpart to
   `CompElliptic.CurveForms.ShortWeierstrass.SWPoint`) with computable `AddCommGroup` powered by
   `CompElliptic.binNsmul` (`O(log n)` scalar multiplication), `DecidableEq`, `Fintype`, and
   `affineCoordinateSystem c : CompElliptic.CoordinateSystem (F × F)`.
4. **Concrete complete curves**:
   - **BN254 BabyJubjub** (`a = 168700`, `d = 168696`, matching `iden3/circomlib`)
   - **BLS12-381 Jubjub** (`a = -1`, `d = -10240/10241`, Zcash Sapling / ZIP 216, reusing
     `CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_CARD` and `JUBJUB_SCALAR_is_prime`)
-/

namespace Specs.TwistedEdwards

/-- Parameters `(a, d)` of a Twisted Edwards curve `a x² + y² = 1 + d x² y²` over `F`. -/
structure CurveParams (F : Type) where
  a : F
  d : F

/-- Complete Twisted Edwards curve parameters over a field `F` of characteristic ≠ 2:
`a` is a nonzero square and `d` is a non-square (Bernstein–Birkner–Joye–Lange–Peters 2008),
which guarantees the Twisted Edwards addition law has no exceptional points. -/
structure CompleteCurveParams (F : Type) [Field F] extends CurveParams F where
  ha : a ≠ 0
  hd : d ≠ 0
  had : a ≠ d
  h2 : (2 : F) ≠ 0
  a_square : IsSquare a
  d_nonsquare : ¬ IsSquare d

section CurveAlgebra

variable {F : Type} [Field F]

/-- Curve membership predicate `a * x² + y² = 1 + d * x² * y²`. -/
def CurveParams.onCurve (c : CurveParams F) (P : F × F) : Prop :=
  c.a * P.1 ^ 2 + P.2 ^ 2 = 1 + c.d * P.1 ^ 2 * P.2 ^ 2

/-- Identity element `(0, 1)` on any Twisted Edwards curve. -/
def edId : F × F := (0, 1)

/-- Point negation `-(x, y) = (-x, y)` on a Twisted Edwards curve. -/
def edNeg (P : F × F) : F × F := (-P.1, P.2)

/-- Twisted Edwards unified addition formula. -/
def CurveParams.edAdd (c : CurveParams F) (P Q : F × F) : F × F :=
  let dx := c.d * P.1 * Q.1 * P.2 * Q.2
  ((P.1 * Q.2 + P.2 * Q.1) / (1 + dx), (P.2 * Q.2 - c.a * P.1 * Q.1) / (1 - dx))

/-- Twisted Edwards point doubling (via unified addition `P + P`). -/
def CurveParams.edDbl (c : CurveParams F) (P : F × F) : F × F :=
  c.edAdd P P

/-- Scalar multiplication `[n] P` on a Twisted Edwards curve by repeated addition. -/
def CurveParams.edSMul (c : CurveParams F) (P : F × F) : ℕ → F × F
  | 0 => edId
  | n + 1 => c.edAdd (c.edSMul P n) P

/-- Montgomery curve coefficient `A = 2(a + d) / (a - d)`. -/
def CurveParams.montA (c : CurveParams F) : F :=
  2 * (c.a + c.d) / (c.a - c.d)

/-- Montgomery curve coefficient `B = 4 / (a - d)`. -/
def CurveParams.montB (c : CurveParams F) : F :=
  4 / (c.a - c.d)

/-- Montgomery curve membership predicate `B * v² = u³ + A * u² + u`. -/
def CurveParams.onMontgomery (c : CurveParams F) (P : F × F) : Prop :=
  c.montB * P.2 ^ 2 = P.1 ^ 3 + c.montA * P.1 ^ 2 + P.1

/-- Birational map from Twisted Edwards `(x, y)` to Montgomery `(u, v)`:
`u = (1 + y) / (1 - y)`, `v = u / x = (1 + y) / ((1 - y) * x)`. -/
def edwards2Montgomery (P : F × F) : F × F :=
  let u := (1 + P.2) / (1 - P.2)
  (u, u / P.1)

/-- Inverse birational map from Montgomery `(u, v)` to Twisted Edwards `(x, y)`:
`x = u / v`, `y = (u - 1) / (u + 1)`. -/
def montgomery2Edwards (P : F × F) : F × F :=
  (P.1 / P.2, (P.1 - 1) / (P.1 + 1))

/-- Montgomery affine chord addition formula (for `P.1 ≠ Q.1`). -/
def CurveParams.montAdd (c : CurveParams F) (P Q : F × F) : F × F :=
  let lam := (Q.2 - P.2) / (Q.1 - P.1)
  let u3 := c.montB * lam ^ 2 - c.montA - P.1 - Q.1
  (u3, lam * (P.1 - u3) - P.2)

/-- Montgomery affine tangent doubling formula (for `2 * B * P.2 ≠ 0`). -/
def CurveParams.montDouble (c : CurveParams F) (P : F × F) : F × F :=
  let lam := (3 * P.1 ^ 2 + 2 * c.montA * P.1 + 1) / (2 * c.montB * P.2)
  let u3 := c.montB * lam ^ 2 - c.montA - 2 * P.1
  (u3, lam * (P.1 - u3) - P.2)

lemma CurveParams.edId_onCurve (c : CurveParams F) : c.onCurve edId := by
  simp [onCurve, edId]

lemma CurveParams.edNeg_onCurve (c : CurveParams F) {P : F × F} (hP : c.onCurve P) :
    c.onCurve (edNeg P) := by
  simp [onCurve, edNeg] at hP ⊢
  exact hP

lemma CurveParams.edAdd_comm (c : CurveParams F) (P Q : F × F) :
    c.edAdd P Q = c.edAdd Q P := by
  simp only [edAdd, Prod.mk.injEq]
  constructor <;> congr 1 <;> ring

lemma CurveParams.edAdd_id_left (c : CurveParams F) (P : F × F) :
    c.edAdd edId P = P := by
  simp [edAdd, edId]

lemma CurveParams.edAdd_id_right (c : CurveParams F) (P : F × F) :
    c.edAdd P edId = P := by
  rw [edAdd_comm, edAdd_id_left]

lemma CurveParams.edAdd_neg_right (c : CurveParams F) {P : F × F} (hP : c.onCurve P)
    (hden : 1 + c.d * P.1 ^ 2 * P.2 ^ 2 ≠ 0) :
    c.edAdd P (edNeg P) = edId := by
  simp only [edAdd, edNeg, edId, Prod.mk.injEq]
  have h1 : P.1 * P.2 + P.2 * -P.1 = 0 := by ring
  have h2 : 1 - c.d * P.1 * -P.1 * P.2 * P.2 = 1 + c.d * P.1 ^ 2 * P.2 ^ 2 := by ring
  have h3 : P.2 * P.2 - c.a * P.1 * -P.1 = c.a * P.1 ^ 2 + P.2 ^ 2 := by ring
  rw [h1, zero_div, h2, h3, hP, div_self hden]
  exact ⟨rfl, rfl⟩

lemma CurveParams.edAdd_neg_left (c : CurveParams F) {P : F × F} (hP : c.onCurve P)
    (hden : 1 + c.d * P.1 ^ 2 * P.2 ^ 2 ≠ 0) :
    c.edAdd (edNeg P) P = edId := by
  rw [edAdd_comm]
  exact c.edAdd_neg_right hP hden

private lemma edAdd_onCurve_poly {a d x1 y1 x2 y2 : F}
    (hP : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (hQ : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 =
    (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by
  grind

/-- On any Twisted Edwards curve, `edAdd P Q` lies on the curve whenever its denominators
`1 ± d x₁ x₂ y₁ y₂` are nonzero. -/
lemma CurveParams.edAdd_onCurve (c : CurveParams F) {P Q : F × F}
    (hP : c.onCurve P) (hQ : c.onCurve Q)
    (hp : 1 + c.d * P.1 * Q.1 * P.2 * Q.2 ≠ 0)
    (hm : 1 - c.d * P.1 * Q.1 * P.2 * Q.2 ≠ 0) :
    c.onCurve (c.edAdd P Q) := by
  rcases P with ⟨x1, y1⟩
  rcases Q with ⟨x2, y2⟩
  simp only [onCurve, edAdd] at *
  set t := c.d * x1 * x2 * y1 * y2
  have h1p : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h1m : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 hm
  rw [div_pow, div_pow]
  have hmul : (c.a * ((x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2) +
      (y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2) * ((1 + t) ^ 2 * (1 - t) ^ 2) =
      (1 + c.d * ((x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2) *
        ((y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2)) * ((1 + t) ^ 2 * (1 - t) ^ 2) := by
    have h1 : (x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2 * (1 + t) ^ 2 = (x1 * y2 + y1 * x2) ^ 2 :=
      div_mul_cancel₀ _ h1p
    have h2 : (y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2 * (1 - t) ^ 2 = (y1 * y2 - c.a * x1 * x2) ^ 2 :=
      div_mul_cancel₀ _ h1m
    calc (c.a * ((x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2) +
            (y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2) * ((1 + t) ^ 2 * (1 - t) ^ 2)
        = c.a * ((x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2 * (1 + t) ^ 2) * (1 - t) ^ 2 +
            ((y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2 * (1 - t) ^ 2) * (1 + t) ^ 2 := by ring
      _ = c.a * (x1 * y2 + y1 * x2) ^ 2 * (1 - t) ^ 2 +
            (y1 * y2 - c.a * x1 * x2) ^ 2 * (1 + t) ^ 2 := by rw [h1, h2]
      _ = (1 + t) ^ 2 * (1 - t) ^ 2 +
            c.d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - c.a * x1 * x2) ^ 2 :=
          edAdd_onCurve_poly hP hQ
      _ = (1 + t) ^ 2 * (1 - t) ^ 2 +
            c.d * ((x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2 * (1 + t) ^ 2) *
              ((y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2 * (1 - t) ^ 2) := by rw [h1, h2]
      _ = (1 + c.d * ((x1 * y2 + y1 * x2) ^ 2 / (1 + t) ^ 2) *
            ((y1 * y2 - c.a * x1 * x2) ^ 2 / (1 - t) ^ 2)) * ((1 + t) ^ 2 * (1 - t) ^ 2) := by ring
  exact mul_right_cancel₀ (mul_ne_zero h1p h1m) hmul

/-- **Completeness of Twisted Edwards addition** (Bernstein–Birkner–Joye–Lange–Peters 2008):
when `a` is a square and `d` is a non-square (and `char F ≠ 2`), for any two curve points
`P, Q`, the product `d * P.1 * Q.1 * P.2 * Q.2` is never `1` or `-1`. -/
theorem CompleteCurveParams.edAdd_denoms_ne_zero (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) :
    1 + c.d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 ∧ 1 - c.d * P.1 * Q.1 * P.2 * Q.2 ≠ 0 := by
  rcases P with ⟨x1, y1⟩
  rcases Q with ⟨x2, y2⟩
  simp only [CurveParams.onCurve] at *
  suffices hε : ∀ ε : F, ε ^ 2 = 1 → c.d * x1 * x2 * y1 * y2 ≠ ε by
    refine ⟨?_, ?_⟩
    · intro h
      exact hε (-1) (by ring) (by linear_combination h)
    · intro h
      exact hε 1 (by ring) (by linear_combination -h)
  intro ε hε hprod
  have hx1 : x1 ≠ 0 := by
    rintro rfl; simp only [mul_zero, zero_mul] at hprod; rw [← hprod] at hε; norm_num at hε
  have hy1 : y1 ≠ 0 := by
    rintro rfl; simp only [mul_zero, zero_mul] at hprod; rw [← hprod] at hε; norm_num at hε
  have hy2 : y2 ≠ 0 := by
    rintro rfl; simp only [mul_zero] at hprod; rw [← hprod] at hε; norm_num at hε
  obtain ⟨s, hs⟩ := c.a_square
  have hs2 : s ^ 2 = c.a := by rw [sq, ← hs]
  have hkey : s ^ 2 * x1 ^ 2 + y1 ^ 2 = c.d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) := by
    calc s ^ 2 * x1 ^ 2 + y1 ^ 2
        = c.a * x1 ^ 2 + y1 ^ 2 := by rw [hs2]
      _ = 1 + c.d * x1 ^ 2 * y1 ^ 2 := hP
      _ = (c.d * x1 * x2 * y1 * y2) ^ 2 + c.d * x1 ^ 2 * y1 ^ 2 := by rw [hprod, hε]
      _ = c.d * x1 ^ 2 * y1 ^ 2 * (1 + c.d * x2 ^ 2 * y2 ^ 2) := by ring
      _ = c.d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) := by rw [← hQ, hs2]
  have hplus : (s * x1 + ε * y1) ^ 2 = c.d * (x1 * y1 * (s * x2 + y2)) ^ 2 := by
    have hε1 : ε ^ 2 * y1 ^ 2 = y1 ^ 2 := by rw [hε, one_mul]
    have hcross : 2 * s * x1 * y1 * ε = 2 * s * c.d * x1 ^ 2 * y1 ^ 2 * x2 * y2 := by
      rw [← hprod]; ring
    calc (s * x1 + ε * y1) ^ 2
        = s ^ 2 * x1 ^ 2 + ε ^ 2 * y1 ^ 2 + 2 * s * x1 * y1 * ε := by ring
      _ = s ^ 2 * x1 ^ 2 + y1 ^ 2 + 2 * s * c.d * x1 ^ 2 * y1 ^ 2 * x2 * y2 := by rw [hε1, hcross]
      _ = c.d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) + 2 * s * c.d * x1 ^ 2 * y1 ^ 2 * x2 * y2 := by
          rw [hkey]
      _ = c.d * (x1 * y1 * (s * x2 + y2)) ^ 2 := by ring
  have hminus : (s * x1 - ε * y1) ^ 2 = c.d * (x1 * y1 * (s * x2 - y2)) ^ 2 := by
    have hε1 : ε ^ 2 * y1 ^ 2 = y1 ^ 2 := by rw [hε, one_mul]
    have hcross : 2 * s * x1 * y1 * ε = 2 * s * c.d * x1 ^ 2 * y1 ^ 2 * x2 * y2 := by
      rw [← hprod]; ring
    calc (s * x1 - ε * y1) ^ 2
        = s ^ 2 * x1 ^ 2 + ε ^ 2 * y1 ^ 2 - 2 * s * x1 * y1 * ε := by ring
      _ = s ^ 2 * x1 ^ 2 + y1 ^ 2 - 2 * s * c.d * x1 ^ 2 * y1 ^ 2 * x2 * y2 := by rw [hε1, hcross]
      _ = c.d * x1 ^ 2 * y1 ^ 2 * (s ^ 2 * x2 ^ 2 + y2 ^ 2) - 2 * s * c.d * x1 ^ 2 * y1 ^ 2 * x2 * y2 := by
          rw [hkey]
      _ = c.d * (x1 * y1 * (s * x2 - y2)) ^ 2 := by ring
  by_cases hsum : s * x2 + y2 = 0
  · have hdiff : s * x2 - y2 ≠ 0 := by
      intro hd
      have : 2 * y2 = 0 := by linear_combination hsum - hd
      exact mul_ne_zero c.h2 hy2 this
    have hden : x1 * y1 * (s * x2 - y2) ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hy1) hdiff
    apply c.d_nonsquare
    refine ⟨(s * x1 - ε * y1) / (x1 * y1 * (s * x2 - y2)), ?_⟩
    rw [← sq, div_pow, hminus, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]
  · have hden : x1 * y1 * (s * x2 + y2) ≠ 0 := mul_ne_zero (mul_ne_zero hx1 hy1) hsum
    apply c.d_nonsquare
    refine ⟨(s * x1 + ε * y1) / (x1 * y1 * (s * x2 + y2)), ?_⟩
    rw [← sq, div_pow, hplus, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]

lemma CompleteCurveParams.edAdd_onCurve (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) :
    c.onCurve (c.edAdd P Q) :=
  let ⟨hp, hm⟩ := c.edAdd_denoms_ne_zero hP hQ
  c.toCurveParams.edAdd_onCurve hP hQ hp hm

lemma CompleteCurveParams.edSMul_onCurve (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (n : ℕ) :
    c.onCurve (c.edSMul P n) := by
  induction n with
  | zero => exact c.edId_onCurve
  | succ n ih => exact c.edAdd_onCurve ih hP

/-! ### Birational Equivalence with Montgomery Curves -/

lemma CurveParams.edwards2Montgomery_onMontgomery (c : CurveParams F) (had : c.a ≠ c.d)
    {P : F × F} (hP : c.onCurve P) (hx : P.1 ≠ 0) (hy : 1 - P.2 ≠ 0) :
    c.onMontgomery (edwards2Montgomery P) := by
  rcases P with ⟨x, y⟩
  simp only [onCurve, onMontgomery, edwards2Montgomery, montA, montB] at *
  have hsub : c.a - c.d ≠ 0 := sub_ne_zero.mpr had
  field_simp [hx, hy, hsub]
  grind

lemma CurveParams.montgomery2Edwards_onCurve (c : CurveParams F) (had : c.a ≠ c.d)
    {P : F × F} (hP : c.onMontgomery P) (hv : P.2 ≠ 0) (hu : P.1 + 1 ≠ 0) :
    c.onCurve (montgomery2Edwards P) := by
  rcases P with ⟨u, v⟩
  simp only [onCurve, onMontgomery, montgomery2Edwards, montA, montB] at *
  have hsub : c.a - c.d ≠ 0 := sub_ne_zero.mpr had
  field_simp [hv, hu, hsub] at hP ⊢
  grind

lemma montgomery2Edwards_edwards2Montgomery {P : F × F}
    (hx : P.1 ≠ 0) (hy1 : 1 - P.2 ≠ 0) (hy2 : 1 + P.2 ≠ 0) (h2 : (2 : F) ≠ 0) :
    montgomery2Edwards (edwards2Montgomery P) = P := by
  rcases P with ⟨x, y⟩
  simp only [montgomery2Edwards, edwards2Montgomery, Prod.mk.injEq] at *
  have hu1 : (1 + y) / (1 - y) + 1 ≠ 0 := by
    have : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by field_simp [hy1]; ring
    rw [this]; exact div_ne_zero h2 hy1
  constructor
  · field_simp [hx, hy1, hy2]
  · field_simp [hy1, hu1, h2]
    rw [show 1 + y - (1 - y) = 2 * y by ring, show 1 + y + (1 - y) = 2 by ring,
      mul_div_cancel_left₀ _ h2]

lemma edwards2Montgomery_montgomery2Edwards {P : F × F}
    (hu0 : P.1 ≠ 0) (hu1 : P.1 + 1 ≠ 0) (hv : P.2 ≠ 0) (h2 : (2 : F) ≠ 0) :
    edwards2Montgomery (montgomery2Edwards P) = P := by
  rcases P with ⟨u, v⟩
  simp only [edwards2Montgomery, montgomery2Edwards, Prod.mk.injEq] at *
  have h1my : 1 - (u - 1) / (u + 1) ≠ 0 := by
    have : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by field_simp [hu1]; ring
    rw [this]; exact div_ne_zero h2 hu1
  constructor
  · field_simp [hu1, h1my, h2]
    rw [show u + 1 + (u - 1) = 2 * u by ring, show u + 1 - (u - 1) = 2 by ring,
      mul_div_cancel_left₀ _ h2]
  · field_simp [hu0, hu1, hv, h1my, h2]
    rw [show u + 1 + (u - 1) = 2 * u by ring, show u + 1 - (u - 1) = 2 by ring,
      mul_div_cancel_left₀ _ h2]

private lemma montAdd_u_poly {A B u1 v1 u2 v2 : F}
    (h1 : B * v1 ^ 2 = u1 ^ 3 + A * u1 ^ 2 + u1)
    (h2 : B * v2 ^ 2 = u2 ^ 3 + A * u2 ^ 2 + u2) :
    let num := B * (v2 - v1) ^ 2 - (A + u1 + u2) * (u2 - u1) ^ 2
    let den := (u2 - u1) ^ 2
    (num - den) * (B * (u1 + 1) * (u2 + 1) * v1 * v2 - (A - 2) * u1 * u2 * (u1 - 1) * (u2 - 1)) =
    (num + den) * (B * (u1 - 1) * (u2 - 1) * v1 * v2 - (A + 2) * u1 * u2 * (u1 + 1) * (u2 + 1)) := by
  dsimp only
  grind

private lemma montAdd_v_poly {A B u1 v1 u2 v2 : F}
    (h1 : B * v1 ^ 2 = u1 ^ 3 + A * u1 ^ 2 + u1)
    (h2 : B * v2 ^ 2 = u2 ^ 3 + A * u2 ^ 2 + u2) :
    let u3num := B * (v2 - v1) ^ 2 - (A + u1 + u2) * (u2 - u1) ^ 2
    let u3den := (u2 - u1) ^ 2
    let v3num := (v2 - v1) * (u1 * u3den - u3num) - v1 * (u2 - u1) * u3den
    u3num * (u2 - u1) * (B * (u1 + 1) * (u2 + 1) * v1 * v2 + (A - 2) * u1 * u2 * (u1 - 1) * (u2 - 1)) =
    v3num * (B * (u1 * (u2 - 1) * (u1 + 1) * v2 + u2 * (u1 - 1) * (u2 + 1) * v1)) := by
  dsimp only
  grind

/-- Compatibility of `montgomery2Edwards` with Montgomery addition: on valid curve points,
`montgomery2Edwards (montAdd P Q) = edAdd (montgomery2Edwards P) (montgomery2Edwards Q)`. -/
theorem CurveParams.montgomery2Edwards_montAdd (c : CurveParams F) (had : c.a ≠ c.d) (h2 : (2 : F) ≠ 0)
    {P Q : F × F} (hP : c.onMontgomery P) (hQ : c.onMontgomery Q)
    (hv1 : P.2 ≠ 0) (hu1 : P.1 + 1 ≠ 0) (hv2 : Q.2 ≠ 0) (hu2 : Q.1 + 1 ≠ 0)
    (hdu : Q.1 - P.1 ≠ 0)
    (hp : 1 + c.d * (montgomery2Edwards P).1 * (montgomery2Edwards Q).1 *
      (montgomery2Edwards P).2 * (montgomery2Edwards Q).2 ≠ 0)
    (hm : 1 - c.d * (montgomery2Edwards P).1 * (montgomery2Edwards Q).1 *
      (montgomery2Edwards P).2 * (montgomery2Edwards Q).2 ≠ 0)
    (hv3 : (c.montAdd P Q).2 ≠ 0) (hu3 : (c.montAdd P Q).1 + 1 ≠ 0) :
    montgomery2Edwards (c.montAdd P Q) = c.edAdd (montgomery2Edwards P) (montgomery2Edwards Q) := by
  rcases P with ⟨u1, v1⟩
  rcases Q with ⟨u2, v2⟩
  simp only [onMontgomery, montAdd, montgomery2Edwards, edAdd] at *
  have hsub : c.a - c.d ≠ 0 := sub_ne_zero.mpr had
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hB : c.montB ≠ 0 := div_ne_zero h4 hsub
  have ha_eq : c.a = (c.montA + 2) / c.montB := by
    simp only [montA, montB]; field_simp [hsub, h4]; ring
  have hd_eq : c.d = (c.montA - 2) / c.montB := by
    simp only [montA, montB]; field_simp [hsub, h4]; ring
  set A := c.montA
  set B := c.montB
  have h1 := hP
  have h2' := hQ
  have hpolyU := montAdd_u_poly h1 h2'
  have hpolyV := montAdd_v_poly h1 h2'
  dsimp only at hpolyU hpolyV
  have h_u3 : B * ((v2 - v1) / (u2 - u1)) ^ 2 - A - u1 - u2 =
      (B * (v2 - v1) ^ 2 - (A + u1 + u2) * (u2 - u1) ^ 2) / (u2 - u1) ^ 2 := by
    field_simp [hdu]; ring
  have h_v3 : (v2 - v1) / (u2 - u1) * (u1 - (B * ((v2 - v1) / (u2 - u1)) ^ 2 - A - u1 - u2)) - v1 =
      ((v2 - v1) * (u1 * (u2 - u1) ^ 2 - (B * (v2 - v1) ^ 2 - (A + u1 + u2) * (u2 - u1) ^ 2)) -
        v1 * (u2 - u1) * (u2 - u1) ^ 2) / (u2 - u1) ^ 3 := by
    rw [h_u3]; field_simp [hdu]
  apply Prod.ext
  · rw [div_eq_div_iff hv3 hp, h_v3, h_u3, hd_eq]
    field_simp [hv1, hv2, hu1, hu2, hdu, hB]
    linear_combination hpolyV
  · rw [div_eq_div_iff hu3 hm, h_u3, ha_eq, hd_eq]
    field_simp [hv1, hv2, hu1, hu2, hdu, hB]
    linear_combination hpolyU

private lemma montDouble_u_poly {A B u v : F}
    (h1 : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    let num := B * (3 * u ^ 2 + 2 * A * u + 1) ^ 2 - (A + 2 * u) * (2 * B * v) ^ 2
    let den := (2 * B * v) ^ 2
    (num - den) * (B * (u + 1) ^ 2 * v ^ 2 - (A - 2) * u ^ 2 * (u - 1) ^ 2) =
    (num + den) * (B * (u - 1) ^ 2 * v ^ 2 - (A + 2) * u ^ 2 * (u + 1) ^ 2) := by
  dsimp only
  grind

private lemma montDouble_v_poly {A B u v : F}
    (h1 : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    let u3num := B * (3 * u ^ 2 + 2 * A * u + 1) ^ 2 - (A + 2 * u) * (2 * B * v) ^ 2
    let u3den := (2 * B * v) ^ 2
    let v3num := (3 * u ^ 2 + 2 * A * u + 1) * (u * u3den - u3num) - v * (2 * B * v) * u3den
    u3num * (2 * B * v) * (B * (u + 1) ^ 2 * v ^ 2 + (A - 2) * u ^ 2 * (u - 1) ^ 2) =
    v3num * (B * (2 * u * (u - 1) * (u + 1) * v)) := by
  dsimp only
  grind

/-- Compatibility of `montgomery2Edwards` with Montgomery doubling: on valid curve points,
`montgomery2Edwards (montDouble P) = edDbl (montgomery2Edwards P)`. -/
theorem CurveParams.montgomery2Edwards_montDouble (c : CurveParams F) (had : c.a ≠ c.d) (h2 : (2 : F) ≠ 0)
    {P : F × F} (hP : c.onMontgomery P)
    (hv : P.2 ≠ 0) (hu : P.1 + 1 ≠ 0)
    (hp : 1 + c.d * (montgomery2Edwards P).1 * (montgomery2Edwards P).1 *
      (montgomery2Edwards P).2 * (montgomery2Edwards P).2 ≠ 0)
    (hm : 1 - c.d * (montgomery2Edwards P).1 * (montgomery2Edwards P).1 *
      (montgomery2Edwards P).2 * (montgomery2Edwards P).2 ≠ 0)
    (hv3 : (c.montDouble P).2 ≠ 0) (hu3 : (c.montDouble P).1 + 1 ≠ 0) :
    montgomery2Edwards (c.montDouble P) = c.edDbl (montgomery2Edwards P) := by
  rcases P with ⟨u, v⟩
  simp only [onMontgomery, montDouble, montgomery2Edwards, edDbl, edAdd] at *
  have hsub : c.a - c.d ≠ 0 := sub_ne_zero.mpr had
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hB : c.montB ≠ 0 := div_ne_zero h4 hsub
  have hden : 2 * c.montB * v ≠ 0 := mul_ne_zero (mul_ne_zero h2 hB) hv
  have ha_eq : c.a = (c.montA + 2) / c.montB := by
    simp only [montA, montB]; field_simp [hsub, h4]; ring
  have hd_eq : c.d = (c.montA - 2) / c.montB := by
    simp only [montA, montB]; field_simp [hsub, h4]; ring
  set A := c.montA
  set B := c.montB
  have hpolyU := montDouble_u_poly hP
  have hpolyV := montDouble_v_poly hP
  dsimp only at hpolyU hpolyV
  have h_u3 : B * ((3 * u ^ 2 + 2 * A * u + 1) / (2 * B * v)) ^ 2 - A - 2 * u =
      (B * (3 * u ^ 2 + 2 * A * u + 1) ^ 2 - (A + 2 * u) * (2 * B * v) ^ 2) / (2 * B * v) ^ 2 := by
    field_simp [hden]; ring
  have h_v3 : (3 * u ^ 2 + 2 * A * u + 1) / (2 * B * v) *
      (u - (B * ((3 * u ^ 2 + 2 * A * u + 1) / (2 * B * v)) ^ 2 - A - 2 * u)) - v =
      ((3 * u ^ 2 + 2 * A * u + 1) *
        (u * (2 * B * v) ^ 2 - (B * (3 * u ^ 2 + 2 * A * u + 1) ^ 2 - (A + 2 * u) * (2 * B * v) ^ 2)) -
        v * (2 * B * v) * (2 * B * v) ^ 2) / (2 * B * v) ^ 3 := by
    rw [h_u3]; field_simp [hden]
  apply Prod.ext
  · rw [div_eq_div_iff hv3 hp, h_v3, h_u3, hd_eq]
    field_simp [hv, hu, hden, hB]
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hB) hv) (by linear_combination hpolyV)
  · rw [div_eq_div_iff hu3 hm, h_u3, ha_eq, hd_eq]
    field_simp [hv, hu, hden, hB]
    exact mul_left_cancel₀ hB (by linear_combination hpolyU)

/-! ### Group Law and Scalar Multiplication for Complete Twisted Edwards Curves -/

section GroupLaw

open WeierstrassCurve Affine

private def CompleteCurveParams.weierstrassCurve (c : CompleteCurveParams F) :
    WeierstrassCurve.Affine F where
  a₁ := 0
  a₂ := c.montA / c.montB
  a₃ := 0
  a₄ := 1 / c.montB ^ 2
  a₆ := 0

lemma CompleteCurveParams.montB_ne_zero (c : CompleteCurveParams F) :
    c.montB ≠ 0 := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero c.h2 c.h2
  exact div_ne_zero h4 (sub_ne_zero.mpr c.had)

private lemma CompleteCurveParams.weierstrass_eq_iff (c : CompleteCurveParams F) (u v : F) :
    c.weierstrassCurve.Equation (u / c.montB) (v / c.montB) ↔ c.onMontgomery (u, v) := by
  have hB := c.montB_ne_zero
  simp only [WeierstrassCurve.Affine.equation_iff, CompleteCurveParams.weierstrassCurve,
    CurveParams.onMontgomery]
  constructor <;> intro h
  · field_simp [hB] at h
    linear_combination h
  · field_simp [hB]
    linear_combination h

private lemma CompleteCurveParams.weierstrass_zero_nonsingular (c : CompleteCurveParams F) :
    c.weierstrassCurve.Nonsingular 0 0 := by
  have hB := c.montB_ne_zero
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
  simp only [CompleteCurveParams.weierstrassCurve]
  refine ⟨by ring, Or.inl ?_⟩
  simp only [ne_eq, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  exact Ne.symm (div_ne_zero one_ne_zero (pow_ne_zero 2 hB))

private lemma CompleteCurveParams.weierstrass_nonsingular_of_onMontgomery
    (c : CompleteCurveParams F) {u v : F} (h : c.onMontgomery (u, v)) (hv : v ≠ 0) :
    c.weierstrassCurve.Nonsingular (u / c.montB) (v / c.montB) := by
  have hB := c.montB_ne_zero
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(c.weierstrass_eq_iff u v).mpr h, Or.inr ?_⟩
  simp only [CompleteCurveParams.weierstrassCurve, zero_mul, sub_zero]
  intro heq
  exact mul_ne_zero c.h2 (div_ne_zero hv hB) (by linear_combination heq)

lemma CompleteCurveParams.mont_u_add_one_ne_zero (c : CompleteCurveParams F)
    {u v : F} (h : c.onMontgomery (u, v)) : u + 1 ≠ 0 := by
  intro hu
  have hu' : u = -1 := eq_neg_of_add_eq_zero_left hu
  rw [CurveParams.onMontgomery, hu'] at h
  have hB := c.montB_ne_zero
  have hd : c.montA - 2 = c.montB * c.d := by
    have hsub : c.a - c.d ≠ 0 := sub_ne_zero.mpr c.had
    simp only [CurveParams.montA, CurveParams.montB]
    field_simp [hsub]; ring
  have hv2 : c.montB * v ^ 2 = c.montB * c.d := by
    calc c.montB * v ^ 2 = (-1) ^ 3 + c.montA * (-1) ^ 2 + (-1) := h
      _ = c.montA - 2 := by ring
      _ = c.montB * c.d := hd
  have hv2' : v ^ 2 = c.d := mul_left_cancel₀ hB hv2
  exact c.d_nonsquare ⟨v, by rw [← sq, hv2']⟩

lemma CompleteCurveParams.mont_v_eq_zero_iff (c : CompleteCurveParams F)
    {u v : F} (h : c.onMontgomery (u, v)) : v = 0 ↔ u = 0 := by
  constructor
  · intro hv
    rw [CurveParams.onMontgomery, hv] at h
    have hmul : u * (u ^ 2 + c.montA * u + 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp hmul with rfl | hquad
    · rfl
    · exfalso
      obtain ⟨s, hs⟩ := c.a_square
      have hsub : c.a - c.d ≠ 0 := sub_ne_zero.mpr c.had
      have hsq : (2 * u + c.montA) ^ 2 = ((4 * s) / (c.a - c.d)) ^ 2 * c.d := by
        have h1 : (2 * u + c.montA) ^ 2 = c.montA ^ 2 - 4 := by
          linear_combination 4 * hquad
        rw [h1, CurveParams.montA]
        field_simp [hsub]
        have hs2 : s ^ 2 = c.a := by rw [sq, ← hs]
        linear_combination -16 * c.d * hs2
      have h4s : 4 * s / (c.a - c.d) ≠ 0 := by
        have h4 : (4 : F) ≠ 0 := by
          rw [show (4 : F) = 2 * 2 by norm_num]
          exact mul_ne_zero c.h2 c.h2
        have hs0 : s ≠ 0 := by
          rintro rfl; simp at hs; exact c.ha hs
        exact div_ne_zero (mul_ne_zero h4 hs0) hsub
      apply c.d_nonsquare
      refine ⟨(2 * u + c.montA) / (4 * s / (c.a - c.d)), ?_⟩
      rw [← sq, div_pow, hsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 h4s)]
  · rintro rfl
    rw [CurveParams.onMontgomery] at h
    have hB := c.montB_ne_zero
    have hv2 : v ^ 2 = 0 := mul_left_cancel₀ hB (by linear_combination h)
    exact sq_eq_zero_iff.mp hv2

lemma CompleteCurveParams.x_eq_zero_iff (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) : P.1 = 0 ↔ P.2 = 1 ∨ P.2 = -1 := by
  rcases P with ⟨x, y⟩
  simp only [CurveParams.onCurve] at hP ⊢
  constructor
  · rintro rfl
    have hy2 : (y - 1) * (y + 1) = 0 := by linear_combination hP
    rcases mul_eq_zero.mp hy2 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl)
    · have hx2 : (c.a - c.d) * x ^ 2 = 0 := by linear_combination hP
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx2).resolve_left (sub_ne_zero.mpr c.had))
    · have hx2 : (c.a - c.d) * x ^ 2 = 0 := by linear_combination hP
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx2).resolve_left (sub_ne_zero.mpr c.had))

private noncomputable def CompleteCurveParams.toWeierstrass [DecidableEq F]
    (c : CompleteCurveParams F) (P : F × F) (hP : c.onCurve P) :
    c.weierstrassCurve.Point :=
  if hx : P.1 = 0 then
    if P.2 = 1 then 0 else Point.some 0 0 c.weierstrass_zero_nonsingular
  else
    let hy1 : 1 - P.2 ≠ 0 := fun h => hx ((c.x_eq_zero_iff hP).mpr (Or.inl (sub_eq_zero.mp h).symm))
    let hy2 : 1 + P.2 ≠ 0 := fun h => hx ((c.x_eq_zero_iff hP).mpr (Or.inr (eq_neg_of_add_eq_zero_right h)))
    let M := edwards2Montgomery P
    let hM : c.onMontgomery M := c.edwards2Montgomery_onMontgomery c.had hP hx hy1
    let hv : M.2 ≠ 0 := div_ne_zero (div_ne_zero hy2 hy1) hx
    Point.some (M.1 / c.montB) (M.2 / c.montB) (c.weierstrass_nonsingular_of_onMontgomery hM hv)

private lemma CompleteCurveParams.toWeierstrass_id [DecidableEq F] (c : CompleteCurveParams F)
    (h : c.onCurve (0, 1)) :
    c.toWeierstrass (0, 1) h = 0 := by
  simp [toWeierstrass]

private lemma CompleteCurveParams.toWeierstrass_neg_one [DecidableEq F] (c : CompleteCurveParams F)
    (h : c.onCurve (0, -1)) :
    c.toWeierstrass (0, -1) h = Point.some 0 0 c.weierstrass_zero_nonsingular := by
  have hne : (-1 : F) ≠ 1 := by
    intro heq; exact c.h2 (by linear_combination -heq)
  simp [toWeierstrass, hne]

private lemma CompleteCurveParams.toWeierstrass_ne_zero [DecidableEq F] (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (hx : P.1 ≠ 0) :
    ∃ hns, c.toWeierstrass P hP =
      Point.some ((edwards2Montgomery P).1 / c.montB) ((edwards2Montgomery P).2 / c.montB) hns := by
  have hy1 : 1 - P.2 ≠ 0 := fun h => hx ((c.x_eq_zero_iff hP).mpr (Or.inl (sub_eq_zero.mp h).symm))
  have hy2 : 1 + P.2 ≠ 0 := fun h => hx ((c.x_eq_zero_iff hP).mpr (Or.inr (eq_neg_of_add_eq_zero_right h)))
  have hM : c.onMontgomery (edwards2Montgomery P) := c.edwards2Montgomery_onMontgomery c.had hP hx hy1
  have hv : (edwards2Montgomery P).2 ≠ 0 := div_ne_zero (div_ne_zero hy2 hy1) hx
  refine ⟨c.weierstrass_nonsingular_of_onMontgomery hM hv, ?_⟩
  simp only [toWeierstrass, hx, ↓reduceDIte]

private lemma CompleteCurveParams.toWeierstrass_injective [DecidableEq F] (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q)
    (h : c.toWeierstrass P hP = c.toWeierstrass Q hQ) : P = Q := by
  have hB := c.montB_ne_zero
  by_cases hxP : P.1 = 0 <;> by_cases hxQ : Q.1 = 0
  · rcases (c.x_eq_zero_iff hP).mp hxP with hyP | hyP <;>
      rcases (c.x_eq_zero_iff hQ).mp hxQ with hyQ | hyQ
    · exact Prod.ext (hxP.trans hxQ.symm) (hyP.trans hyQ.symm)
    · have hne : (-1 : F) ≠ 1 := fun h1 => c.h2 (by linear_combination -h1)
      simp [toWeierstrass, hxP, hxQ, hyP, hyQ, hne] at h
    · have hne : (-1 : F) ≠ 1 := fun h1 => c.h2 (by linear_combination -h1)
      simp [toWeierstrass, hxP, hxQ, hyP, hyQ, hne] at h
    · exact Prod.ext (hxP.trans hxQ.symm) (hyP.trans hyQ.symm)
  · rcases (c.x_eq_zero_iff hP).mp hxP with hyP | hyP
    · simp [toWeierstrass, hxP, hxQ, hyP] at h
    · have hne : (-1 : F) ≠ 1 := fun h1 => c.h2 (by linear_combination -h1)
      simp only [toWeierstrass, hxP, hxQ, hyP, hne, ↓reduceDIte, ↓reduceIte, Point.some.injEq] at h
      have hu0 : (edwards2Montgomery Q).1 = 0 := (div_eq_zero_iff.mp h.1.symm).resolve_right hB
      have hy1 : 1 - Q.2 ≠ 0 := fun h1 => hxQ ((c.x_eq_zero_iff hQ).mpr (Or.inl (sub_eq_zero.mp h1).symm))
      have hy2 : 1 + Q.2 ≠ 0 := fun h1 => hxQ ((c.x_eq_zero_iff hQ).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
      exact absurd hu0 (div_ne_zero hy2 hy1)
  · rcases (c.x_eq_zero_iff hQ).mp hxQ with hyQ | hyQ
    · simp [toWeierstrass, hxP, hxQ, hyQ] at h
    · have hne : (-1 : F) ≠ 1 := fun h1 => c.h2 (by linear_combination -h1)
      simp only [toWeierstrass, hxP, hxQ, hyQ, hne, ↓reduceDIte, ↓reduceIte, Point.some.injEq] at h
      have hu0 : (edwards2Montgomery P).1 = 0 := (div_eq_zero_iff.mp h.1).resolve_right hB
      have hy1 : 1 - P.2 ≠ 0 := fun h1 => hxP ((c.x_eq_zero_iff hP).mpr (Or.inl (sub_eq_zero.mp h1).symm))
      have hy2 : 1 + P.2 ≠ 0 := fun h1 => hxP ((c.x_eq_zero_iff hP).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
      exact absurd hu0 (div_ne_zero hy2 hy1)
  · simp only [toWeierstrass, hxP, hxQ, ↓reduceDIte, Point.some.injEq] at h
    have hM : edwards2Montgomery P = edwards2Montgomery Q :=
      Prod.ext ((div_left_inj' hB).mp h.1) ((div_left_inj' hB).mp h.2)
    have hyP1 : 1 - P.2 ≠ 0 := fun h1 => hxP ((c.x_eq_zero_iff hP).mpr (Or.inl (sub_eq_zero.mp h1).symm))
    have hyP2 : 1 + P.2 ≠ 0 := fun h1 => hxP ((c.x_eq_zero_iff hP).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
    have hyQ1 : 1 - Q.2 ≠ 0 := fun h1 => hxQ ((c.x_eq_zero_iff hQ).mpr (Or.inl (sub_eq_zero.mp h1).symm))
    have hyQ2 : 1 + Q.2 ≠ 0 := fun h1 => hxQ ((c.x_eq_zero_iff hQ).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
    rw [← montgomery2Edwards_edwards2Montgomery hxP hyP1 hyP2 c.h2,
      ← montgomery2Edwards_edwards2Montgomery hxQ hyQ1 hyQ2 c.h2, hM]

private lemma CompleteCurveParams.edAdd_zero_neg_one (c : CompleteCurveParams F) (P : F × F) :
    c.edAdd (0, -1) P = (-P.1, -P.2) := by
  rcases P with ⟨x, y⟩
  simp only [CurveParams.edAdd, mul_zero, zero_mul, add_zero, sub_zero, zero_add, div_one]
  exact Prod.ext (by ring) (by ring)

private lemma CompleteCurveParams.toWeierstrass_neg [DecidableEq F] (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) :
    c.toWeierstrass (edNeg P) (c.edNeg_onCurve hP) = -c.toWeierstrass P hP := by
  by_cases hx : P.1 = 0
  · rcases (c.x_eq_zero_iff hP).mp hx with hy | hy
    · have hEq : P = (0, 1) := Prod.ext hx hy
      subst hEq; simp [edNeg, toWeierstrass]
    · have hEq : P = (0, -1) := Prod.ext hx hy
      subst hEq
      have hne : (-1 : F) ≠ 1 := fun h1 => c.h2 (by linear_combination -h1)
      simp only [edNeg, neg_zero, toWeierstrass, ↓reduceDIte, hne, ↓reduceIte]
      rw [Point.neg_some, Point.some.injEq]
      simp [WeierstrassCurve.Affine.negY, weierstrassCurve]
  · have hnx : (edNeg P).1 ≠ 0 := neg_ne_zero.mpr hx
    obtain ⟨_, hL⟩ := c.toWeierstrass_ne_zero (c.edNeg_onCurve hP) hnx
    obtain ⟨_, hR⟩ := c.toWeierstrass_ne_zero hP hx
    rw [hL, hR, Point.neg_some, Point.some.injEq]
    simp only [WeierstrassCurve.Affine.negY, weierstrassCurve, zero_mul, sub_zero]
    rcases P with ⟨x, y⟩
    simp only [edNeg, edwards2Montgomery, true_and]
    ring

private lemma CompleteCurveParams.toWeierstrass_edAdd_zero_neg_one [DecidableEq F]
    (c : CompleteCurveParams F) {P : F × F} (hP : c.onCurve P) (h0 : c.onCurve (0, -1)) :
    c.toWeierstrass (c.edAdd (0, -1) P) (c.edAdd_onCurve h0 hP) =
      Point.some 0 0 c.weierstrass_zero_nonsingular + c.toWeierstrass P hP := by
  have hB := c.montB_ne_zero
  by_cases hx : P.1 = 0
  · rcases (c.x_eq_zero_iff hP).mp hx with hy | hy
    · have hEq : P = (0, 1) := Prod.ext hx hy
      subst hEq
      have hne : (-1 : F) ≠ 1 := fun h1 => c.h2 (by linear_combination -h1)
      simp [CurveParams.edAdd, toWeierstrass, hne]
    · have hEq : P = (0, -1) := Prod.ext hx hy
      subst hEq
      rw [c.toWeierstrass_neg_one hP, Point.add_of_Y_eq rfl (by simp [weierstrassCurve])]
      simp [CurveParams.edAdd, toWeierstrass]
  · rcases P with ⟨x, y⟩
    simp only at hx
    have hy1 : 1 - y ≠ 0 := fun h1 => hx ((c.x_eq_zero_iff hP).mpr (Or.inl (sub_eq_zero.mp h1).symm))
    have hy2 : 1 + y ≠ 0 := fun h1 => hx ((c.x_eq_zero_iff hP).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
    have hnx : (c.edAdd (0, -1) (x, y)).1 ≠ 0 := by
      rw [c.edAdd_zero_neg_one]; exact neg_ne_zero.mpr hx
    obtain ⟨hnsL, hL⟩ := c.toWeierstrass_ne_zero (c.edAdd_onCurve h0 hP) hnx
    obtain ⟨hnsR, hR⟩ := c.toWeierstrass_ne_zero hP hx
    rw [hL, hR]
    set u := (edwards2Montgomery (x, y)).1
    set v := (edwards2Montgomery (x, y)).2
    have hu0 : u ≠ 0 := div_ne_zero hy2 hy1
    have hM : c.onMontgomery (u, v) := c.edwards2Montgomery_onMontgomery c.had hP hx hy1
    have hxy : ¬((0 : F) = u / c.montB ∧ (0 : F) = c.weierstrassCurve.negY (u / c.montB) (v / c.montB)) := by
      intro ⟨h0u, _⟩
      exact div_ne_zero hu0 hB h0u.symm
    rw [Point.add_some hxy, Point.some.injEq]
    have hsl : c.weierstrassCurve.slope 0 (u / c.montB) 0 (v / c.montB) = v / u := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne (Ne.symm (div_ne_zero hu0 hB))]
      field_simp [hB, hu0]; ring
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, weierstrassCurve,
      zero_mul, add_zero, sub_zero]
    rw [c.edAdd_zero_neg_one]
    have hu_def : u = (1 + y) / (1 - y) := rfl
    have hv_def : v = u / x := rfl
    have hu_eq : (edwards2Montgomery (-x, -y)).1 = 1 / u := by
      simp only [edwards2Montgomery, hu_def]
      field_simp [hy1, hy2]; ring
    have hv_eq : (edwards2Montgomery (-x, -y)).2 = -v / u ^ 2 := by
      simp only [edwards2Montgomery]
      rw [show (1 + -y) / (1 - -y) = 1 / u by simp only [hu_def]; field_simp [hy1, hy2]; ring]
      rw [hv_def]
      field_simp [hx, hu0]
    rw [hu_eq, hv_eq]
    rw [CurveParams.onMontgomery] at hM
    constructor
    · field_simp [hB, hu0]
      linear_combination -hM
    · field_simp [hB, hu0]
      linear_combination v * hM

private lemma CompleteCurveParams.toWeierstrass_edAdd [DecidableEq F] (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) :
    c.toWeierstrass (c.edAdd P Q) (c.edAdd_onCurve hP hQ) =
      c.toWeierstrass P hP + c.toWeierstrass Q hQ := by
  have hB := c.montB_ne_zero
  by_cases hxP : P.1 = 0
  · rcases (c.x_eq_zero_iff hP).mp hxP with hyP | hyP
    · have hEq : P = (0, 1) := Prod.ext hxP hyP
      subst hEq
      have h1 : c.edAdd (0, 1) Q = Q := c.edAdd_id_left Q
      rw [c.toWeierstrass_id hP, zero_add]
      simp only [h1]
    · have hEq : P = (0, -1) := Prod.ext hxP hyP
      subst hEq
      rw [c.toWeierstrass_neg_one hP]
      exact c.toWeierstrass_edAdd_zero_neg_one hQ hP
  · by_cases hxQ : Q.1 = 0
    · rcases (c.x_eq_zero_iff hQ).mp hxQ with hyQ | hyQ
      · have hEq : Q = (0, 1) := Prod.ext hxQ hyQ
        subst hEq
        have h1 : c.edAdd P (0, 1) = P := c.edAdd_id_right P
        rw [c.toWeierstrass_id hQ, add_zero]
        simp only [h1]
      · have hEq : Q = (0, -1) := Prod.ext hxQ hyQ
        subst hEq
        have hcomm : c.edAdd P (0, -1) = c.edAdd (0, -1) P := c.edAdd_comm P (0, -1)
        rw [c.toWeierstrass_neg_one hQ, add_comm]
        simp only [hcomm]
        exact c.toWeierstrass_edAdd_zero_neg_one hP hQ
    · have hyP1 : 1 - P.2 ≠ 0 := fun h1 => hxP ((c.x_eq_zero_iff hP).mpr (Or.inl (sub_eq_zero.mp h1).symm))
      have hyP2 : 1 + P.2 ≠ 0 := fun h1 => hxP ((c.x_eq_zero_iff hP).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
      have hyQ1 : 1 - Q.2 ≠ 0 := fun h1 => hxQ ((c.x_eq_zero_iff hQ).mpr (Or.inl (sub_eq_zero.mp h1).symm))
      have hyQ2 : 1 + Q.2 ≠ 0 := fun h1 => hxQ ((c.x_eq_zero_iff hQ).mpr (Or.inr (eq_neg_of_add_eq_zero_right h1)))
      set M1 := edwards2Montgomery P
      set M2 := edwards2Montgomery Q
      have hM1 : c.onMontgomery M1 := c.edwards2Montgomery_onMontgomery c.had hP hxP hyP1
      have hM2 : c.onMontgomery M2 := c.edwards2Montgomery_onMontgomery c.had hQ hxQ hyQ1
      have hu1_0 : M1.1 ≠ 0 := div_ne_zero hyP2 hyP1
      have hv1_0 : M1.2 ≠ 0 := div_ne_zero hu1_0 hxP
      have hu1_1 : M1.1 + 1 ≠ 0 := c.mont_u_add_one_ne_zero hM1
      have hu2_0 : M2.1 ≠ 0 := div_ne_zero hyQ2 hyQ1
      have hv2_0 : M2.2 ≠ 0 := div_ne_zero hu2_0 hxQ
      have hu2_1 : M2.1 + 1 ≠ 0 := c.mont_u_add_one_ne_zero hM2
      obtain ⟨hns1, hW1⟩ := c.toWeierstrass_ne_zero hP hxP
      obtain ⟨hns2, hW2⟩ := c.toWeierstrass_ne_zero hQ hxQ
      rw [hW1, hW2]
      by_cases hneg : M1.1 / c.montB = M2.1 / c.montB ∧
          M1.2 / c.montB = c.weierstrassCurve.negY (M2.1 / c.montB) (M2.2 / c.montB)
      · rw [Point.add_of_Y_eq hneg.1 hneg.2]
        have hW_neg : c.toWeierstrass Q hQ = c.toWeierstrass (edNeg P) (c.edNeg_onCurve hP) := by
          rw [c.toWeierstrass_neg hP, hW1, hW2, Point.neg_some, Point.some.injEq]
          simp only [WeierstrassCurve.Affine.negY, weierstrassCurve, zero_mul, sub_zero] at hneg ⊢
          exact ⟨hneg.1.symm, by linear_combination hneg.2⟩
        have hQ_eq : Q = edNeg P := c.toWeierstrass_injective hQ (c.edNeg_onCurve hP) hW_neg
        subst hQ_eq
        have hsum : c.edAdd P (edNeg P) = (0, 1) := by
          let ⟨_, hm⟩ := c.edAdd_denoms_ne_zero hP (c.edNeg_onCurve hP)
          exact c.edAdd_neg_right hP (by convert hm using 1; simp [edNeg]; ring)
        simp only [hsum, toWeierstrass_id]
      · rw [Point.add_some hneg]
        set X3 := c.weierstrassCurve.addX (M1.1 / c.montB) (M2.1 / c.montB)
          (c.weierstrassCurve.slope (M1.1 / c.montB) (M2.1 / c.montB) (M1.2 / c.montB) (M2.2 / c.montB))
        set Y3 := c.weierstrassCurve.addY (M1.1 / c.montB) (M2.1 / c.montB) (M1.2 / c.montB)
          (c.weierstrassCurve.slope (M1.1 / c.montB) (M2.1 / c.montB) (M1.2 / c.montB) (M2.2 / c.montB))
        have hns3 := WeierstrassCurve.Affine.nonsingular_add hns1 hns2 hneg
        have hM3 : c.onMontgomery (X3 * c.montB, Y3 * c.montB) := by
          rw [← c.weierstrass_eq_iff, mul_div_cancel_right₀ _ hB, mul_div_cancel_right₀ _ hB]
          exact hns3.1
        by_cases hY3 : Y3 * c.montB = 0
        · have hX3 : X3 * c.montB = 0 := (c.mont_v_eq_zero_iff hM3).mp hY3
          have hX3_0 : X3 = 0 := (mul_eq_zero.mp hX3).resolve_right hB
          have hY3_0 : Y3 = 0 := (mul_eq_zero.mp hY3).resolve_right hB
          have h0 : c.onCurve (0, -1) := by
            simp only [CurveParams.onCurve]; ring
          have hWsum : c.toWeierstrass P hP + c.toWeierstrass Q hQ =
              Point.some 0 0 c.weierstrass_zero_nonsingular := by
            rw [hW1, hW2, Point.add_some hneg, Point.some.injEq]
            exact ⟨hX3_0, hY3_0⟩
          have hQ_w : c.toWeierstrass Q hQ =
              c.toWeierstrass (c.edAdd (0, -1) (edNeg P)) (c.edAdd_onCurve h0 (c.edNeg_onCurve hP)) := by
            rw [c.toWeierstrass_edAdd_zero_neg_one (c.edNeg_onCurve hP) h0,
              c.toWeierstrass_neg hP, ← hWsum]
            abel
          have hQ_eq : Q = c.edAdd (0, -1) (edNeg P) :=
            c.toWeierstrass_injective hQ (c.edAdd_onCurve h0 (c.edNeg_onCurve hP)) hQ_w
          have hPQ_eq : c.edAdd P Q = (0, -1) := by
            rw [hQ_eq, c.edAdd_zero_neg_one]
            rcases P with ⟨x, y⟩
            simp only [edNeg, CurveParams.edAdd]
            have hQn : c.onCurve (x, -y) := by
              have := c.edAdd_onCurve h0 (c.edNeg_onCurve hP)
              simp only [c.edAdd_zero_neg_one, edNeg, neg_neg] at this
              exact this
            let ⟨_, hm⟩ := c.edAdd_denoms_ne_zero hP hQn
            have hcurve : c.a * x ^ 2 + y ^ 2 = 1 + c.d * x ^ 2 * y ^ 2 := hP
            apply Prod.ext
            · rw [div_eq_zero_iff]; left; ring
            · simp only [neg_neg] at hm ⊢
              rw [div_eq_iff hm]; linear_combination -hcurve
          have hRHS : Point.some X3 Y3 hns3 = Point.some 0 0 c.weierstrass_zero_nonsingular := by
            simp only [Point.some.injEq]; exact ⟨hX3_0, hY3_0⟩
          rw [hRHS]
          simp only [hPQ_eq, c.toWeierstrass_neg_one h0]
        · have hU3_1 : X3 * c.montB + 1 ≠ 0 := c.mont_u_add_one_ne_zero hM3
          have hU3_0 : X3 * c.montB ≠ 0 := fun h => hY3 ((c.mont_v_eq_zero_iff hM3).mpr h)
          have hM_ed : montgomery2Edwards (X3 * c.montB, Y3 * c.montB) = c.edAdd P Q := by
            by_cases huEq : M1.1 = M2.1
            · have hvEq : M1.2 = M2.2 := by
                have hsq : c.montB * M1.2 ^ 2 = c.montB * M2.2 ^ 2 := by
                  rw [hM1, hM2, huEq]
                have hdiff : (M1.2 - M2.2) * (M1.2 + M2.2) = 0 := by
                  have := mul_left_cancel₀ hB hsq
                  linear_combination this
                rcases mul_eq_zero.mp hdiff with h1 | h2
                · exact sub_eq_zero.mp h1
                · exfalso; apply hneg
                  simp only [WeierstrassCurve.Affine.negY, weierstrassCurve, zero_mul, sub_zero]
                  exact ⟨congrArg (· / c.montB) huEq, by
                    rw [show M1.2 = -M2.2 by linear_combination h2, neg_div]⟩
              have hPQ_eq : P = Q := by
                have hMeq : M1 = M2 := Prod.ext huEq hvEq
                rw [← montgomery2Edwards_edwards2Montgomery hxP hyP1 hyP2 c.h2,
                  ← montgomery2Edwards_edwards2Montgomery hxQ hyQ1 hyQ2 c.h2]
                exact congrArg montgomery2Edwards hMeq
              subst hPQ_eq
              have hsl : c.weierstrassCurve.slope (M1.1 / c.montB) (M1.1 / c.montB)
                  (M1.2 / c.montB) (M1.2 / c.montB) =
                  (3 * M1.1 ^ 2 + 2 * c.montA * M1.1 + 1) / (2 * c.montB * M1.2) := by
                rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by
                  simp only [WeierstrassCurve.Affine.negY, weierstrassCurve, zero_mul, sub_zero]
                  intro heq
                  exact mul_ne_zero c.h2 (div_ne_zero hv1_0 hB) (by linear_combination heq))]
                simp only [WeierstrassCurve.Affine.negY, weierstrassCurve, zero_mul, sub_zero]
                rw [sub_neg_eq_add, ← two_mul, div_eq_div_iff (mul_ne_zero c.h2 (div_ne_zero hv1_0 hB))
                  (mul_ne_zero (mul_ne_zero c.h2 hB) hv1_0)]
                field_simp [hB]
              have hX3_eq : X3 * c.montB = (c.montDouble M1).1 := by
                simp only [X3, WeierstrassCurve.Affine.addX]
                rw [hsl]
                simp only [weierstrassCurve, CurveParams.montDouble, zero_mul, add_zero]
                field_simp [hB]; ring
              have hY3_eq : Y3 * c.montB = (c.montDouble M1).2 := by
                simp only [Y3, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                  WeierstrassCurve.Affine.negY]
                rw [hsl]
                simp only [WeierstrassCurve.Affine.addX, weierstrassCurve, CurveParams.montDouble,
                  zero_mul, add_zero, sub_zero]
                field_simp [hB]; ring
              have hMeq : (X3 * c.montB, Y3 * c.montB) = c.montDouble M1 :=
                Prod.ext hX3_eq hY3_eq
              rw [hMeq]
              have hP_eq : montgomery2Edwards M1 = P :=
                montgomery2Edwards_edwards2Montgomery hxP hyP1 hyP2 c.h2
              let ⟨hp, hm⟩ := c.edAdd_denoms_ne_zero hP hP
              rw [← hP_eq] at hp hm
              have := c.montgomery2Edwards_montDouble c.had c.h2 hM1 hv1_0 hu1_1 hp hm
                (by rw [← hY3_eq]; exact hY3) (by rw [← hX3_eq]; exact hU3_1)
              rw [this, hP_eq, CurveParams.edDbl]
            · have hdu : M2.1 - M1.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm huEq)
              have hsl : c.weierstrassCurve.slope (M1.1 / c.montB) (M2.1 / c.montB)
                  (M1.2 / c.montB) (M2.2 / c.montB) = (M2.2 - M1.2) / (M2.1 - M1.1) := by
                rw [WeierstrassCurve.Affine.slope_of_X_ne (fun h => huEq ((div_left_inj' hB).mp h))]
                have hdu' : M1.1 - M2.1 ≠ 0 := sub_ne_zero.mpr huEq
                field_simp [hB, hdu, hdu']; ring
              have hX3_eq : X3 * c.montB = (c.montAdd M1 M2).1 := by
                simp only [X3, WeierstrassCurve.Affine.addX]
                rw [hsl]
                simp only [weierstrassCurve, CurveParams.montAdd, zero_mul, add_zero]
                field_simp [hB]
              have hY3_eq : Y3 * c.montB = (c.montAdd M1 M2).2 := by
                simp only [Y3, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
                  WeierstrassCurve.Affine.negY]
                rw [hsl]
                simp only [WeierstrassCurve.Affine.addX, weierstrassCurve, CurveParams.montAdd,
                  zero_mul, add_zero, sub_zero]
                field_simp [hB]; ring
              have hMeq : (X3 * c.montB, Y3 * c.montB) = c.montAdd M1 M2 :=
                Prod.ext hX3_eq hY3_eq
              rw [hMeq]
              have hP_eq : montgomery2Edwards M1 = P :=
                montgomery2Edwards_edwards2Montgomery hxP hyP1 hyP2 c.h2
              have hQ_eq : montgomery2Edwards M2 = Q :=
                montgomery2Edwards_edwards2Montgomery hxQ hyQ1 hyQ2 c.h2
              let ⟨hp, hm⟩ := c.edAdd_denoms_ne_zero hP hQ
              rw [← hP_eq, ← hQ_eq] at hp hm
              have := c.montgomery2Edwards_montAdd c.had c.h2 hM1 hM2 hv1_0 hu1_1 hv2_0 hu2_1 hdu
                hp hm (by rw [← hY3_eq]; exact hY3) (by rw [← hX3_eq]; exact hU3_1)
              rw [this, hP_eq, hQ_eq]
          have hx3_ne : (c.edAdd P Q).1 ≠ 0 := by
            rw [← hM_ed, montgomery2Edwards]
            exact div_ne_zero hU3_0 hY3
          obtain ⟨_, hWL⟩ := c.toWeierstrass_ne_zero (c.edAdd_onCurve hP hQ) hx3_ne
          rw [hWL, Point.some.injEq]
          have hE2M : edwards2Montgomery (c.edAdd P Q) = (X3 * c.montB, Y3 * c.montB) := by
            rw [← hM_ed]
            exact edwards2Montgomery_montgomery2Edwards hU3_0 hU3_1 hY3 c.h2
          rw [hE2M, mul_div_cancel_right₀ _ hB, mul_div_cancel_right₀ _ hB]
          exact ⟨rfl, rfl⟩

/-- Associativity of Twisted Edwards point addition on any complete curve (`a` square, `d` non-square). -/
theorem CompleteCurveParams.edAdd_assoc (c : CompleteCurveParams F)
    {P Q R : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) (hR : c.onCurve R) :
    c.edAdd (c.edAdd P Q) R = c.edAdd P (c.edAdd Q R) := by
  classical
  apply c.toWeierstrass_injective
    (c.edAdd_onCurve (c.edAdd_onCurve hP hQ) hR)
    (c.edAdd_onCurve hP (c.edAdd_onCurve hQ hR))
  rw [c.toWeierstrass_edAdd (c.edAdd_onCurve hP hQ) hR, c.toWeierstrass_edAdd hP hQ,
    c.toWeierstrass_edAdd hP (c.edAdd_onCurve hQ hR), c.toWeierstrass_edAdd hQ hR, add_assoc]

lemma CompleteCurveParams.edAdd_neg_right' (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) :
    c.edAdd P (edNeg P) = edId := by
  let ⟨_, hm⟩ := c.edAdd_denoms_ne_zero hP (c.edNeg_onCurve hP)
  exact c.edAdd_neg_right hP (by convert hm using 1; simp [edNeg]; ring)

lemma CompleteCurveParams.edAdd_neg_left' (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) :
    c.edAdd (edNeg P) P = edId := by
  rw [c.edAdd_comm]
  exact c.edAdd_neg_right' hP

lemma CompleteCurveParams.edAdd_edNeg_cancel_right (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) :
    c.edAdd (c.edAdd P Q) (edNeg Q) = P := by
  rw [c.edAdd_assoc hP hQ (c.edNeg_onCurve hQ), c.edAdd_neg_right' hQ, c.edAdd_id_right]

end GroupLaw

/-! ### `CompElliptic`-Style Coordinate System and `TEPoint` Group

Mirrors `CompElliptic.CurveForms.ShortWeierstrass`: packages complete Twisted Edwards points
as a subtype `TEPoint c` with a computable `AddCommGroup` instance powered by
`CompElliptic.binNsmul`, together with the `CompElliptic.CoordinateSystem` instance on `F × F`. -/

/-- The affine Twisted Edwards coordinate system on `F × F` for a complete curve `c`,
implementing `CompElliptic.CoordinateSystem`. -/
def affineCoordinateSystem (c : CompleteCurveParams F) :
    CompElliptic.CoordinateSystem (F × F) where
  Valid P := c.onCurve P
  Rel := Eq
  zero := edId
  add := c.edAdd
  neg := edNeg
  valid_zero := c.edId_onCurve
  valid_add hP hQ := c.edAdd_onCurve hP hQ
  valid_neg hP := c.edNeg_onCurve hP
  rel_refl _ := rfl
  rel_symm h := h.symm
  rel_trans h1 h2 := h1.trans h2
  add_congr h1 h2 := by subst h1; subst h2; rfl
  neg_congr h := by subst h; rfl
  zero_add _ := c.edAdd_id_left _
  add_zero _ := c.edAdd_id_right _
  add_assoc hP hQ hR := c.edAdd_assoc hP hQ hR
  add_comm _ _ := c.edAdd_comm _ _
  neg_add hP := c.edAdd_neg_left' hP

/-- A rational point on a complete Twisted Edwards curve `c` over `F`
(Twisted Edwards analogue of `CompElliptic.CurveForms.ShortWeierstrass.SWPoint`). -/
structure TEPoint (c : CompleteCurveParams F) where
  x : F
  y : F
  onCurve : c.onCurve (x, y)

namespace TEPoint

variable {c : CompleteCurveParams F}

/-- Forget the curve membership proof to recover the affine coordinate pair `(x, y)`. -/
def toPair (P : TEPoint c) : F × F := (P.x, P.y)

@[ext]
theorem ext {P Q : TEPoint c} (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  cases P; cases Q; simp_all

theorem ext_pair {P Q : TEPoint c} (h : P.toPair = Q.toPair) : P = Q :=
  ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Equivalence between `TEPoint c` and `{ P : F × F // c.onCurve P }`, used to transport
`DecidableEq` and `Fintype`. -/
def equivSubtype (c : CompleteCurveParams F) :
    TEPoint c ≃ { P : F × F // c.onCurve P } where
  toFun P := ⟨(P.x, P.y), P.onCurve⟩
  invFun P := ⟨P.1.1, P.1.2, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq F] : DecidableEq (TEPoint c) := fun P Q =>
  if h : P.x = Q.x ∧ P.y = Q.y then
    isTrue (ext h.1 h.2)
  else
    isFalse fun heq => h ⟨congrArg TEPoint.x heq, congrArg TEPoint.y heq⟩

instance [DecidableEq F] (c : CurveParams F) : DecidablePred c.onCurve :=
  fun P => inferInstanceAs (Decidable (c.a * P.1 ^ 2 + P.2 ^ 2 = 1 + c.d * P.1 ^ 2 * P.2 ^ 2))

instance [Fintype F] [DecidableEq F] : Fintype (TEPoint c) :=
  Fintype.ofEquiv _ (equivSubtype c).symm

instance : Zero (TEPoint c) := ⟨⟨0, 1, c.edId_onCurve⟩⟩

instance : Neg (TEPoint c) := ⟨fun P => ⟨-P.x, P.y, c.edNeg_onCurve P.onCurve⟩⟩

instance : Add (TEPoint c) := ⟨fun P Q =>
  ⟨(c.edAdd P.toPair Q.toPair).1, (c.edAdd P.toPair Q.toPair).2,
    c.edAdd_onCurve P.onCurve Q.onCurve⟩⟩

instance : Sub (TEPoint c) := ⟨fun P Q => P + -Q⟩

@[simp] lemma toPair_zero : (0 : TEPoint c).toPair = edId := rfl
@[simp] lemma toPair_neg (P : TEPoint c) : (-P).toPair = edNeg P.toPair := rfl
@[simp] lemma toPair_add (P Q : TEPoint c) : (P + Q).toPair = c.edAdd P.toPair Q.toPair := rfl
@[simp] lemma toPair_sub (P Q : TEPoint c) : (P - Q).toPair = c.edAdd P.toPair (edNeg Q.toPair) := rfl

lemma add_assoc_raw (P Q R : TEPoint c) : (P + Q) + R = P + (Q + R) :=
  ext_pair (c.edAdd_assoc P.onCurve Q.onCurve R.onCurve)

lemma add_zero_raw (P : TEPoint c) : P + 0 = P :=
  ext_pair (c.edAdd_id_right P.toPair)

/-- Computable `AddCommGroup` structure on `TEPoint c`, with `O(log n)` binary scalar
multiplication via `CompElliptic.binNsmul`. -/
instance : AddCommGroup (TEPoint c) where
  add_assoc := add_assoc_raw
  zero_add P := ext_pair (c.edAdd_id_left P.toPair)
  add_zero := add_zero_raw
  add_comm P Q := ext_pair (c.edAdd_comm P.toPair Q.toPair)
  neg_add_cancel P := ext_pair (c.edAdd_neg_left' P.onCurve)
  sub_eq_add_neg _ _ := rfl
  nsmul := CompElliptic.binNsmul (· + ·) 0
  nsmul_zero := CompElliptic.binNsmul_zero _ _
  nsmul_succ := CompElliptic.binNsmul_succ add_assoc_raw add_zero_raw
  zsmul := zsmulRec

/-- `TEPoint` scalar multiplication agrees with the raw linear `edSMul` recursion. -/
lemma toPair_nsmul (n : ℕ) (P : TEPoint c) :
    (n • P).toPair = c.edSMul P.toPair n := by
  induction n with
  | zero => simp [CurveParams.edSMul]
  | succ n ih =>
    rw [succ_nsmul, toPair_add, ih]
    rfl

lemma toPair_two_nsmul (P : TEPoint c) :
    (2 • P).toPair = c.edDbl P.toPair := by
  rw [two_nsmul, toPair_add, CurveParams.edDbl]

end TEPoint

lemma CompleteCurveParams.edSMul_eq_toPair_nsmul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (n : ℕ) :
    c.edSMul P n = (n • (⟨P.1, P.2, hP⟩ : TEPoint c)).toPair :=
  (TEPoint.toPair_nsmul n ⟨P.1, P.2, hP⟩).symm

lemma CompleteCurveParams.edSMul_zero (c : CompleteCurveParams F) (P : F × F) :
    c.edSMul P 0 = edId := rfl

lemma CompleteCurveParams.edSMul_one (c : CompleteCurveParams F) (P : F × F) :
    c.edSMul P 1 = P :=
  c.edAdd_id_left P

lemma CompleteCurveParams.edSMul_succ (c : CompleteCurveParams F) (P : F × F) (n : ℕ) :
    c.edSMul P (n + 1) = c.edAdd (c.edSMul P n) P := rfl

lemma CompleteCurveParams.edSMul_two (c : CompleteCurveParams F) (P : F × F) :
    c.edSMul P 2 = c.edDbl P := by
  simp only [CurveParams.edSMul, CurveParams.edDbl, c.edAdd_id_left]

lemma CompleteCurveParams.edSMul_add (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (m n : ℕ) :
    c.edSMul P (m + n) = c.edAdd (c.edSMul P m) (c.edSMul P n) := by
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have h := congrArg TEPoint.toPair (add_nsmul pt m n)
  rw [TEPoint.toPair_nsmul, TEPoint.toPair_add, TEPoint.toPair_nsmul, TEPoint.toPair_nsmul] at h
  exact h

lemma CompleteCurveParams.edSMul_mul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (m n : ℕ) :
    c.edSMul P (m * n) = c.edSMul (c.edSMul P m) n := by
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have h := congrArg TEPoint.toPair (mul_nsmul' pt n m)
  rw [Nat.mul_comm] at h
  rw [TEPoint.toPair_nsmul, TEPoint.toPair_nsmul, TEPoint.toPair_nsmul] at h
  exact h

lemma CompleteCurveParams.edSMul_two_mul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (n : ℕ) :
    c.edSMul P (2 * n) = c.edDbl (c.edSMul P n) := by
  rw [Nat.two_mul, c.edSMul_add hP, CurveParams.edDbl]

lemma CompleteCurveParams.edSMul_edId (c : CompleteCurveParams F) (n : ℕ) :
    c.edSMul edId n = edId := by
  have h := congrArg TEPoint.toPair (nsmul_zero (M := TEPoint c) n)
  rw [TEPoint.toPair_nsmul, TEPoint.toPair_zero] at h
  exact h

lemma CompleteCurveParams.edSMul_edNeg (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (n : ℕ) :
    c.edSMul (edNeg P) n = edNeg (c.edSMul P n) := by
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have h := congrArg TEPoint.toPair (smul_neg n pt)
  rw [TEPoint.toPair_nsmul, TEPoint.toPair_neg, TEPoint.toPair_neg, TEPoint.toPair_nsmul] at h
  exact h

end CurveAlgebra

/-! ### Concrete Complete Curves: BN254 BabyJubjub and BLS12-381 Jubjub -/

/-- Certify that `d : F p` is a non-square via `CompElliptic.Fields.not_exists_pow_eq_of_pow_ne_one`. -/
lemma not_isSquare_of_pow_ne_one {p : ℕ} [Fact p.Prime] (d : F p) (hd : d ≠ 0)
    (hp2 : 2 < p) (hpow : d ^ ((p - 1) / 2) ≠ 1) : ¬ IsSquare d := by
  have hodd : 2 ∣ Fintype.card (F p) - 1 := by
    rw [ZMod.card]
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨k, by omega⟩
  have hne := CompElliptic.Fields.not_exists_pow_eq_of_pow_ne_one hodd hd (by rw [ZMod.card]; exact hpow)
  rintro ⟨r, hr⟩
  exact hne ⟨r, by rw [sq, ← hr]⟩

/-- BN254 BabyJubjub curve parameters (`a = 168700`, `d = 168696`) matching `iden3/circomlib`. -/
def babyJubjub : CompleteCurveParams (F pBN254) where
  a := (168700 : F pBN254)
  d := (168696 : F pBN254)
  ha := by decide
  hd := by decide
  had := by decide
  h2 := by decide
  a_square := ⟨(7214280148105020021932206872019688659210616427216992810330019057549499971851 : F pBN254),
    by decide⟩
  d_nonsquare := not_isSquare_of_pow_ne_one (168696 : F pBN254) (by decide)
    (Fact.out : pBN254 > 2) (by
      have h : (168696 : ZMod pBN254) ^ ((pBN254 - 1) / 2) = -1 := by reduce_mod_char
      rw [h]; decide)

/-- Standard BabyJubjub prime-order subgroup generator `BASE8` (`babyjub.circom`). -/
def babyJubjubBase8 : F pBN254 × F pBN254 :=
  ((5299619240641551281634865583518297030282874472190772894086521144482721001553 : F pBN254),
   (16950150798460657717958625567821834550301663161624707787222815936182638968203 : F pBN254))

/-- Prime order `l` of the BabyJubjub subgroup (`#E = 8 * l`). -/
def babyJubjubSubgroupOrder : ℕ :=
  2736030358979909402780800718157159386076813972158567259200215660948447373041

/-- Primality of `babyJubjubSubgroupOrder`, verified by a Pratt certificate. -/
theorem babyJubjubSubgroupOrder_prime : babyJubjubSubgroupOrder.Prime := by
  unfold babyJubjubSubgroupOrder
  refine PrattCertificate'.out (p := 2736030358979909402780800718157159386076813972158567259200215660948447373041) ⟨31, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 4, 3, 5, 11 ^ 2, 17, 967, 32151195060611136810608359, 178259130663561045147472537592047227885001] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  all_goals rw [hr]
  · exact .prime 2 4 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 17 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 967 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · refine .prime 32151195060611136810608359 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
    refine PrattCertificate'.out (p := 32151195060611136810608359) ⟨3, (by reduce_mod_char), ?_⟩
    refine .split [2, 3 ^ 2, 4139, 431548080059745198929] (fun r hr => ?_) (by norm_num)
    simp at hr
    rcases hr with hr | hr | hr | hr
    all_goals rw [hr]
    · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · exact .prime 3 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · exact .prime 4139 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · refine .prime 431548080059745198929 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
      refine PrattCertificate'.out (p := 431548080059745198929) ⟨3, (by reduce_mod_char), ?_⟩
      refine .split [2 ^ 4, 7, 19, 202795150404015601] (fun r hr => ?_) (by norm_num)
      simp at hr
      rcases hr with hr | hr | hr | hr
      all_goals rw [hr]
      · exact .prime 2 4 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
      · exact .prime 7 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
      · exact .prime 19 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
      · refine .prime 202795150404015601 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
        refine PrattCertificate'.out (p := 202795150404015601) ⟨7, (by reduce_mod_char), ?_⟩
        refine .split [2 ^ 4, 3, 5 ^ 2, 19, 349, 25485742523] (fun r hr => ?_) (by norm_num)
        simp at hr
        rcases hr with hr | hr | hr | hr | hr | hr
        all_goals rw [hr]
        · exact .prime 2 4 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 3 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 5 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 19 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 349 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 25485742523 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
          refine PrattCertificate'.out (p := 25485742523) ⟨2, (by reduce_mod_char), ?_⟩
          refine .split [2, 43189, 295049] (fun r hr => ?_) (by norm_num)
          simp at hr
          rcases hr with hr | hr | hr
          all_goals rw [hr]
          · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
          · exact .prime 43189 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
          · exact .prime 295049 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · refine .prime 178259130663561045147472537592047227885001 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
    refine PrattCertificate'.out (p := 178259130663561045147472537592047227885001) ⟨14, (by reduce_mod_char), ?_⟩
    refine .split [2 ^ 3, 3 ^ 2, 5 ^ 4, 6323, 336157, 1863691091902891838383581623] (fun r hr => ?_) (by norm_num)
    simp at hr
    rcases hr with hr | hr | hr | hr | hr | hr
    all_goals rw [hr]
    · exact .prime 2 3 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · exact .prime 3 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · exact .prime 5 4 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · exact .prime 6323 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · exact .prime 336157 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
    · refine .prime 1863691091902891838383581623 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
      refine PrattCertificate'.out (p := 1863691091902891838383581623) ⟨5, (by reduce_mod_char), ?_⟩
      refine .split [2, 33409, 27892051421815855583579] (fun r hr => ?_) (by norm_num)
      simp at hr
      rcases hr with hr | hr | hr
      all_goals rw [hr]
      · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
      · exact .prime 33409 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
      · refine .prime 27892051421815855583579 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
        refine PrattCertificate'.out (p := 27892051421815855583579) ⟨2, (by reduce_mod_char), ?_⟩
        refine .split [2, 23, 521, 27743, 513749, 81654569] (fun r hr => ?_) (by norm_num)
        simp at hr
        rcases hr with hr | hr | hr | hr | hr | hr
        all_goals rw [hr]
        · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 23 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 521 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 27743 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · exact .prime 513749 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
        · refine .prime 81654569 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
          refine PrattCertificate'.out (p := 81654569) ⟨3, (by reduce_mod_char), ?_⟩
          refine .split [2 ^ 3, 10206821] (fun r hr => ?_) (by norm_num)
          simp at hr
          rcases hr with hr | hr
          all_goals rw [hr]
          · exact .prime 2 3 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
          · refine .prime 10206821 1 _ ?_ (by reduce_mod_char; decide) (by norm_num)
            refine PrattCertificate'.out (p := 10206821) ⟨2, (by reduce_mod_char), ?_⟩
            refine .split [2 ^ 2, 5, 13, 37, 1061] (fun r hr => ?_) (by norm_num)
            simp at hr
            rcases hr with hr | hr | hr | hr | hr
            all_goals rw [hr]
            · exact .prime 2 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
            · exact .prime 5 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
            · exact .prime 13 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
            · exact .prime 37 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
            · exact .prime 1061 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)

lemma babyJubjubBase8_onCurve : babyJubjub.onCurve babyJubjubBase8 := by
  simp only [CurveParams.onCurve, babyJubjub, babyJubjubBase8]
  decide

/-- `BASE8` packaged as a `TEPoint babyJubjub`. -/
def babyJubjubBase8Pt : TEPoint babyJubjub :=
  ⟨babyJubjubBase8.1, babyJubjubBase8.2, babyJubjubBase8_onCurve⟩

/-- BLS12-381 Jubjub curve parameters (`a = -1`, `d = -10240/10241`), Zcash Sapling / ZIP 216. -/
def jubjub : CompleteCurveParams (F pBLS12_381) where
  a := (-1 : F pBLS12_381)
  d := (19257038036680949359750312669786877991949435402254120286184196891950884077233 : F pBLS12_381)
  ha := by decide
  hd := by decide
  had := by decide
  h2 := by decide
  a_square := ⟨(3465144826073652318776269530687742778270252468765361963008 : F pBLS12_381),
    by decide⟩
  d_nonsquare := not_isSquare_of_pow_ne_one
    (19257038036680949359750312669786877991949435402254120286184196891950884077233 : F pBLS12_381)
    (by decide) (Fact.out : pBLS12_381 > 2) (by
      have h : (19257038036680949359750312669786877991949435402254120286184196891950884077233 : ZMod pBLS12_381) ^
        ((pBLS12_381 - 1) / 2) = -1 := by reduce_mod_char
      rw [h]; decide)

lemma jubjub_d_eq : jubjub.d = -(10240 : F pBLS12_381) / (10241 : F pBLS12_381) := by
  rw [eq_div_iff (by decide)]
  simp only [jubjub]
  decide

/-- Standard BLS12-381 Jubjub prime-order subgroup generator `BASE8 = [8] G`. -/
def jubjubBase8 : F pBLS12_381 × F pBLS12_381 :=
  ((8076246640662884909881801758704306714034609987455869804520522091855516602923 : F pBLS12_381),
   (13262374693698910701929044844600465831413122818447359594527400194675274060458 : F pBLS12_381))

/-- Prime order `l` of the BLS12-381 Jubjub subgroup (`#E = 8 * l`),
from `CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_CARD`. -/
abbrev jubjubSubgroupOrder : ℕ := CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_CARD

/-- Primality of `jubjubSubgroupOrder`, from `CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_is_prime`. -/
theorem jubjubSubgroupOrder_prime : jubjubSubgroupOrder.Prime :=
  CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_is_prime

lemma jubjubBase8_onCurve : jubjub.onCurve jubjubBase8 := by
  simp only [CurveParams.onCurve, jubjub, jubjubBase8]
  decide

/-- `BASE8` packaged as a `TEPoint jubjub`. -/
def jubjubBase8Pt : TEPoint jubjub :=
  ⟨jubjubBase8.1, jubjubBase8.2, jubjubBase8_onCurve⟩

end Specs.TwistedEdwards
