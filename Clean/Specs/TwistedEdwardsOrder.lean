module

public import Clean.Specs.TwistedEdwards
public import CompElliptic.CurveOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Twisted Edwards Curve Order Theory & Montgomery Compatibility

Built on `CompElliptic.CurveOrder` and the `AddCommGroup (TEPoint c)` structure from
`Clean.Specs.TwistedEdwards`:

1. **Fibre bound and prime-order witnesses** (mirroring `CompElliptic.CurveOrder` for
   `ShortWeierstrass`): `#(TEPoint c) ≤ 2 · #F` (`card_le_two_mul_card`), prime-order
   divisibility (`dvd_natCard_of_prime_witness`), and lower-bound witnesses
   (`hasOrderGt_of_prime_witness`).
2. **Signed integer scalar multiplication (`edZSMul`)**: derived directly from `z • P` on
   `TEPoint c` (`AddCommGroup`).
3. **Montgomery arithmetic compatibility**: non-degeneracy and homomorphism lemmas under
   `HasOrderGt`, used by `EscalarMulAny`, `EscalarMulFix`, `BabyPbk`, and `Pedersen`.
-/

namespace Specs.TwistedEdwards

variable {F : Type} [Field F]

/-! ### Signed Scalar Multiplication and Order Lower Bounds -/

/-- `HasOrderGt c P N` states that `[k] P ≠ edId` for every `0 < k ≤ N`. -/
def CurveParams.HasOrderGt (c : CurveParams F) (P : F × F) (N : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ N → c.edSMul P k ≠ edId

lemma CurveParams.HasOrderGt.mono {c : CurveParams F} {P : F × F} {N M : ℕ}
    (h : c.HasOrderGt P N) (hMN : M ≤ N) : c.HasOrderGt P M :=
  fun k hk hle => h k hk (le_trans hle hMN)

/-- Signed integer scalar multiplication on a Twisted Edwards curve. -/
def CurveParams.edZSMul (c : CurveParams F) (P : F × F) : ℤ → F × F
  | Int.ofNat n => c.edSMul P n
  | Int.negSucc n => edNeg (c.edSMul P (n + 1))

/-- `TEPoint` integer scalar multiplication `z • P` agrees with raw `edZSMul`. -/
lemma TEPoint.toPair_zsmul {c : CompleteCurveParams F} (z : ℤ) (P : TEPoint c) :
    (z • P).toPair = c.edZSMul P.toPair z := by
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, TEPoint.toPair_nsmul]
    rfl
  | negSucc n =>
    rw [negSucc_zsmul, TEPoint.toPair_neg, TEPoint.toPair_nsmul]
    rfl

/-! ### `CompElliptic.CurveOrder`-Style Fibre Bound & Prime-Order Witnesses -/

/-- On a complete Twisted Edwards curve (`a` square, `d` non-square), `a - d * y² ≠ 0` for
every `y : F`. -/
lemma CompleteCurveParams.a_sub_d_mul_sq_ne_zero (c : CompleteCurveParams F) (y : F) :
    c.a - c.d * y ^ 2 ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · subst hy
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at h
    exact c.ha h
  · obtain ⟨s, hs⟩ := c.a_square
    have hs2 : s ^ 2 = c.a := by rw [sq, ← hs]
    apply c.d_nonsquare
    refine ⟨s / y, ?_⟩
    rw [← sq, div_pow, hs2]
    have hdy : c.d * y ^ 2 = c.a := (sub_eq_zero.mp h).symm
    rw [eq_div_iff (pow_ne_zero 2 hy), hdy]

/-- **At most two points share a `y`-coordinate** on a complete Twisted Edwards curve
(Twisted Edwards analogue of `CompElliptic.CurveOrder.card_fibre_le_two`). -/
theorem card_fibre_le_two [Fintype F] [DecidableEq F] (c : CompleteCurveParams F) (y : F) :
    ((Finset.univ.filter fun R : F × F => c.onCurve R).filter
      fun R => R.2 = y).card ≤ 2 := by
  rcases ((Finset.univ.filter fun R : F × F => c.onCurve R).filter
      fun R => R.2 = y).eq_empty_or_nonempty with hR | ⟨P, hP⟩
  · simp [hR]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨hPOnCurve, hyP⟩ := hP
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_insert_le P {(-P.1, y)}).trans (by simp))
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    obtain ⟨hQOnCurve, hyQ⟩ := hQ
    have hcoef : c.a - c.d * y ^ 2 ≠ 0 := c.a_sub_d_mul_sq_ne_zero y
    have hmul : (c.a - c.d * y ^ 2) * (Q.1 ^ 2 - P.1 ^ 2) = 0 := by
      simp only [CurveParams.onCurve] at hPOnCurve hQOnCurve
      rw [hyP] at hPOnCurve
      rw [hyQ] at hQOnCurve
      linear_combination hQOnCurve - hPOnCurve
    have hfac : (Q.1 - P.1) * (Q.1 + P.1) = 0 := by
      have hsq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Finset.mem_insert.mpr (Or.inl (Prod.ext (sub_eq_zero.mp h) (hyQ.trans hyP.symm)))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_singleton.mpr (Prod.ext (eq_neg_of_add_eq_zero_left h) hyQ)))

/-- **Unconditional cardinality bound** for a complete Twisted Edwards curve:
`#(TEPoint c) ≤ 2 · #F` (Twisted Edwards analogue of
`CompElliptic.CurveOrder.card_le_two_mul_card_add_one`). -/
theorem card_le_two_mul_card [Fintype F] [DecidableEq F] (c : CompleteCurveParams F) :
    Nat.card (TEPoint c) ≤ 2 * Fintype.card F := by
  rw [Nat.card_congr (TEPoint.equivSubtype c), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h := Finset.card_le_mul_card_image_of_maps_to
    (f := Prod.snd) (t := (Finset.univ : Finset F))
    (fun _ _ => Finset.mem_univ _) 2 (fun y _ => card_fibre_le_two c y)
  rw [Finset.card_univ] at h
  omega

/-- A prime-order witness `P : TEPoint c` (`P ≠ 0`, `r • P = 0`) forces `r ∣ #(TEPoint c)`,
via `CompElliptic.CurveOrder.dvd_natCard_of_prime_witness`. -/
theorem dvd_natCard_of_prime_witness [Fintype F] [DecidableEq F] {c : CompleteCurveParams F}
    {r : ℕ} (hr : r.Prime) {P : TEPoint c} (hP : P ≠ 0) (hPr : r • P = 0) :
    r ∣ Nat.card (TEPoint c) :=
  CompElliptic.CurveOrder.dvd_natCard_of_prime_witness hr hP hPr

/-- A prime-order witness `P : TEPoint c` (`P ≠ 0`, `r • P = 0`) has exact additive order `r`
and therefore satisfies `c.HasOrderGt P.toPair (r - 1)`. -/
theorem hasOrderGt_of_prime_witness {c : CompleteCurveParams F} {r : ℕ}
    (hr : r.Prime) {P : TEPoint c} (hP : P ≠ 0) (hPr : r • P = 0) :
    c.HasOrderGt P.toPair (r - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have hord : addOrderOf P = r := addOrderOf_eq_prime hPr hP
  intro k hk hle hzero
  have hklt : k < addOrderOf P := by rw [hord]; have := hr.one_lt; omega
  have hkp : k • P = 0 := TEPoint.ext_pair (by rw [TEPoint.toPair_nsmul, TEPoint.toPair_zero]; exact hzero)
  have hdvd : addOrderOf P ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hkp
  exact absurd (Nat.le_of_dvd hk hdvd) (not_le_of_gt hklt)

/-! ### Group-Law Corollaries for `edZSMul` (from `AddCommGroup (TEPoint c)`) -/

lemma CompleteCurveParams.edZSMul_ofNat (c : CompleteCurveParams F) (P : F × F) (n : ℕ) :
    c.edZSMul P (n : ℤ) = c.edSMul P n := rfl

lemma CompleteCurveParams.edZSMul_neg (c : CompleteCurveParams F)
    (P : F × F) (z : ℤ) :
    c.edZSMul P (-z) = edNeg (c.edZSMul P z) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [CurveParams.edZSMul, CurveParams.edSMul, edId, edNeg]
    | succ n => rfl
  | negSucc n =>
    rw [show -(Int.negSucc n) = Int.ofNat (n + 1) by rfl]
    simp [CurveParams.edZSMul, edNeg]

lemma CompleteCurveParams.edZSMul_onCurve (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (z : ℤ) :
    c.onCurve (c.edZSMul P z) := by
  rcases P with ⟨x, y⟩
  have h := TEPoint.toPair_zsmul (c := c) z ⟨x, y, hP⟩
  simp only [TEPoint.toPair] at h
  rw [← h]
  exact (z • (⟨x, y, hP⟩ : TEPoint c)).onCurve

lemma CompleteCurveParams.edAdd_edNeg_cancel_left (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) :
    c.edAdd (edNeg P) (c.edAdd P Q) = Q := by
  have h := congrArg TEPoint.toPair (neg_add_cancel_left (⟨P.1, P.2, hP⟩ : TEPoint c) ⟨Q.1, Q.2, hQ⟩)
  rw [TEPoint.toPair_add, TEPoint.toPair_neg, TEPoint.toPair_add] at h
  exact h

lemma CompleteCurveParams.edNeg_edAdd (c : CompleteCurveParams F)
    {P Q : F × F} (hP : c.onCurve P) (hQ : c.onCurve Q) :
    edNeg (c.edAdd P Q) = c.edAdd (edNeg P) (edNeg Q) := by
  have h := congrArg TEPoint.toPair (neg_add (⟨P.1, P.2, hP⟩ : TEPoint c) ⟨Q.1, Q.2, hQ⟩)
  rw [TEPoint.toPair_neg, TEPoint.toPair_add, TEPoint.toPair_add, TEPoint.toPair_neg, TEPoint.toPair_neg] at h
  exact h

lemma CompleteCurveParams.edZSMul_add (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (a b : ℤ) :
    c.edZSMul P (a + b) = c.edAdd (c.edZSMul P a) (c.edZSMul P b) := by
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have h := congrArg TEPoint.toPair (add_zsmul pt a b)
  rw [TEPoint.toPair_zsmul, TEPoint.toPair_add, TEPoint.toPair_zsmul, TEPoint.toPair_zsmul] at h
  exact h

lemma CompleteCurveParams.edZSMul_mul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) (a : ℕ) (b : ℤ) :
    c.edZSMul P ((a : ℤ) * b) = c.edZSMul (c.edSMul P a) b := by
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have h := congrArg TEPoint.toPair (mul_zsmul pt b (a : ℤ))
  rw [mul_comm, natCast_zsmul] at h
  rw [TEPoint.toPair_zsmul, TEPoint.toPair_zsmul, TEPoint.toPair_nsmul] at h
  exact h

lemma CompleteCurveParams.edZSMul_ne_edId_of_hasOrderGt (c : CompleteCurveParams F)
    {P : F × F} {N : ℕ} (hord : c.HasOrderGt P N)
    {z : ℤ} (hz0 : z ≠ 0) (hzN : z.natAbs ≤ N) :
    c.edZSMul P z ≠ edId := by
  cases z with
  | ofNat n =>
    have hn : 0 < n := by
      simp only [Int.ofNat_eq_natCast] at hz0
      omega
    exact hord n hn hzN
  | negSucc n =>
    intro heq
    have h1 : c.edSMul P (n + 1) = edId := by
      have := congrArg edNeg heq
      simp only [CurveParams.edZSMul, edNeg, edId, neg_neg, neg_zero] at this
      exact this
    exact hord (n + 1) (Nat.succ_pos n) hzN h1

lemma CompleteCurveParams.edZSMul_x_ne_zero (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {z : ℤ} (hz0 : z ≠ 0) (hzN : 2 * z.natAbs ≤ N) :
    (c.edZSMul P z).1 ≠ 0 := by
  intro hx0
  have hQ := c.edZSMul_onCurve hP z
  rcases (c.x_eq_zero_iff hQ).mp hx0 with hy | hy
  · have hEq : c.edZSMul P z = edId := Prod.ext hx0 hy
    exact c.edZSMul_ne_edId_of_hasOrderGt hord hz0 (by omega) hEq
  · have hEq : c.edZSMul P z = (0, -1) := Prod.ext hx0 hy
    have h2z : c.edZSMul P (z + z) = edId := by
      rw [c.edZSMul_add hP, hEq]
      simp [CurveParams.edAdd, edId]
    exact c.edZSMul_ne_edId_of_hasOrderGt hord (by omega) (by omega) h2z

lemma CompleteCurveParams.edZSMul_e2m_assumptions (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {z : ℤ} (hz0 : z ≠ 0) (hzN : 2 * z.natAbs ≤ N) :
    (c.edZSMul P z).1 ≠ 0 ∧ 1 - (c.edZSMul P z).2 ≠ 0 ∧ 1 + (c.edZSMul P z).2 ≠ 0 := by
  have hx := c.edZSMul_x_ne_zero hP hord hz0 hzN
  have hQ := c.edZSMul_onCurve hP z
  refine ⟨hx, ?_, ?_⟩
  · intro h; exact hx ((c.x_eq_zero_iff hQ).mpr (Or.inl (sub_eq_zero.mp h).symm))
  · intro h; exact hx ((c.x_eq_zero_iff hQ).mpr (Or.inr (eq_neg_of_add_eq_zero_right h)))

lemma CompleteCurveParams.edZSMul_m2e_assumptions (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {z : ℤ} (hz0 : z ≠ 0) (hzN : 2 * z.natAbs ≤ N) :
    (edwards2Montgomery (c.edZSMul P z)).2 ≠ 0 ∧
    (edwards2Montgomery (c.edZSMul P z)).1 + 1 ≠ 0 ∧
    2 * c.montB * (edwards2Montgomery (c.edZSMul P z)).2 ≠ 0 := by
  obtain ⟨hx, hy1, hy2⟩ := c.edZSMul_e2m_assumptions hP hord hz0 hzN
  have hv : (edwards2Montgomery (c.edZSMul P z)).2 ≠ 0 :=
    div_ne_zero (div_ne_zero hy2 hy1) hx
  have hu1 : (edwards2Montgomery (c.edZSMul P z)).1 + 1 ≠ 0 := by
    simp only [edwards2Montgomery]
    rw [show (1 + (c.edZSMul P z).2) / (1 - (c.edZSMul P z).2) + 1 =
      2 / (1 - (c.edZSMul P z).2) by field_simp [hy1]; ring]
    exact div_ne_zero c.h2 hy1
  exact ⟨hv, hu1, mul_ne_zero (mul_ne_zero c.h2 c.montB_ne_zero) hv⟩

lemma CompleteCurveParams.edZSMul_mont_u_ne (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (hanb : a ≠ -b)
    (haN : 2 * a.natAbs ≤ N) (hbN : 2 * b.natAbs ≤ N) (hsumN : a.natAbs + b.natAbs ≤ N) :
    (edwards2Montgomery (c.edZSMul P b)).1 - (edwards2Montgomery (c.edZSMul P a)).1 ≠ 0 := by
  obtain ⟨hxa, hya1, hya2⟩ := c.edZSMul_e2m_assumptions hP hord ha0 haN
  obtain ⟨hxb, hyb1, hyb2⟩ := c.edZSMul_e2m_assumptions hP hord hb0 hbN
  intro hsub
  have hu_eq : (edwards2Montgomery (c.edZSMul P b)).1 = (edwards2Montgomery (c.edZSMul P a)).1 :=
    sub_eq_zero.mp hsub
  have hy_eq : (c.edZSMul P b).2 = (c.edZSMul P a).2 := by
    simp only [edwards2Montgomery] at hu_eq
    have h1 := (div_eq_div_iff hyb1 hya1).mp hu_eq
    exact mul_left_cancel₀ c.h2 (by linear_combination h1)
  have hQa := c.edZSMul_onCurve hP a
  have hQb := c.edZSMul_onCurve hP b
  have hx_sq : (c.edZSMul P b).1 ^ 2 = (c.edZSMul P a).1 ^ 2 := by
    simp only [CurveParams.onCurve] at hQa hQb
    have hcoef : c.a - c.d * (c.edZSMul P a).2 ^ 2 ≠ 0 :=
      c.a_sub_d_mul_sq_ne_zero (c.edZSMul P a).2
    have hmul : (c.a - c.d * (c.edZSMul P a).2 ^ 2) * ((c.edZSMul P b).1 ^ 2 - (c.edZSMul P a).1 ^ 2) = 0 := by
      rw [hy_eq] at hQb
      linear_combination hQb - hQa
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)
  have hdiff : ((c.edZSMul P b).1 - (c.edZSMul P a).1) * ((c.edZSMul P b).1 + (c.edZSMul P a).1) = 0 := by
    linear_combination hx_sq
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · have hEq : c.edZSMul P b = c.edZSMul P a := Prod.ext (sub_eq_zero.mp h1) hy_eq
    have hzero : c.edZSMul P (b + -a) = edId := by
      rw [c.edZSMul_add hP, c.edZSMul_neg P, hEq]
      exact c.edAdd_neg_right' hQa
    exact c.edZSMul_ne_edId_of_hasOrderGt hord (by omega) (by omega) hzero
  · have hEq : c.edZSMul P b = edNeg (c.edZSMul P a) :=
      Prod.ext (eq_neg_of_add_eq_zero_left h2) hy_eq
    have hzero : c.edZSMul P (b + a) = edId := by
      rw [c.edZSMul_add hP, hEq]
      exact c.edAdd_neg_left' hQa
    exact c.edZSMul_ne_edId_of_hasOrderGt hord (by omega) (by omega) hzero

private lemma montDouble_onMontgomery_poly {A B u v : F}
    (h1 : B * v ^ 2 = u ^ 3 + A * u ^ 2 + u) :
    let d := 2 * B * v
    let n := 3 * u ^ 2 + 2 * A * u + 1
    let u3n := B * n ^ 2 - (A + 2 * u) * d ^ 2
    let v3n := n * (u * d ^ 2 - u3n) - v * d ^ 3
    B * v3n ^ 2 = u3n ^ 3 + A * u3n ^ 2 * d ^ 2 + u3n * d ^ 4 := by
  dsimp only
  grind

private lemma montAdd_onMontgomery_poly {A B u1 v1 u2 v2 : F}
    (h1 : B * v1 ^ 2 = u1 ^ 3 + A * u1 ^ 2 + u1)
    (h2 : B * v2 ^ 2 = u2 ^ 3 + A * u2 ^ 2 + u2) :
    let d := u2 - u1
    let n := v2 - v1
    let u3n := B * n ^ 2 - (A + u1 + u2) * d ^ 2
    let v3n := n * (u1 * d ^ 2 - u3n) - v1 * d ^ 3
    B * v3n ^ 2 = u3n ^ 3 + A * u3n ^ 2 * d ^ 2 + u3n * d ^ 4 := by
  dsimp only
  grind

lemma CompleteCurveParams.montDouble_onMontgomery (c : CompleteCurveParams F)
    {M : F × F} (hM : c.onMontgomery M) (hv : M.2 ≠ 0) :
    c.onMontgomery (c.montDouble M) := by
  rcases M with ⟨u, v⟩
  simp only [CurveParams.onMontgomery, CurveParams.montDouble] at hM ⊢
  have h2 := c.h2
  have hB := c.montB_ne_zero
  have hden : 2 * c.montB * v ≠ 0 := mul_ne_zero (mul_ne_zero h2 hB) hv
  have hpoly := montDouble_onMontgomery_poly hM
  dsimp only at hpoly
  have h_u3 : c.montB * ((3 * u ^ 2 + 2 * c.montA * u + 1) / (2 * c.montB * v)) ^ 2 - c.montA - 2 * u =
      (c.montB * (3 * u ^ 2 + 2 * c.montA * u + 1) ^ 2 - (c.montA + 2 * u) * (2 * c.montB * v) ^ 2) /
        (2 * c.montB * v) ^ 2 := by
    field_simp [hden]; ring
  have h_v3 : (3 * u ^ 2 + 2 * c.montA * u + 1) / (2 * c.montB * v) *
      (u - (c.montB * ((3 * u ^ 2 + 2 * c.montA * u + 1) / (2 * c.montB * v)) ^ 2 - c.montA - 2 * u)) - v =
      ((3 * u ^ 2 + 2 * c.montA * u + 1) *
        (u * (2 * c.montB * v) ^ 2 -
          (c.montB * (3 * u ^ 2 + 2 * c.montA * u + 1) ^ 2 - (c.montA + 2 * u) * (2 * c.montB * v) ^ 2)) -
        v * (2 * c.montB * v) ^ 3) / (2 * c.montB * v) ^ 3 := by
    rw [h_u3]; field_simp [hden]
  rw [h_v3, h_u3]
  field_simp [hden]
  linear_combination hpoly - 64 * c.montB ^ 3 * v ^ 6 * (c.montB ^ 3 - 1) * hM

lemma CompleteCurveParams.montAdd_onMontgomery (c : CompleteCurveParams F)
    {M1 M2 : F × F} (hM1 : c.onMontgomery M1) (hM2 : c.onMontgomery M2)
    (hdu : M2.1 - M1.1 ≠ 0) :
    c.onMontgomery (c.montAdd M1 M2) := by
  rcases M1 with ⟨u1, v1⟩
  rcases M2 with ⟨u2, v2⟩
  simp only [CurveParams.onMontgomery, CurveParams.montAdd] at hM1 hM2 ⊢
  have hpoly := montAdd_onMontgomery_poly hM1 hM2
  dsimp only at hpoly
  field_simp [hdu]
  linear_combination hpoly

lemma CompleteCurveParams.montDouble_edwards2Montgomery_edZSMul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {z : ℤ} (hz0 : z ≠ 0) (hzN : 4 * z.natAbs ≤ N) :
    c.montDouble (edwards2Montgomery (c.edZSMul P z)) =
      edwards2Montgomery (c.edZSMul P (2 * z)) := by
  obtain ⟨hx, hy1, hy2⟩ := c.edZSMul_e2m_assumptions hP hord hz0 (by omega)
  obtain ⟨hv, hu1, _⟩ := c.edZSMul_m2e_assumptions hP hord hz0 (by omega)
  have hQ := c.edZSMul_onCurve hP z
  have hM := c.edwards2Montgomery_onMontgomery c.had hQ hx hy1
  have hM3 := c.montDouble_onMontgomery hM hv
  have hu3_1 : (c.montDouble (edwards2Montgomery (c.edZSMul P z))).1 + 1 ≠ 0 :=
    c.mont_u_add_one_ne_zero hM3
  have h2z_eq : c.edZSMul P (2 * z) = c.edDbl (c.edZSMul P z) := by
    rw [show (2 : ℤ) * z = z + z by ring, c.edZSMul_add hP, CurveParams.edDbl]
  obtain ⟨hx2, _, _⟩ := c.edZSMul_e2m_assumptions hP hord (z := 2 * z) (by omega) (by omega)
  have hv3 : (c.montDouble (edwards2Montgomery (c.edZSMul P z))).2 ≠ 0 := by
    intro hv0
    have hu0 : (c.montDouble (edwards2Montgomery (c.edZSMul P z))).1 = 0 :=
      (c.mont_v_eq_zero_iff hM3).mp hv0
    set u := (edwards2Montgomery (c.edZSMul P z)).1
    set v := (edwards2Montgomery (c.edZSMul P z)).2
    have h2 := c.h2
    have hB := c.montB_ne_zero
    have hden : 2 * c.montB * v ≠ 0 := mul_ne_zero (mul_ne_zero h2 hB) hv
    simp only [CurveParams.montDouble] at hu0
    have h_u3_eq : c.montB * ((3 * u ^ 2 + 2 * c.montA * u + 1) / (2 * c.montB * v)) ^ 2 -
        c.montA - 2 * u =
        (c.montB * (3 * u ^ 2 + 2 * c.montA * u + 1) ^ 2 -
          (c.montA + 2 * u) * (2 * c.montB * v) ^ 2) / (2 * c.montB * v) ^ 2 := by
      field_simp [hden]; ring
    have hu_num : c.montB * (3 * u ^ 2 + 2 * c.montA * u + 1) ^ 2 -
        (c.montA + 2 * u) * (2 * c.montB * v) ^ 2 = 0 := by
      change c.montB * ((3 * u ^ 2 + 2 * c.montA * u + 1) / (2 * c.montB * v)) ^ 2 -
        c.montA - 2 * u = 0 at hu0
      rw [h_u3_eq] at hu0
      exact (div_eq_zero_iff.mp hu0).resolve_right (pow_ne_zero 2 hden)
    have hsq : c.montB * (u ^ 2 - 1) ^ 2 = 0 := by
      rw [CurveParams.onMontgomery] at hM
      linear_combination hu_num + 4 * c.montB * (c.montA + 2 * u) * hM
    have hu2 : (u - 1) * (u + 1) = 0 := by
      have := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left c.montB_ne_zero)
      linear_combination this
    have hu_eq1 : u = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hu2).resolve_right hu1)
    have hy0 : (c.edZSMul P z).2 = 0 := by
      simp only [u, edwards2Montgomery] at hu_eq1
      have := (div_eq_iff hy1).mp hu_eq1
      exact mul_left_cancel₀ c.h2 (by linear_combination this)
    have hx2_zero : (c.edZSMul P (2 * z)).1 = 0 := by
      rw [h2z_eq, CurveParams.edDbl, CurveParams.edAdd, hy0]
      simp
    exact hx2 hx2_zero
  have hu3_0 : (c.montDouble (edwards2Montgomery (c.edZSMul P z))).1 ≠ 0 :=
    fun h => hv3 ((c.mont_v_eq_zero_iff hM3).mpr h)
  have hm2e_self : montgomery2Edwards (edwards2Montgomery (c.edZSMul P z)) = c.edZSMul P z :=
    montgomery2Edwards_edwards2Montgomery hx hy1 hy2 c.h2
  let ⟨hp, hm⟩ := c.edAdd_denoms_ne_zero hQ hQ
  rw [← hm2e_self] at hp hm
  have hm2e := c.montgomery2Edwards_montDouble c.had c.h2 hM hv hu1 hp hm hv3 hu3_1
  rw [hm2e_self, ← h2z_eq] at hm2e
  rw [← hm2e]
  exact (edwards2Montgomery_montgomery2Edwards hu3_0 hu3_1 hv3 c.h2).symm

lemma CompleteCurveParams.montAdd_edwards2Montgomery_edZSMul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {a b : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (hanb : a ≠ -b)
    (hsumN : 2 * (a.natAbs + b.natAbs) ≤ N) :
    c.montAdd (edwards2Montgomery (c.edZSMul P a)) (edwards2Montgomery (c.edZSMul P b)) =
      edwards2Montgomery (c.edZSMul P (a + b)) := by
  obtain ⟨hxa, hya1, hya2⟩ := c.edZSMul_e2m_assumptions hP hord ha0 (by omega)
  obtain ⟨hxb, hyb1, hyb2⟩ := c.edZSMul_e2m_assumptions hP hord hb0 (by omega)
  obtain ⟨hva, hua1, _⟩ := c.edZSMul_m2e_assumptions hP hord ha0 (by omega)
  obtain ⟨hvb, hub1, _⟩ := c.edZSMul_m2e_assumptions hP hord hb0 (by omega)
  have hQa := c.edZSMul_onCurve hP a
  have hQb := c.edZSMul_onCurve hP b
  have hMa := c.edwards2Montgomery_onMontgomery c.had hQa hxa hya1
  have hMb := c.edwards2Montgomery_onMontgomery c.had hQb hxb hyb1
  have hdu := c.edZSMul_mont_u_ne hP hord ha0 hb0 hab hanb (by omega) (by omega) (by omega)
  have hM3 := c.montAdd_onMontgomery hMa hMb hdu
  have hu3_1 : (c.montAdd (edwards2Montgomery (c.edZSMul P a))
      (edwards2Montgomery (c.edZSMul P b))).1 + 1 ≠ 0 :=
    c.mont_u_add_one_ne_zero hM3
  obtain ⟨hxab, _, _⟩ := c.edZSMul_e2m_assumptions hP hord (z := a + b) (by omega) (by omega)
  have hv3 : (c.montAdd (edwards2Montgomery (c.edZSMul P a))
      (edwards2Montgomery (c.edZSMul P b))).2 ≠ 0 := by
    intro hv0
    have hu0 : (c.montAdd (edwards2Montgomery (c.edZSMul P a))
        (edwards2Montgomery (c.edZSMul P b))).1 = 0 :=
      (c.mont_v_eq_zero_iff hM3).mp hv0
    set ua := (edwards2Montgomery (c.edZSMul P a)).1
    set va := (edwards2Montgomery (c.edZSMul P a)).2
    set ub := (edwards2Montgomery (c.edZSMul P b)).1
    set vb := (edwards2Montgomery (c.edZSMul P b)).2
    have hrel : vb * ua = va * ub := by
      simp only [CurveParams.montAdd] at hu0 hv0
      rw [hu0, sub_zero] at hv0
      have h1 : (vb - va) / (ub - ua) * ua = va := sub_eq_zero.mp hv0
      field_simp [hdu] at h1
      linear_combination h1
    have hua0 : ua ≠ 0 := div_ne_zero hya2 hya1
    have hub0 : ub ≠ 0 := div_ne_zero hyb2 hyb1
    have hx_eq : (c.edZSMul P a).1 = (c.edZSMul P b).1 := by
      have hva_def : va = ua / (c.edZSMul P a).1 := rfl
      have hvb_def : vb = ub / (c.edZSMul P b).1 := rfl
      rw [hva_def, hvb_def] at hrel
      field_simp [hxa, hxb] at hrel
      exact hrel
    have hy_sq : (c.edZSMul P b).2 ^ 2 = (c.edZSMul P a).2 ^ 2 := by
      simp only [CurveParams.onCurve] at hQa hQb
      rw [← hx_eq] at hQb
      have hcoef : 1 - c.d * (c.edZSMul P a).1 ^ 2 ≠ 0 := by
        intro hc
        apply c.d_nonsquare
        refine ⟨((c.edZSMul P a).1)⁻¹, ?_⟩
        rw [← sq, inv_pow]
        field_simp [hxa]
        linear_combination -hc
      have hmul : (1 - c.d * (c.edZSMul P a).1 ^ 2) *
          ((c.edZSMul P b).2 ^ 2 - (c.edZSMul P a).2 ^ 2) = 0 := by
        linear_combination hQb - hQa
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoef)
    have hdiff : ((c.edZSMul P b).2 - (c.edZSMul P a).2) *
        ((c.edZSMul P b).2 + (c.edZSMul P a).2) = 0 := by linear_combination hy_sq
    rcases mul_eq_zero.mp hdiff with h1 | h2
    · have hy_eq : (c.edZSMul P b).2 = (c.edZSMul P a).2 := sub_eq_zero.mp h1
      exact hdu (by simp only [ub, ua, edwards2Montgomery, hy_eq, sub_self])
    · have hy_neg : (c.edZSMul P b).2 = -(c.edZSMul P a).2 := eq_neg_of_add_eq_zero_left h2
      have hxab0 : (c.edZSMul P (a + b)).1 = 0 := by
        rw [c.edZSMul_add hP, CurveParams.edAdd, ← hx_eq, hy_neg]
        rw [div_eq_zero_iff]; left; ring
      exact hxab hxab0
  have hu3_0 : (c.montAdd (edwards2Montgomery (c.edZSMul P a))
      (edwards2Montgomery (c.edZSMul P b))).1 ≠ 0 :=
    fun h => hv3 ((c.mont_v_eq_zero_iff hM3).mpr h)
  have hm2e_a : montgomery2Edwards (edwards2Montgomery (c.edZSMul P a)) = c.edZSMul P a :=
    montgomery2Edwards_edwards2Montgomery hxa hya1 hya2 c.h2
  have hm2e_b : montgomery2Edwards (edwards2Montgomery (c.edZSMul P b)) = c.edZSMul P b :=
    montgomery2Edwards_edwards2Montgomery hxb hyb1 hyb2 c.h2
  let ⟨hp, hm⟩ := c.edAdd_denoms_ne_zero hQa hQb
  rw [← hm2e_a, ← hm2e_b] at hp hm
  have hm2e := c.montgomery2Edwards_montAdd c.had c.h2 hMa hMb hva hua1 hvb hub1 hdu hp hm hv3 hu3_1
  rw [hm2e_a, hm2e_b, ← c.edZSMul_add hP] at hm2e
  rw [← hm2e]
  exact (edwards2Montgomery_montgomery2Edwards hu3_0 hu3_1 hv3 c.h2).symm

/-- Natural-number specialization of `montDouble_edwards2Montgomery_edZSMul`. -/
lemma CompleteCurveParams.montDouble_edwards2Montgomery_edSMul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {k : ℕ} (hk0 : 0 < k) (hkN : 4 * k ≤ N) :
    c.montDouble (edwards2Montgomery (c.edSMul P k)) =
      edwards2Montgomery (c.edSMul P (2 * k)) := by
  have h := c.montDouble_edwards2Montgomery_edZSMul hP hord (z := (k : ℤ)) (by omega) (by omega)
  rw [show (2 : ℤ) * (k : ℤ) = ((2 * k : ℕ) : ℤ) by omega] at h
  exact h

/-- Natural-number specialization of `montAdd_edwards2Montgomery_edZSMul`. -/
lemma CompleteCurveParams.montAdd_edwards2Montgomery_edSMul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {N : ℕ} (hord : c.HasOrderGt P N)
    {k1 k2 : ℕ} (hk1 : 0 < k1) (hk2 : 0 < k2) (hne : k1 ≠ k2)
    (hsumN : 2 * (k1 + k2) ≤ N) :
    c.montAdd (edwards2Montgomery (c.edSMul P k1)) (edwards2Montgomery (c.edSMul P k2)) =
      edwards2Montgomery (c.edSMul P (k1 + k2)) := by
  have h := c.montAdd_edwards2Montgomery_edZSMul hP hord (a := (k1 : ℤ)) (b := (k2 : ℤ))
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show (k1 : ℤ) + (k2 : ℤ) = ((k1 + k2 : ℕ) : ℤ) by omega] at h
  exact h

end Specs.TwistedEdwards
