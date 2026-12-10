module

public import Clean.Specs.TwistedEdwards
public import CompElliptic.CurveOrder
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
meta import Lean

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

section Generic
variable {F : Type} [Field F]

/-! ### Signed Scalar Multiplication and Order Lower Bounds -/

/-- `HasOrderGt c P N` states that `[k] P ≠ edId` for every `0 < k ≤ N`. -/
def CurveParams.HasOrderGt (c : CurveParams F) (P : F × F) (N : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ N → c.edSMul P k ≠ edId

lemma CurveParams.HasOrderGt.mono {c : CurveParams F} {P : F × F} {N M : ℕ}
    (h : c.HasOrderGt P N) (hMN : M ≤ N) : c.HasOrderGt P M :=
  fun k hk hle => h k hk (le_trans hle hMN)

/-- If `[m * r] P` has order `> N`, then `[m] P` also has order `> N`. -/
lemma CompleteCurveParams.hasOrderGt_edSMul_of_mul (c : CompleteCurveParams F)
    {P : F × F} (hP : c.onCurve P) {m r N : ℕ}
    (hord : c.HasOrderGt (c.edSMul P (m * r)) N) :
    c.HasOrderGt (c.edSMul P m) N := by
  intro k hk hle hzero
  apply hord k hk hle
  rw [← c.edSMul_mul hP (m * r) k, show m * r * k = (m * k) * r by ring,
    c.edSMul_mul hP (m * k) r, c.edSMul_mul hP m k, hzero, c.edSMul_edId]

/-- `HasOddOrderGt c P N` holds when `P` lies on `c` and its additive order in `TEPoint c` is odd
and strictly greater than `N`. Because `gcd(2^k, ord(P)) = 1`, every 2-power multiple `[2^k] P`
automatically has the same order `> N`. -/
def CompleteCurveParams.HasOddOrderGt (c : CompleteCurveParams F) (P : F × F) (N : ℕ) : Prop :=
  ∃ hP : c.onCurve P,
    Odd (addOrderOf (⟨P.1, P.2, hP⟩ : TEPoint c)) ∧ N < addOrderOf (⟨P.1, P.2, hP⟩ : TEPoint c)

lemma CompleteCurveParams.HasOddOrderGt.onCurve {c : CompleteCurveParams F} {P : F × F} {N : ℕ}
    (h : c.HasOddOrderGt P N) : c.onCurve P :=
  h.1

lemma CompleteCurveParams.HasOddOrderGt.mono {c : CompleteCurveParams F} {P : F × F} {N M : ℕ}
    (h : c.HasOddOrderGt P N) (hMN : M ≤ N) : c.HasOddOrderGt P M :=
  let ⟨hP, hodd, hgt⟩ := h
  ⟨hP, hodd, lt_of_le_of_lt hMN hgt⟩

lemma CompleteCurveParams.HasOddOrderGt.hasOrderGt {c : CompleteCurveParams F} {P : F × F} {N : ℕ}
    (h : c.HasOddOrderGt P N) : c.HasOrderGt P N := by
  obtain ⟨hP, _, hgt⟩ := h
  intro k hk hle hzero
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have hkp : k • pt = 0 :=
    TEPoint.ext_pair (by rw [TEPoint.toPair_nsmul, TEPoint.toPair_zero]; exact hzero)
  have hdvd : addOrderOf pt ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hkp
  exact absurd (Nat.le_of_dvd hk hdvd) (not_le_of_gt (lt_of_le_of_lt hle hgt))

lemma CompleteCurveParams.HasOddOrderGt.two_pow_mul {c : CompleteCurveParams F} {P : F × F} {N : ℕ}
    (h : c.HasOddOrderGt P N) (k : ℕ) : c.HasOddOrderGt (c.edSMul P (2 ^ k)) N := by
  obtain ⟨hP, hodd, hgt⟩ := h
  let pt : TEPoint c := ⟨P.1, P.2, hP⟩
  have hQ : c.onCurve (c.edSMul P (2 ^ k)) := c.edSMul_onCurve hP (2 ^ k)
  refine ⟨hQ, ?_⟩
  have hptEq : (⟨(c.edSMul P (2 ^ k)).1, (c.edSMul P (2 ^ k)).2, hQ⟩ : TEPoint c) = (2 ^ k) • pt :=
    TEPoint.ext_pair (by rw [TEPoint.toPair_nsmul]; rfl)
  rw [hptEq]
  have hcop : Nat.Coprime (addOrderOf pt) (2 ^ k) :=
    ((Nat.coprime_two_left.mpr hodd).pow_left k).symm
  have hord : addOrderOf ((2 ^ k) • pt) = addOrderOf pt := by
    rw [addOrderOf_nsmul' pt (pow_ne_zero k (by decide)), hcop.gcd_eq_one, Nat.div_one]
  rw [hord]
  exact ⟨hodd, hgt⟩

/-- A prime-order witness `P : TEPoint c` (`P ≠ 0`, `r • P = 0`, `r` odd prime, `N < r`)
satisfies `c.HasOddOrderGt P.toPair N`. -/
theorem hasOddOrderGt_of_prime_witness {c : CompleteCurveParams F} {r N : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hN : N < r) {P : TEPoint c}
    (hP : P ≠ 0) (hPr : r • P = 0) :
    c.HasOddOrderGt P.toPair N := by
  have : Fact r.Prime := ⟨hr⟩
  have hord : addOrderOf P = r := addOrderOf_eq_prime hPr hP
  refine ⟨P.onCurve, ?_⟩
  have hpt : (⟨P.toPair.1, P.toPair.2, P.onCurve⟩ : TEPoint c) = P := TEPoint.ext_pair rfl
  rw [hpt, hord]
  exact ⟨hr.odd_of_ne_two hr2, hN⟩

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

end Generic

/-! ### Kernel-Verified Prime-Order Proofs for BabyJubjub and Jubjub Base Points -/

section ConcreteBaseOrder

/-- Projective representation `(X : Y : Z)` of a point `Q : TEPoint c` over `F p`:
`Z ≠ 0`, `X = Q.x * Z`, and `Y = Q.y * Z` in `F p`. -/
private def ProjRep {p : ℕ} [Fact p.Prime] (c : CompleteCurveParams (F p))
    (X Y Z : ℕ) (Q : TEPoint c) : Prop :=
  (Z : F p) ≠ 0 ∧ (X : F p) = Q.x * (Z : F p) ∧ (Y : F p) = Q.y * (Z : F p)

/-- Projective Twisted Edwards unified addition modulo `p` (division-free). -/
private def projAddMod (p a d x1 y1 z1 x2 y2 z2 : ℕ) : ℕ × ℕ × ℕ :=
  let A := z1 * z2 % p
  let B := A * A % p
  let C := x1 * x2 % p
  let D := y1 * y2 % p
  let E := d * C % p * D % p
  let F := (B + p - E) % p
  let G := (B + E) % p
  let S := (x1 * y2 + y1 * x2) % p
  let T := (D + p - a * C % p) % p
  (A * F % p * S % p, A * G % p * T % p, F * G % p)

private lemma natCast_sub_mod {p : ℕ} [Fact p.Prime] (u v : ℕ) (hv : v < p) :
    (((u + p - v) % p : ℕ) : F p) = (u : F p) - (v : F p) := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private lemma projAddMod_spec {p : ℕ} [Fact p.Prime] {c : CompleteCurveParams (F p)}
    {a d : ℕ} (ha : (a : F p) = c.a) (hd : (d : F p) = c.d)
    {P Q : TEPoint c} {x1 y1 z1 x2 y2 z2 x3 y3 z3 : ℕ}
    (h1 : ProjRep c x1 y1 z1 P) (h2 : ProjRep c x2 y2 z2 Q)
    (hstep : projAddMod p a d x1 y1 z1 x2 y2 z2 = (x3, y3, z3)) :
    ProjRep c x3 y3 z3 (P + Q) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hz1, hx1, hy1⟩ := h1
  obtain ⟨hz2, hx2, hy2⟩ := h2
  simp only [projAddMod, Prod.mk.injEq] at hstep
  obtain ⟨hx3, hy3, hz3⟩ := hstep
  set A_n := z1 * z2 % p
  set B_n := A_n * A_n % p
  set C_n := x1 * x2 % p
  set D_n := y1 * y2 % p
  set E_n := d * C_n % p * D_n % p
  set F_n := (B_n + p - E_n) % p
  set G_n := (B_n + E_n) % p
  set S_n := (x1 * y2 + y1 * x2) % p
  set T_n := (D_n + p - a * C_n % p) % p
  have hA : (A_n : F p) = (z1 : F p) * (z2 : F p) := by simp [A_n]
  have hA_ne : (A_n : F p) ≠ 0 := by rw [hA]; exact mul_ne_zero hz1 hz2
  have hB : (B_n : F p) = (A_n : F p) ^ 2 := by simp [B_n, sq]
  have hC : (C_n : F p) = P.x * Q.x * (A_n : F p) := by
    simp only [C_n, ZMod.natCast_mod, Nat.cast_mul, hx1, hx2, hA]; ring
  have hD : (D_n : F p) = P.y * Q.y * (A_n : F p) := by
    simp only [D_n, ZMod.natCast_mod, Nat.cast_mul, hy1, hy2, hA]; ring
  set dx : F p := c.d * P.x * Q.x * P.y * Q.y
  have hE : (E_n : F p) = dx * (A_n : F p) ^ 2 := by
    simp only [E_n, ZMod.natCast_mod, Nat.cast_mul, hd, hC, hD, dx]; ring
  have hF : (F_n : F p) = (A_n : F p) ^ 2 * (1 - dx) := by
    have hE_lt : E_n < p := Nat.mod_lt _ hp_pos
    rw [show F_n = (B_n + p - E_n) % p from rfl, natCast_sub_mod B_n E_n hE_lt, hB, hE]
    ring
  have hG : (G_n : F p) = (A_n : F p) ^ 2 * (1 + dx) := by
    simp only [G_n, ZMod.natCast_mod, Nat.cast_add, hB, hE]; ring
  have hS : (S_n : F p) = (A_n : F p) * (P.x * Q.y + P.y * Q.x) := by
    simp only [S_n, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hx1, hy1, hx2, hy2, hA]; ring
  have hT : (T_n : F p) = (A_n : F p) * (P.y * Q.y - c.a * P.x * Q.x) := by
    have haC_lt : a * C_n % p < p := Nat.mod_lt _ hp_pos
    rw [show T_n = (D_n + p - a * C_n % p) % p from rfl, natCast_sub_mod D_n _ haC_lt]
    simp only [ZMod.natCast_mod, Nat.cast_mul, ha, hC, hD]; ring
  obtain ⟨h1p, h1m⟩ := c.edAdd_denoms_ne_zero P.onCurve Q.onCurve
  change 1 + dx ≠ 0 at h1p
  change 1 - dx ≠ 0 at h1m
  have hF_ne : (F_n : F p) ≠ 0 := by rw [hF]; exact mul_ne_zero (pow_ne_zero 2 hA_ne) h1m
  have hG_ne : (G_n : F p) ≠ 0 := by rw [hG]; exact mul_ne_zero (pow_ne_zero 2 hA_ne) h1p
  have hz3_eq : (z3 : F p) = (F_n : F p) * (G_n : F p) := by rw [← hz3]; simp
  have hx3_eq : (x3 : F p) = (A_n : F p) * (F_n : F p) * (S_n : F p) := by rw [← hx3]; simp
  have hy3_eq : (y3 : F p) = (A_n : F p) * (G_n : F p) * (T_n : F p) := by rw [← hy3]; simp
  have hPx : (P + Q).x = (P.x * Q.y + P.y * Q.x) / (1 + dx) := by
    have hpair := TEPoint.toPair_add P Q
    exact congrArg Prod.fst hpair
  have hPy : (P + Q).y = (P.y * Q.y - c.a * P.x * Q.x) / (1 - dx) := by
    have hpair := TEPoint.toPair_add P Q
    exact congrArg Prod.snd hpair
  refine ⟨by rw [hz3_eq]; exact mul_ne_zero hF_ne hG_ne, ?_, ?_⟩
  · rw [hx3_eq, hz3_eq, hPx, hS, hG]
    field_simp [h1p]
  · rw [hy3_eq, hz3_eq, hPy, hT, hF]
    field_simp [h1m]

private def ProjSMulRep {p : ℕ} [Fact p.Prime] (c : CompleteCurveParams (F p))
    (P : TEPoint c) (X Y Z k : ℕ) : Prop :=
  ProjRep c X Y Z (k • P)

private lemma projRep_zero (p : ℕ) [Fact p.Prime] (c : CompleteCurveParams (F p))
    (P : TEPoint c) : ProjSMulRep c P 0 1 1 0 := by
  change ProjRep c 0 1 1 (0 • P)
  rw [zero_nsmul]
  refine ⟨by simp, ?_, ?_⟩
  · have h := congrArg Prod.fst (TEPoint.toPair_zero (c := c))
    simp only [TEPoint.toPair, edId] at h
    simp [h]
  · have h := congrArg Prod.snd (TEPoint.toPair_zero (c := c))
    simp only [TEPoint.toPair, edId] at h
    simp [h]

private lemma projRep_affine (p : ℕ) [Fact p.Prime] (c : CompleteCurveParams (F p))
    (P : TEPoint c) (x0 y0 : ℕ) (hx : (x0 : F p) = P.x) (hy : (y0 : F p) = P.y) :
    ProjRep c x0 y0 1 P :=
  ⟨by simp, by simp [hx], by simp [hy]⟩

private lemma projRep_bit0 (p : ℕ) [Fact p.Prime] (c : CompleteCurveParams (F p))
    (a d : ℕ) (ha : (a : F p) = c.a) (hd : (d : F p) = c.d) (P : TEPoint c)
    (X Y Z X' Y' Z' k k' : ℕ)
    (hacc : ProjSMulRep c P X Y Z k)
    (hdbl : projAddMod p a d X Y Z X Y Z = (X', Y', Z'))
    (hk : 2 * k = k') :
    ProjSMulRep c P X' Y' Z' k' := by
  change ProjRep c X' Y' Z' (k' • P)
  rw [← hk, Nat.two_mul, add_nsmul]
  exact projAddMod_spec ha hd hacc hacc hdbl

private lemma projRep_bit1 (p : ℕ) [Fact p.Prime] (c : CompleteCurveParams (F p))
    (a d : ℕ) (ha : (a : F p) = c.a) (hd : (d : F p) = c.d) (P : TEPoint c)
    (X0 Y0 Z0 : ℕ) (hP : ProjRep c X0 Y0 Z0 P)
    (X Y Z Xd Yd Zd X' Y' Z' k k' : ℕ)
    (hacc : ProjSMulRep c P X Y Z k)
    (hdbl : projAddMod p a d X Y Z X Y Z = (Xd, Yd, Zd))
    (hadd : projAddMod p a d Xd Yd Zd X0 Y0 Z0 = (X', Y', Z'))
    (hk : 2 * k + 1 = k') :
    ProjSMulRep c P X' Y' Z' k' := by
  change ProjRep c X' Y' Z' (k' • P)
  rw [← hk, add_nsmul, one_nsmul, Nat.two_mul, add_nsmul]
  exact projAddMod_spec ha hd (projAddMod_spec ha hd hacc hacc hdbl) hP hadd

private lemma projRep_eq_zero (p : ℕ) [Fact p.Prime] (c : CompleteCurveParams (F p))
    (P : TEPoint c) (k k' Y Z : ℕ)
    (hk : k = k')
    (h : ProjSMulRep c P 0 Y Z k')
    (hYZ : (Y % p == Z % p) = true) :
    k • P = 0 := by
  rw [hk]
  obtain ⟨hz, hx, hy⟩ := h
  have hYeqZ : (Y : F p) = (Z : F p) := by
    have hmod : Y % p = Z % p := beq_iff_eq.mp hYZ
    rw [← ZMod.natCast_mod Y p, hmod, ZMod.natCast_mod]
  have hqx : (k' • P).x = 0 := by
    have h0 : (k' • P).x * (Z : F p) = 0 := by
      rw [← hx]; exact Nat.cast_zero
    exact (mul_eq_zero.mp h0).resolve_right hz
  have hqy : (k' • P).y = 1 := by
    have h1 : (k' • P).y * (Z : F p) = 1 * (Z : F p) := by
      rw [one_mul]; exact hy.symm.trans hYeqZ
    exact mul_right_cancel₀ hz h1
  exact TEPoint.ext_pair (by rw [TEPoint.toPair_zero]; exact Prod.ext hqx hqy)

private meta def projAddModMeta (p a d x1 y1 z1 x2 y2 z2 : ℕ) : ℕ × ℕ × ℕ :=
  let A := z1 * z2 % p
  let B := A * A % p
  let C := x1 * x2 % p
  let D := y1 * y2 % p
  let E := d * C % p * D % p
  let F := (B + p - E) % p
  let G := (B + E) % p
  let S := (x1 * y2 + y1 * x2) % p
  let T := (D + p - a * C % p) % p
  (A * F % p * S % p, A * G % p * T % p, F * G % p)

private meta def natBitsMSB (k : ℕ) : List Bool :=
  let rec go (fuel n : ℕ) (acc : List Bool) : List Bool :=
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      if n == 0 then acc
      else go fuel (n / 2) ((n % 2 == 1) :: acc)
  go (k.log2 + 2) k []

private meta def mkNatTriple (x y z : ℕ) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  let prodNN := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy natTy
  Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy prodNN (Lean.mkNatLit x)
    (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) natTy natTy (Lean.mkNatLit y) (Lean.mkNatLit z))

private meta def mkReflTriple (x y z : ℕ) : Lean.Expr :=
  let natTy := Lean.mkConst ``Nat
  let prodNN := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy natTy
  let prodNNN := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) natTy prodNN
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) prodNNN (mkNatTriple x y z)

private meta def mkReflNat (n : ℕ) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``Eq.refl [.succ .zero]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)

open Lean Elab Tactic Meta in
/-- Kernel-checked tactic proving `k • P = 0` for a concrete `TEPoint c` over `F p`
by chaining division-free projective Twisted Edwards steps, each verified by `rfl`. -/
elab "prove_te_nsmul_zero " pSyn:num aSyn:num dSyn:num x0Syn:num y0Syn:num kSyn:num : tactic => do
  let some pVal := pSyn.raw.isNatLit? | throwError "expected nat literal p"
  let some aVal := aSyn.raw.isNatLit? | throwError "expected nat literal a"
  let some dVal := dSyn.raw.isNatLit? | throwError "expected nat literal d"
  let some x0Val := x0Syn.raw.isNatLit? | throwError "expected nat literal x0"
  let some y0Val := y0Syn.raw.isNatLit? | throwError "expected nat literal y0"
  let some kVal := kSyn.raw.isNatLit? | throwError "expected nat literal k"
  let goal ← getMainGoal
  goal.withContext do
    let gType ← goal.getType
    let some (_, lhs, _) := gType.eq? | throwError "expected equality goal k • P = 0"
    let args := lhs.getAppArgs
    if args.size < 6 then throwError "unexpected lhs shape in prove_te_nsmul_zero"
    let kExpr := args[4]!
    let pPtExpr := args[5]!
    let ptTy ← inferType pPtExpr
    let ptArgs := ptTy.getAppArgs
    if ptArgs.size < 3 then throwError "expected TEPoint c"
    let cExpr := ptArgs[2]!
    let cTy ← inferType cExpr
    let fTy := cTy.getAppArgs[0]!
    let pExpr := fTy.getAppArgs[0]!
    let aLit := mkNatLit aVal
    let dLit := mkNatLit dVal
    let x0Lit := mkNatLit x0Val
    let y0Lit := mkNatLit y0Val
    let hpInst ← synthInstance (mkApp (mkConst ``Fact) (mkApp (mkConst ``Nat.Prime) pExpr))
    let haGoal ← mkFreshExprMVar (← mkEq (← mkAppOptM ``Nat.cast #[fTy, none, aLit]) (← mkAppM ``CurveParams.a #[← mkAppM ``CompleteCurveParams.toCurveParams #[cExpr]]))
    let hdGoal ← mkFreshExprMVar (← mkEq (← mkAppOptM ``Nat.cast #[fTy, none, dLit]) (← mkAppM ``CurveParams.d #[← mkAppM ``CompleteCurveParams.toCurveParams #[cExpr]]))
    let hxGoal ← mkFreshExprMVar (← mkEq (← mkAppOptM ``Nat.cast #[fTy, none, x0Lit]) (← mkAppM ``TEPoint.x #[pPtExpr]))
    let hyGoal ← mkFreshExprMVar (← mkEq (← mkAppOptM ``Nat.cast #[fTy, none, y0Lit]) (← mkAppM ``TEPoint.y #[pPtExpr]))
    for mv in #[haGoal.mvarId!, hdGoal.mvarId!, hxGoal.mvarId!, hyGoal.mvarId!] do
      let dec ← mkDecideProof (← mv.getType)
      mv.assign dec
    let hP := mkAppN (mkConst ``projRep_affine) #[pExpr, hpInst, cExpr, pPtExpr, x0Lit, y0Lit, hxGoal, hyGoal]
    let mkProjRepTy (x y z k : ℕ) : Expr :=
      mkAppN (mkConst ``ProjSMulRep) #[pExpr, hpInst, cExpr, pPtExpr, mkNatLit x, mkNatLit y, mkNatLit z, mkNatLit k]
    -- Chunk the bits in groups of 16 via `have` lambdas so kernel recursion depth stays O(16)
    let bits := natBitsMSB kVal
    let mut chunks : Array (Expr × Expr) := #[]
    let mut curX : ℕ := 0
    let mut curY : ℕ := 1
    let mut curZ : ℕ := 1
    let mut curK : ℕ := 0
    let initProof := mkAppN (mkConst ``projRep_zero) #[pExpr, hpInst, cExpr, pPtExpr]
    let initTy := mkProjRepTy 0 1 1 0
    chunks := chunks.push (initTy, initProof)
    let mut remaining := bits
    while !remaining.isEmpty do
      let batch := remaining.take 16
      remaining := remaining.drop 16
      let mut stepProof : Expr := mkBVar 0
      for b in batch do
        let (xd, yd, zd) := projAddModMeta pVal aVal dVal curX curY curZ curX curY curZ
        if !b then
          let nextK := 2 * curK
          stepProof := mkAppN (mkConst ``projRep_bit0)
            #[pExpr, hpInst, cExpr, aLit, dLit, haGoal, hdGoal, pPtExpr,
              mkNatLit curX, mkNatLit curY, mkNatLit curZ,
              mkNatLit xd, mkNatLit yd, mkNatLit zd,
              mkNatLit curK, mkNatLit nextK,
              stepProof, mkReflTriple xd yd zd, mkReflNat nextK]
          curX := xd; curY := yd; curZ := zd; curK := nextK
        else
          let (x', y', z') := projAddModMeta pVal aVal dVal xd yd zd x0Val y0Val 1
          let nextK := 2 * curK + 1
          stepProof := mkAppN (mkConst ``projRep_bit1)
            #[pExpr, hpInst, cExpr, aLit, dLit, haGoal, hdGoal, pPtExpr,
              x0Lit, y0Lit, mkNatLit 1, hP,
              mkNatLit curX, mkNatLit curY, mkNatLit curZ,
              mkNatLit xd, mkNatLit yd, mkNatLit zd,
              mkNatLit x', mkNatLit y', mkNatLit z',
              mkNatLit curK, mkNatLit nextK,
              stepProof, mkReflTriple xd yd zd, mkReflTriple x' y' z', mkReflNat nextK]
          curX := x'; curY := y'; curZ := z'; curK := nextK
      let nextTy := mkProjRepTy curX curY curZ curK
      chunks := chunks.push (nextTy, stepProof)
    if curX != 0 || curY % pVal != curZ % pVal then
      throwError "projective scalar multiplication did not reach identity: ({curX}, {curY}, {curZ})"
    let hTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    let mut finalProof := mkAppN (mkConst ``projRep_eq_zero)
      #[pExpr, hpInst, cExpr, pPtExpr, kExpr, mkNatLit kVal, mkNatLit curY, mkNatLit curZ,
        mkReflNat kVal, mkBVar 0, hTrue]
    for i in (List.range chunks.size).reverse do
      let (ty, val) := chunks[i]!
      finalProof := mkApp (mkLambda `h .default ty finalProof) val
    goal.assign finalProof

/-- `[babyJubjubSubgroupOrder] babyJubjubBase8Pt = 0`, kernel-verified via projective steps. -/
theorem babyJubjubSubgroupOrder_nsmul_base8 :
    babyJubjubSubgroupOrder • babyJubjubBase8Pt = 0 := by
  prove_te_nsmul_zero
    21888242871839275222246405745257275088548364400416034343698204186575808495617
    168700
    168696
    5299619240641551281634865583518297030282874472190772894086521144482721001553
    16950150798460657717958625567821834550301663161624707787222815936182638968203
    2736030358979909402780800718157159386076813972158567259200215660948447373041

/-- `babyJubjubBase8` has odd prime order `babyJubjubSubgroupOrder > 2^249`. -/
theorem babyJubjubBase8_hasOddOrderGt :
    babyJubjub.HasOddOrderGt babyJubjubBase8 (2 ^ 249) := by
  have h1 : babyJubjubSubgroupOrder ≠ 2 := by norm_num [babyJubjubSubgroupOrder]
  have h2 : 2 ^ 249 < babyJubjubSubgroupOrder := by norm_num [babyJubjubSubgroupOrder]
  have h3 : babyJubjubBase8Pt ≠ 0 := by
    intro h
    have hx := congrArg (fun q : TEPoint babyJubjub => q.toPair.1) h
    rw [TEPoint.toPair_zero] at hx
    exact absurd hx (by decide)
  exact hasOddOrderGt_of_prime_witness (P := babyJubjubBase8Pt)
    babyJubjubSubgroupOrder_prime h1 h2 h3 babyJubjubSubgroupOrder_nsmul_base8

/-- `[jubjubSubgroupOrder] jubjubBase8Pt = 0`, kernel-verified via projective steps. -/
theorem jubjubSubgroupOrder_nsmul_base8 :
    jubjubSubgroupOrder • jubjubBase8Pt = 0 := by
  prove_te_nsmul_zero
    52435875175126190479447740508185965837690552500527637822603658699938581184513
    52435875175126190479447740508185965837690552500527637822603658699938581184512
    19257038036680949359750312669786877991949435402254120286184196891950884077233
    8076246640662884909881801758704306714034609987455869804520522091855516602923
    13262374693698910701929044844600465831413122818447359594527400194675274060458
    6554484396890773809930967563523245729705921265872317281365359162392183254199

/-- `jubjubBase8` has odd prime order `jubjubSubgroupOrder > 2^249`. -/
theorem jubjubBase8_hasOddOrderGt :
    jubjub.HasOddOrderGt jubjubBase8 (2 ^ 249) := by
  have h1 : jubjubSubgroupOrder ≠ 2 := by
    norm_num [jubjubSubgroupOrder, CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_CARD]
  have h2 : 2 ^ 249 < jubjubSubgroupOrder := by
    norm_num [jubjubSubgroupOrder, CompElliptic.Fields.Jubjub.JUBJUB_SCALAR_CARD]
  have h3 : jubjubBase8Pt ≠ 0 := by
    intro h
    have hx := congrArg (fun q : TEPoint jubjub => q.toPair.1) h
    rw [TEPoint.toPair_zero] at hx
    exact absurd hx (by decide)
  exact hasOddOrderGt_of_prime_witness (P := jubjubBase8Pt)
    jubjubSubgroupOrder_prime h1 h2 h3 jubjubSubgroupOrder_nsmul_base8

end ConcreteBaseOrder

end Specs.TwistedEdwards
