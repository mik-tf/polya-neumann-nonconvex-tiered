import PolyaNeumannNonconvex.OrderedField

/-!
# PolyaNeumannNonconvex.Minorants

Exact rational identities, algebraic non-negativity, sum-of-squares floor
certificates, harmonic amplitude bounds, Taylor-convexity lemmas, and Pareto
convex-combination bounds for the three core trigonometric minorants
over an arbitrary `OrderedField R`:

1. **Pure Non-Negative Degree-3 Rational Minorant `P_3^{+,rat}`:**
   `P_3^{+,rat}(c, s) = (1 - c) * R_2(c, s)` with mean `17/50 = 0.34 > 1/3`,
   double zero at `0`, Cauchy-Schwarz bound `R_2(c, s) >= 1/100 > 0` (hence
   `0 <= P_3^{+,rat}` everywhere on `c^2 + s^2 = 1`), harmonic amplitude bounds
   `r_2^2 < (33/320)^2`, `r_3^2 < (197/4000)^2`, `c_1 = 1501/8000 > 0`, and
   uniform third-derivative bound `|g_3'''| < 5/2`.
2. **Three-Term Degree-2 Pareto Small-Floor Witness `P_2^{fl,rat}` (Zero PO!):**
   `P_2^{fl,rat}(c, s) = (28/125)(1 - c) + (13/125)(1 - c_2) - (24/125) s`
   with mean `41/125 = 0.328`, exact rational `r_2 = 13/125`, and exact
   two-square SOS floor identity
   `P_2^{fl,rat}(c, s) + 18/625 = (8/25)(s - 3/10)^2 + (14/125)(1 - c)^2 >= 0`.
3. **Vaaler Degree-3 Minorant `P_3^V` and Pareto Convex Family `P_3^{(lam)}`:**
   Mean `3/8`, exact Fejer-Riesz SOS floor certification `P_3^V >= -9/100`,
   harmonic amplitude bounds `r_2^V <= 149/1000`, `r_3^V <= 13/200`, convex
   surpluses `+1/2` (`N = 3`) and `+3/5` (`N = 4`), and the Pareto convex
   family `P_3^{(lam)} = (1 - lam) P_3^{+,rat} + lam P_3^V`.
-/

namespace PolyaNeumannNonconvex

section Helpers

variable {R : Type} [OrderedField R]

/-- Convenient rational fraction `p / q` in any `OrderedField R`. -/
def ratF (p q : Nat) : R := ofNatF p / ofNatF q

/-- Double-angle cosine `cos(2t) = 2 c^2 - 1`. -/
def cos2 (c : R) : R := ofNatF 2 * (c * c) - 1

/-- Double-angle sine `sin(2t) = 2 c s`. -/
def sin2 (c s : R) : R := ofNatF 2 * (c * s)

/-- Triple-angle cosine `cos(3t) = 4 c^3 - 3 c`. -/
def cos3 (c : R) : R := ofNatF 4 * (c * c * c) - ofNatF 3 * c

/-- Triple-angle sine `sin(3t) = 3 s - 4 s^3`. -/
def sin3 (s : R) : R := ofNatF 3 * s - ofNatF 4 * (s * s * s)

/-- Exact `ofNatF` addition without unfolding large literals. -/
theorem ofNatF_add_eq (a b c : Nat) (h : a + b = c) : (ofNatF a : R) + ofNatF b = ofNatF c := by
  rw [← ofNatF_add, h]

/-- Exact `ofNatF` multiplication without unfolding large literals. -/
theorem ofNatF_mul_eq (a b c : Nat) (h : a * b = c) : (ofNatF a : R) * ofNatF b = ofNatF c := by
  rw [← ofNatF_mul, h]

theorem cos2_sq_add_sin2_sq {c s : R} (hu : c * c + s * s = 1) :
    cos2 c * cos2 c + sin2 c s * sin2 c s = 1 := by
  unfold cos2 sin2
  have hs2 : s * s = 1 - c * c := by
    have h := congrArg (fun x => x - c * c) hu
    rw [OrderedField.add_comm (c * c) (s * s), add_sub_cancel] at h
    exact h
  have h4 : (ofNatF 4 : R) = ofNatF 2 * ofNatF 2 := (ofNatF_mul_eq 2 2 4 (by decide)).symm
  have hsq1 : (ofNatF 2 * (c * c) - 1) * (ofNatF 2 * (c * c) - 1)
      = ofNatF 4 * (c * c * (c * c)) - ofNatF 4 * (c * c) + 1 := by
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub,
        OrderedField.one_mul, mul_one, mul_one, OrderedField.mul_assoc,
        mul_left_comm (c * c) (ofNatF 2), ← OrderedField.mul_assoc (ofNatF 2),
        ← h4]
    have h22 : ofNatF 2 * (c * c) + ofNatF 2 * (c * c) = ofNatF 4 * (c * c) := by
      rw [← right_distrib, ofNatF_add_eq 2 2 4 (by decide)]
    rw [← h22]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    ac_rfl
  have hsq2 : (ofNatF 2 * (c * s)) * (ofNatF 2 * (c * s))
      = ofNatF 4 * (c * c) - ofNatF 4 * (c * c * (c * c)) := by
    have hcs : (c * s) * (c * s) = (c * c) * (s * s) := by ac_rfl
    have hmul : (ofNatF 2 * (c * s)) * (ofNatF 2 * (c * s))
        = (ofNatF 2 * ofNatF 2) * ((c * s) * (c * s)) := by ac_rfl
    rw [hmul, ← h4, hcs, hs2, left_distrib_sub, mul_one, left_distrib_sub]
  rw [hsq1, hsq2]
  simp only [sub_eq_add_neg]
  have hcancel :
      (ofNatF 4 * (c * c * (c * c)) + -(ofNatF 4 * (c * c)) + 1)
      + (ofNatF 4 * (c * c) + -(ofNatF 4 * (c * c * (c * c))))
      = (ofNatF 4 * (c * c * (c * c)) + -(ofNatF 4 * (c * c * (c * c))))
        + (-(ofNatF 4 * (c * c)) + ofNatF 4 * (c * c)) + 1 := by ac_rfl
  rw [hcancel, add_right_neg, OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add]

/-- Cauchy-Schwarz on the unit circle: `(a*c + b*s)^2 <= a^2 + b^2` when `c^2 + s^2 = 1`. -/
theorem circle_cauchy_schwarz_sq (a b c s : R) (hu : c * c + s * s = 1) :
    (a * c + b * s) * (a * c + b * s) ≤ a * a + b * b := by
  have hid : (a * c + b * s) * (a * c + b * s) + (a * s - b * c) * (a * s - b * c)
      = (a * a + b * b) * (c * c + s * s) := by
    have e1 : (a * c + b * s) * (a * c + b * s)
        = (a * a) * (c * c) + (b * b) * (s * s) + (a * b * c * s + a * b * c * s) := by
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      have p1 : a * c * (a * c) = (a * a) * (c * c) := by ac_rfl
      have p2 : b * s * (b * s) = (b * b) * (s * s) := by ac_rfl
      have p3 : a * c * (b * s) = a * b * c * s := by ac_rfl
      have p4 : b * s * (a * c) = a * b * c * s := by ac_rfl
      rw [p1, p2, p3, p4]; ac_rfl
    have e2 : (a * s - b * c) * (a * s - b * c)
        = (a * a) * (s * s) + (b * b) * (c * c) - (a * b * c * s + a * b * c * s) := by
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub]
      have p1 : a * s * (a * s) = (a * a) * (s * s) := by ac_rfl
      have p2 : b * c * (b * c) = (b * b) * (c * c) := by ac_rfl
      have p3 : a * s * (b * c) = a * b * c * s := by ac_rfl
      have p4 : b * c * (a * s) = a * b * c * s := by ac_rfl
      rw [p1, p2, p3, p4]
      simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [e1, e2, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    have hcan : ((a * a) * (c * c) + (b * b) * (s * s) + (a * b * c * s + a * b * c * s))
        + ((a * a) * (s * s) + (b * b) * (c * c) - (a * b * c * s + a * b * c * s))
        = (a * a) * (c * c) + (a * a) * (s * s) + ((b * b) * (c * c) + (b * b) * (s * s))
          + ((a * b * c * s + a * b * c * s) - (a * b * c * s + a * b * c * s)) := by
      simp only [sub_eq_add_neg]; ac_rfl
    rw [hcan, sub_self, add_zero]
  rw [hu, mul_one] at hid
  have hsq : (0 : R) ≤ (a * s - b * c) * (a * s - b * c) := sq_nonneg _
  have hle := OrderedField.add_le_add_left 0 ((a * s - b * c) * (a * s - b * c))
    ((a * c + b * s) * (a * c + b * s)) hsq
  rw [add_zero, hid] at hle
  exact hle

/-- Completing the square for the Lagrange-remainder Taylor lower bound:
    if `0 < k`, then `g0 - gp^2 / (2*k) <= g0 + gp*u + (k/2)*u^2` for all `u`. -/
theorem taylor_quad_lower_bound {g0 gp k u : R} (hk : (0 : R) < k) :
    g0 - (gp * gp) / (ofNatF 2 * k) ≤ g0 + gp * u + (k / ofNatF 2) * (u * u) := by
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h2kpos : (0 : R) < ofNatF 2 * k := mul_pos h2pos hk
  have h2ne : (ofNatF 2 : R) ≠ 0 := ne_zero_of_pos h2pos
  have hkne : k ≠ 0 := ne_zero_of_pos hk
  have h2kne : ofNatF 2 * k ≠ 0 := ne_zero_of_pos h2kpos
  have hsq : (0 : R) ≤ (k / ofNatF 2) * ((u + gp / k) * (u + gp / k)) :=
    OrderedField.mul_nonneg (le_of_lt (div_pos hk h2pos)) (sq_nonneg _)
  have hid : (g0 + gp * u + (k / ofNatF 2) * (u * u)) - (g0 - (gp * gp) / (ofNatF 2 * k))
      = (k / ofNatF 2) * ((u + gp / k) * (u + gp / k)) := by
    have hexp : (u + gp / k) * (u + gp / k)
        = u * u + ofNatF 2 * (u * (gp / k)) + (gp / k) * (gp / k) := by
      rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      have h2m : ofNatF 2 * (u * (gp / k)) = u * (gp / k) + (gp / k) * u := by
        change (1 + 1) * (u * (gp / k)) = _
        rw [right_distrib, OrderedField.one_mul, OrderedField.mul_comm u (gp / k)]
      rw [h2m]; ac_rfl
    rw [hexp, OrderedField.left_distrib, OrderedField.left_distrib]
    have ht2 : (k / ofNatF 2) * (ofNatF 2 * (u * (gp / k))) = gp * u := by
      calc (k / ofNatF 2) * (ofNatF 2 * (u * (gp / k)))
        _ = ((k / ofNatF 2) * ofNatF 2) * (u * (gp / k)) := by rw [← OrderedField.mul_assoc]
        _ = k * (u * (gp / k)) := by rw [div_mul_cancel k (ofNatF 2) h2ne]
        _ = u * ((gp / k) * k) := by ac_rfl
        _ = u * gp := by rw [div_mul_cancel gp k hkne]
        _ = gp * u := OrderedField.mul_comm u gp
    have ht3 : (k / ofNatF 2) * ((gp / k) * (gp / k)) = (gp * gp) / (ofNatF 2 * k) := by
      rw [div_mul_div gp k gp k hkne hkne, div_mul_div k (ofNatF 2) (gp * gp) (k * k) h2ne (ne_zero_of_pos (mul_pos hk hk))]
      have hnum : k * (gp * gp) = (gp * gp) * k := OrderedField.mul_comm _ _
      have hden : ofNatF 2 * (k * k) = (ofNatF 2 * k) * k := by ac_rfl
      rw [hnum, hden, ← div_mul_div (gp * gp) (ofNatF 2 * k) k k h2kne hkne, div_self k hkne, mul_one]
    rw [ht2, ht3]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan : (g0 + gp * u + (k / ofNatF 2) * (u * u)) + (-g0 + (gp * gp) / (ofNatF 2 * k))
        = (g0 + -g0) + ((k / ofNatF 2) * (u * u) + gp * u + (gp * gp) / (ofNatF 2 * k)) := by ac_rfl
    rw [hcan, add_right_neg, OrderedField.zero_add]
  exact le_of_sub_nonneg (hid ▸ hsq)

/-- Bounds `|c| <= 1` and `|s| <= 1` on the unit circle `c^2 + s^2 = 1`. -/
theorem unit_circle_bounds {c s : R} (hu : c * c + s * s = 1) :
    (-1 ≤ c ∧ c ≤ 1) ∧ (-1 ≤ s ∧ s ≤ 1) := by
  have hc2 : c * c ≤ 1 * 1 := by
    rw [mul_one]
    have hs := sq_nonneg s
    have h := OrderedField.add_le_add_left 0 (s * s) (c * c) hs
    rwa [add_zero, hu] at h
  have hs2 : s * s ≤ 1 * 1 := by
    rw [mul_one]
    have hc := sq_nonneg c
    have h := add_le_add_right hc (s * s)
    rwa [OrderedField.zero_add, hu] at h
  exact ⟨bounds_of_sq_le_sq (le_of_lt zero_lt_one) hc2,
         bounds_of_sq_le_sq (le_of_lt zero_lt_one) hs2⟩

/-- Product bound `|x| <= b` implies `-(a * b) <= a * x <= a * b` for `0 <= a`,
    or `a * x >= -(|a| * b)` for arbitrary signed `a`. -/
theorem signed_mul_ge_neg {a x : R} (hx : -1 ≤ x ∧ x ≤ 1) :
    (0 ≤ a → -a ≤ a * x) ∧ (a ≤ 0 → a ≤ a * x) := by
  constructor
  · intro ha
    have h := mul_le_mul_of_nonneg_left hx.1 ha
    rwa [mul_neg, mul_one] at h
  · intro ha
    have hna : (0 : R) ≤ -a := neg_nonneg_of_nonpos ha
    have h := mul_le_mul_of_nonneg_left hx.2 hna
    rw [mul_one, neg_mul] at h
    have h2 := neg_le_neg h
    rwa [neg_neg, neg_neg] at h2

end Helpers

-- ============================================================================
-- SECTION 1: Pure Non-Negative Degree-3 Rational Minorant P_3^{+,rat}(x) >= 0
-- ============================================================================

section P3PlusRat

variable {R : Type} [OrderedField R]

def p3pMu : R := ratF 17 50
def p3pA1 : R := ratF 11 50
def p3pA2 : R := ratF 1 10
def p3pA3 : R := ratF 1 50
def p3pB1 : R := ratF 37 200
def p3pB2 : R := -(ratF 1 40)
def p3pB3 : R := -(ratF 9 200)

/-- Second factor `R_2(c, s) = 12/25 + (7/25) c + (1/25) c_2 - (23/100) s - (9/100) s_2`. -/
def p3pR2 (c s : R) : R :=
  ratF 12 25 + ratF 7 25 * c + ratF 1 25 * cos2 c
  - ratF 23 100 * s - ratF 9 100 * sin2 c s

/-- Factored form `P_3^{+,rat}(c, s) = (1 - c) * R_2(c, s)`. -/
def p3pFactored (c s : R) : R := (1 - c) * p3pR2 c s

/-- Fourier form `mu_0 - (a_1 c + b_1 s + a_2 c_2 + b_2 s_2 + a_3 c_3 + b_3 s_3)`. -/
def p3pFourier (c s : R) : R :=
  p3pMu - (p3pA1 * c + p3pB1 * s + p3pA2 * cos2 c + p3pB2 * sin2 c s
           + p3pA3 * cos3 c + p3pB3 * sin3 s)

/-- Exact mean `a_1 + a_2 + a_3 = 17/50`. -/
theorem p3p_mean_eq : (p3pA1 : R) + p3pA2 + p3pA3 = p3pMu := by
  unfold p3pA1 p3pA2 p3pA3 p3pMu ratF
  rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

/-- Exact zero value at `t = 0` (`c = 1, s = 0`). -/
theorem p3p_zero_at_zero : p3pFactored (R := R) 1 0 = 0 := by
  unfold p3pFactored
  rw [sub_self, zero_mul]

/-- Exact vanishing derivative at `t = 0`: `b_1 + 2*b_2 + 3*b_3 = 0`. -/
theorem p3p_deriv_zero_at_zero :
    (p3pB1 : R) + ofNatF 2 * p3pB2 + ofNatF 3 * p3pB3 = 0 := by
  unfold p3pB1 p3pB2 p3pB3 ratF
  rw [mul_neg, mul_neg]
  have h2 : (ofNatF 2 : R) * (ofNatF 1 / ofNatF 40) = ofNatF 2 / ofNatF 40 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  have h3 : (ofNatF 3 : R) * (ofNatF 9 / ofNatF 200) = ofNatF 27 / ofNatF 200 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  rw [h2, h3]
  have hsum : (ofNatF 2 / ofNatF 40 : R) + ofNatF 27 / ofNatF 200 = ofNatF 37 / ofNatF 200 := by
    rw [ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [OrderedField.add_assoc, ← neg_add, hsum, add_right_neg]

/-- Exact boundary surplus on smooth weakly convex domains: `4 * (17/50) - 1 = 9/25`. -/
theorem p3p_convex_surplus : ofNatF 4 * (p3pMu : R) - 1 = ratF 9 25 := by
  unfold p3pMu ratF
  have h4 : (ofNatF 4 : R) * (ofNatF 17 / ofNatF 50) = ofNatF 68 / ofNatF 50 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  rw [h4]
  have hadd : (ofNatF 9 / ofNatF 25 : R) + 1 = ofNatF 68 / ofNatF 50 := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 := by
      change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
    rw [h1, ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [← hadd, add_sub_cancel]

/-- Exact algebraic equivalence between the factored form `(1 - c) * R_2(c, s)` and
    the Fourier expansion `p3pFourier c s` on the unit circle `c^2 + s^2 = 1`. -/
theorem p3p_trig_fourier_eq {c s : R} (hu : c * c + s * s = 1) :
    p3pFactored c s = p3pFourier c s := by
  -- Clear denominators by multiplying both sides by 200!
  have h200pos : (0 : R) < ofNatF 200 := ofNatF_pos (by decide)
  have h200ne : (ofNatF 200 : R) ≠ 0 := ne_zero_of_pos h200pos
  suffices h : ofNatF 200 * p3pFactored c s = ofNatF 200 * p3pFourier c s by
    have h2 := congrArg (fun x => OrderedField.inv (ofNatF 200) * x) h
    rwa [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
         inv_mul_cancel (ofNatF 200) h200ne, OrderedField.one_mul, OrderedField.one_mul] at h2
  have hmul200 : ∀ a b k : Nat, 0 < b → a * 200 = k * b →
      (ofNatF 200 : R) * ratF a b = ofNatF k := by
    intro a b k hb heq
    unfold ratF
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, OrderedField.mul_comm (ofNatF 200),
        ← ofNatF_mul, heq, ofNatF_mul, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel (ofNatF b) (ofNatF_ne_zero hb), mul_one]
  -- Evaluate 200 * p3pFactored c s as a polynomial in c, s using s^2 = 1 - c^2:
  have hs2 : s * s = 1 - c * c := by
    have h := congrArg (fun x => x - c * c) hu
    rw [OrderedField.add_comm (c * c) (s * s), add_sub_cancel] at h
    exact h
  have hLHS : ofNatF 200 * p3pFactored c s
      = (1 - c) * (ofNatF 96 + ofNatF 56 * c + ofNatF 8 * cos2 c
                   - ofNatF 46 * s - ofNatF 18 * sin2 c s) := by
    unfold p3pFactored p3pR2
    rw [mul_left_comm (ofNatF 200) (1 - c)]
    congr 1
    simp only [left_distrib_sub, OrderedField.left_distrib, ← OrderedField.mul_assoc]
    rw [hmul200 12 25 96 (by decide) (by decide),
        hmul200 7 25 56 (by decide) (by decide),
        hmul200 1 25 8 (by decide) (by decide),
        hmul200 23 100 46 (by decide) (by decide),
        hmul200 9 100 18 (by decide) (by decide)]
  have hRHS : ofNatF 200 * p3pFourier c s
      = ofNatF 68 - (ofNatF 44 * c + ofNatF 37 * s + ofNatF 20 * cos2 c - ofNatF 5 * sin2 c s
                     + ofNatF 4 * cos3 c - ofNatF 9 * sin3 s) := by
    unfold p3pFourier p3pMu p3pA1 p3pA2 p3pA3 p3pB1 p3pB2 p3pB3
    simp only [left_distrib_sub, OrderedField.left_distrib, mul_neg, neg_mul, ← OrderedField.mul_assoc]
    rw [hmul200 17 50 68 (by decide) (by decide),
        hmul200 11 50 44 (by decide) (by decide),
        hmul200 37 200 37 (by decide) (by decide),
        hmul200 1 10 20 (by decide) (by decide),
        hmul200 1 40 5 (by decide) (by decide),
        hmul200 1 50 4 (by decide) (by decide),
        hmul200 9 200 9 (by decide) (by decide)]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
  rw [hLHS, hRHS]
  -- Expand both sides in terms of monomials 1, c, c^2, c^3, s, c*s, c^2*s!
  -- Using cos2 c = 2 c^2 - 1, sin2 c s = 2 c s, cos3 c = 4 c^3 - 3 c,
  -- and sin3 s = 3 s - 4 s*(1 - c^2) = 4 c^2 s - s!
  have hsin3 : sin3 s = ofNatF 4 * (c * c * s) - s := by
    unfold sin3
    have hs3 : s * s * s = (s * s) * s := rfl
    rw [hs3, hs2, right_distrib_sub, OrderedField.one_mul, left_distrib_sub]
    have h43 : (ofNatF 4 : R) * s = ofNatF 3 * s + s := by
      have : (ofNatF 4 : R) = ofNatF 3 + ofNatF 1 := by rw [← ofNatF_add]
      rw [this, right_distrib, ofNatF_one, OrderedField.one_mul]
    rw [h43]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan : ofNatF 3 * s + (-(ofNatF 3 * s) + -s + ofNatF 4 * (c * c * s))
        = (ofNatF 3 * s + -(ofNatF 3 * s)) + (ofNatF 4 * (c * c * s) + -s) := by ac_rfl
    rw [hcan, add_right_neg, OrderedField.zero_add]
  -- Rewrite LHS polynomial:
  -- Inside bracket: 96 + 56 c + 8(2c^2 - 1) - 46 s - 18(2cs) = 88 + 56 c + 16 c^2 - 46 s - 36 cs
  have hBr : (ofNatF 96 : R) + ofNatF 56 * c + ofNatF 8 * cos2 c - ofNatF 46 * s - ofNatF 18 * sin2 c s
      = ofNatF 88 + ofNatF 56 * c + ofNatF 16 * (c * c) - ofNatF 46 * s - ofNatF 36 * (c * s) := by
    unfold cos2 sin2
    rw [left_distrib_sub, mul_one, ← OrderedField.mul_assoc (ofNatF 8), ofNatF_mul_eq 8 2 16 (by decide),
        ← OrderedField.mul_assoc (ofNatF 18), ofNatF_mul_eq 18 2 36 (by decide)]
    have h96 : (ofNatF 96 : R) = ofNatF 88 + ofNatF 8 := (ofNatF_add_eq 88 8 96 (by decide)).symm
    rw [h96]
    simp only [sub_eq_add_neg]
    have hcan : ofNatF 88 + ofNatF 8 + ofNatF 56 * c + (ofNatF 16 * (c * c) + -(ofNatF 8))
        + -(ofNatF 46 * s) + -(ofNatF 36 * (c * s))
        = (ofNatF 8 + -(ofNatF 8)) + (ofNatF 88 + ofNatF 56 * c + ofNatF 16 * (c * c)
          + -(ofNatF 46 * s) + -(ofNatF 36 * (c * s))) := by ac_rfl
    rw [hcan, add_right_neg, OrderedField.zero_add]
  rw [hBr]
  -- Multiply by (1 - c):
  have hLHS_poly : (1 - c) * (ofNatF 88 + ofNatF 56 * c + ofNatF 16 * (c * c)
                              - ofNatF 46 * s - ofNatF 36 * (c * s))
      = ofNatF 88 - ofNatF 32 * c - ofNatF 40 * (c * c) - ofNatF 16 * (c * c * c)
        - ofNatF 46 * s + ofNatF 10 * (c * s) + ofNatF 36 * (c * c * s) := by
    rw [right_distrib_sub, OrderedField.one_mul]
    simp only [left_distrib_sub, OrderedField.left_distrib]
    have e1 : c * (ofNatF 88) = ofNatF 88 * c := OrderedField.mul_comm _ _
    have e2 : c * (ofNatF 56 * c) = ofNatF 56 * (c * c) := by ac_rfl
    have e3 : c * (ofNatF 16 * (c * c)) = ofNatF 16 * (c * c * c) := by ac_rfl
    have e4 : c * (ofNatF 46 * s) = ofNatF 46 * (c * s) := by ac_rfl
    have e5 : c * (ofNatF 36 * (c * s)) = ofNatF 36 * (c * c * s) := by ac_rfl
    rw [e1, e2, e3, e4, e5]
    have h88c : (ofNatF 88 : R) * c = ofNatF 56 * c + ofNatF 32 * c := by
      rw [← right_distrib, ofNatF_add_eq 56 32 88 (by decide)]
    have h56c2 : (ofNatF 56 : R) * (c * c) = ofNatF 16 * (c * c) + ofNatF 40 * (c * c) := by
      rw [← right_distrib, ofNatF_add_eq 16 40 56 (by decide)]
    have h46cs : (ofNatF 46 : R) * (c * s) = ofNatF 36 * (c * s) + ofNatF 10 * (c * s) := by
      rw [← right_distrib, ofNatF_add_eq 36 10 46 (by decide)]
    rw [h88c, h56c2, h46cs]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        (ofNatF 88 + ofNatF 56 * c + ofNatF 16 * (c * c) + -(ofNatF 46 * s) + -(ofNatF 36 * (c * s)))
        + (-(ofNatF 56 * c) + -(ofNatF 32 * c) + (-(ofNatF 16 * (c * c)) + -(ofNatF 40 * (c * c)))
           + -(ofNatF 16 * (c * c * c)) + (ofNatF 36 * (c * s) + ofNatF 10 * (c * s))
           + ofNatF 36 * (c * c * s))
        = (ofNatF 56 * c + -(ofNatF 56 * c))
          + (ofNatF 16 * (c * c) + -(ofNatF 16 * (c * c)))
          + (-(ofNatF 36 * (c * s)) + ofNatF 36 * (c * s))
          + (ofNatF 88 + -(ofNatF 32 * c) + -(ofNatF 40 * (c * c)) + -(ofNatF 16 * (c * c * c))
             + -(ofNatF 46 * s) + ofNatF 10 * (c * s) + ofNatF 36 * (c * c * s)) := by ac_rfl
    rw [hcan, add_right_neg, add_right_neg, OrderedField.add_left_neg,
        OrderedField.zero_add, OrderedField.zero_add, OrderedField.zero_add]
  -- Now rewrite RHS polynomial:
  have hRHS_poly :
      ofNatF 68 - (ofNatF 44 * c + ofNatF 37 * s + ofNatF 20 * cos2 c - ofNatF 5 * sin2 c s
                   + ofNatF 4 * cos3 c - ofNatF 9 * sin3 s)
      = ofNatF 88 - ofNatF 32 * c - ofNatF 40 * (c * c) - ofNatF 16 * (c * c * c)
        - ofNatF 46 * s + ofNatF 10 * (c * s) + ofNatF 36 * (c * c * s) := by
    rw [hsin3]
    unfold cos2 sin2 cos3
    simp only [left_distrib_sub, mul_one]
    rw [← OrderedField.mul_assoc (ofNatF 20), ofNatF_mul_eq 20 2 40 (by decide),
        ← OrderedField.mul_assoc (ofNatF 5), ofNatF_mul_eq 5 2 10 (by decide),
        ← OrderedField.mul_assoc (ofNatF 4) (ofNatF 4), ofNatF_mul_eq 4 4 16 (by decide),
        ← OrderedField.mul_assoc (ofNatF 4) (ofNatF 3), ofNatF_mul_eq 4 3 12 (by decide),
        ← OrderedField.mul_assoc (ofNatF 9), ofNatF_mul_eq 9 4 36 (by decide)]
    have h68 : (ofNatF 68 : R) + ofNatF 20 = ofNatF 88 := ofNatF_add_eq 68 20 88 (by decide)
    have h44 : (ofNatF 44 : R) * c = ofNatF 32 * c + ofNatF 12 * c := by
      rw [← right_distrib, ofNatF_add_eq 32 12 44 (by decide)]
    have h46 : (ofNatF 37 : R) * s + ofNatF 9 * s = ofNatF 46 * s := by
      rw [← right_distrib, ofNatF_add_eq 37 9 46 (by decide)]
    rw [h44]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        ofNatF 68 + (-(ofNatF 32 * c) + -(ofNatF 12 * c) + -(ofNatF 37 * s)
        + (-(ofNatF 40 * (c * c)) + ofNatF 20) + ofNatF 10 * (c * s)
        + (-(ofNatF 16 * (c * c * c)) + ofNatF 12 * c)
        + (ofNatF 36 * (c * c * s) + -(ofNatF 9 * s)))
        = (ofNatF 68 + ofNatF 20)
          + (-(ofNatF 12 * c) + ofNatF 12 * c)
          + -(ofNatF 37 * s + ofNatF 9 * s)
          + (-(ofNatF 32 * c) + -(ofNatF 40 * (c * c)) + -(ofNatF 16 * (c * c * c))
             + ofNatF 10 * (c * s) + ofNatF 36 * (c * c * s)) := by
      rw [neg_add]; ac_rfl
    rw [hcan, h68, OrderedField.add_left_neg, h46, add_zero]
    ac_rfl
  rw [hLHS_poly, hRHS_poly]

/-- **One-line Cauchy-Schwarz Positivity of `R_2(c, s) >= 1/100 > 0`:**
    Since `28^2 + 23^2 = 1313 <= 37^2` and `4^2 + 9^2 = 97 <= 10^2`,
    `R_2(c, s) >= 48/100 - 37/100 - 10/100 = 1/100 > 0` everywhere on `c^2 + s^2 = 1`. -/
theorem p3p_R2_ge_one_hundredth {c s : R} (hu : c * c + s * s = 1) :
    ratF 1 100 ≤ p3pR2 c s := by
  have hcs1 : (ratF 28 100 * c + (-(ratF 23 100)) * s) * (ratF 28 100 * c + (-(ratF 23 100)) * s)
      ≤ ratF 37 100 * ratF 37 100 := by
    have h1 := circle_cauchy_schwarz_sq (ratF 28 100) (-(ratF 23 100)) c s hu
    rw [neg_mul_neg] at h1
    apply OrderedField.le_trans h1
    unfold ratF
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hu2 : cos2 c * cos2 c + sin2 c s * sin2 c s = 1 := cos2_sq_add_sin2_sq hu
  have hcs2 : (ratF 4 100 * cos2 c + (-(ratF 9 100)) * sin2 c s)
              * (ratF 4 100 * cos2 c + (-(ratF 9 100)) * sin2 c s)
      ≤ ratF 10 100 * ratF 10 100 := by
    have h2 := circle_cauchy_schwarz_sq (ratF 4 100) (-(ratF 9 100)) (cos2 c) (sin2 c s) hu2
    rw [neg_mul_neg] at h2
    apply OrderedField.le_trans h2
    unfold ratF
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hb1 : -(ratF 37 100) ≤ ratF 28 100 * c + -(ratF 23 100) * s :=
    (bounds_of_sq_le_sq (div_nonneg (ofNatF_nonneg 37) (ofNatF_pos (by decide))) hcs1).1
  have hb2 : -(ratF 10 100) ≤ ratF 4 100 * cos2 c + -(ratF 9 100) * sin2 c s :=
    (bounds_of_sq_le_sq (div_nonneg (ofNatF_nonneg 10) (ofNatF_pos (by decide))) hcs2).1
  have hsum := add_le_add hb1 hb2
  have htot := OrderedField.add_le_add_left _ _ (ratF 48 100) hsum
  have hEqL : (ratF 48 100 : R) + (-(ratF 37 100) + -(ratF 10 100)) = ratF 1 100 := by
    unfold ratF
    have h48 : (ofNatF 1 / ofNatF 100 : R) + (ofNatF 37 / ofNatF 100 + ofNatF 10 / ofNatF 100)
        = ofNatF 48 / ofNatF 100 := by
      rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← h48, ← neg_add, OrderedField.add_assoc, add_right_neg, add_zero]
  have hEqR : (ratF 48 100 : R)
      + ((ratF 28 100 * c + -(ratF 23 100) * s) + (ratF 4 100 * cos2 c + -(ratF 9 100) * sin2 c s))
      = p3pR2 c s := by
    unfold p3pR2 ratF
    have e48 : (ofNatF 48 / ofNatF 100 : R) = ofNatF 12 / ofNatF 25 :=
      ofNatF_div_eq (by decide) (by decide) (by decide)
    have e28 : (ofNatF 28 / ofNatF 100 : R) = ofNatF 7 / ofNatF 25 :=
      ofNatF_div_eq (by decide) (by decide) (by decide)
    have e4 : (ofNatF 4 / ofNatF 100 : R) = ofNatF 1 / ofNatF 25 :=
      ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [e48, e28, e4]
    simp only [sub_eq_add_neg, neg_mul]; ac_rfl
  rw [hEqL] at htot
  rw [hEqR] at htot
  exact htot

/-- **Global Non-Negativity of `P_3^{+,rat}`:** `0 <= P_3^{+,rat}(c, s)` for all `c^2 + s^2 = 1`. -/
theorem p3p_nonneg {c s : R} (hu : c * c + s * s = 1) :
    (0 : R) ≤ p3pFactored c s := by
  unfold p3pFactored
  have hc1 : (0 : R) ≤ 1 - c := sub_nonneg_of_le (unit_circle_bounds hu).1.2
  have hr2 : (0 : R) ≤ p3pR2 c s :=
    OrderedField.le_trans (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (by decide)))
      (p3p_R2_ge_one_hundredth hu)
  exact OrderedField.mul_nonneg hc1 hr2

/-- Certified rational upper bounds on harmonic amplitudes `r_2, r_3` of `P_3^{+,rat}`:
    `a_2^2 + b_2^2 < (33/320)^2`, `a_3^2 + b_3^2 < (197/4000)^2`, and `c_1 = 1501/8000 > 0`. -/
theorem p3p_harmonic_bounds :
    ((p3pA2 : R) * p3pA2 + p3pB2 * p3pB2 < ratF 33 320 * ratF 33 320)
    ∧ ((p3pA3 : R) * p3pA3 + p3pB3 * p3pB3 < ratF 197 4000 * ratF 197 4000)
    ∧ ((p3pMu : R) - ratF 33 320 - ratF 197 4000 = ratF 1501 8000)
    ∧ ((0 : R) < ratF 1501 8000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold p3pA2 p3pB2 ratF; rw [neg_mul_neg]
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold p3pA3 p3pB3 ratF; rw [neg_mul_neg]
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold p3pMu ratF
    have hadd : (ofNatF 1501 / ofNatF 8000 : R) + (ofNatF 33 / ofNatF 320 + ofNatF 197 / ofNatF 4000)
        = ofNatF 17 / ofNatF 50 := by
      rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hadd]
    simp only [sub_eq_add_neg]
    have hcan : (ofNatF 1501 / ofNatF 8000 + (ofNatF 33 / ofNatF 320 + ofNatF 197 / ofNatF 4000) : R)
        + -(ofNatF 33 / ofNatF 320) + -(ofNatF 197 / ofNatF 4000)
        = ofNatF 1501 / ofNatF 8000
          + (ofNatF 33 / ofNatF 320 + -(ofNatF 33 / ofNatF 320))
          + (ofNatF 197 / ofNatF 4000 + -(ofNatF 197 / ofNatF 4000)) := by ac_rfl
    rw [hcan, add_right_neg, add_right_neg, add_zero, add_zero]
  · unfold ratF; exact div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))

/-- Certified uniform third-derivative bound for `g_3(t) = t/(2pi) - P_3^{+,rat}(t)`:
    `a_1^2 + b_1^2 < (29/100)^2` and `29/100 + 8*(33/320) + 27*(197/4000) < 5/2`. -/
theorem p3p_third_deriv_bound :
    ((p3pA1 : R) * p3pA1 + p3pB1 * p3pB1 < ratF 29 100 * ratF 29 100)
    ∧ ((ratF 29 100 : R) + ofNatF 8 * ratF 33 320 + ofNatF 27 * ratF 197 4000 < ratF 5 2) := by
  constructor
  · unfold p3pA1 p3pB1 ratF
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold ratF
    have h8 : (ofNatF 8 : R) * (ofNatF 33 / ofNatF 320) = ofNatF 264 / ofNatF 320 := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    have h27 : (ofNatF 27 : R) * (ofNatF 197 / ofNatF 4000) = ofNatF 5319 / ofNatF 4000 := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h8, h27, ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)

/-- Strict ordering of the three anchor intervals `[t_j - delta_j, t_j + delta_j]`
    inside `(0, 2*pi)` for `t_1 = 21/25, t_2 = 68/25, t_3 = 17/4`. -/
theorem p3p_anchor_intervals_ordered {piVal : R} (hpi : ratF 3141592 1000000 ≤ piVal) :
    ((0 : R) < ratF 21 25 - ratF 1 50)
    ∧ ((ratF 21 25 : R) + ratF 1 50 < ratF 68 25 - ratF 1 20)
    ∧ ((ratF 68 25 : R) + ratF 1 20 < ratF 17 4 - ratF 1 20)
    ∧ ((ratF 17 4 : R) + ratF 1 20 < ofNatF 2 * piVal) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ratF; apply sub_pos_of_lt; exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold ratF
    apply lt_of_sub_pos
    have hrew : (ofNatF 68 / ofNatF 25 - ofNatF 1 / ofNatF 20 : R)
        - (ofNatF 21 / ofNatF 25 + ofNatF 1 / ofNatF 50)
        = ofNatF 68 / ofNatF 25 - (ofNatF 21 / ofNatF 25 + (ofNatF 1 / ofNatF 50 + ofNatF 1 / ofNatF 20)) := by
      simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]; apply sub_pos_of_lt
    rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold ratF
    apply lt_of_sub_pos
    have hrew : (ofNatF 17 / ofNatF 4 - ofNatF 1 / ofNatF 20 : R)
        - (ofNatF 68 / ofNatF 25 + ofNatF 1 / ofNatF 20)
        = ofNatF 17 / ofNatF 4 - (ofNatF 68 / ofNatF 25 + (ofNatF 1 / ofNatF 20 + ofNatF 1 / ofNatF 20)) := by
      simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]; apply sub_pos_of_lt
    rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · have h2pi : ofNatF 2 * ratF 3141592 1000000 ≤ ofNatF 2 * piVal :=
      mul_le_mul_of_nonneg_left hpi (ofNatF_nonneg 2)
    apply lt_of_lt_of_le _ h2pi
    unfold ratF
    have h2 : (ofNatF 2 : R) * (ofNatF 3141592 / ofNatF 1000000) = ofNatF 6283184 / ofNatF 1000000 := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h2, ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)

end P3PlusRat

-- ============================================================================
-- SECTION 2: Three-Term Degree-2 Pareto Witness P_2^{fl,rat} (Zero PO!)
-- ============================================================================

section P2FloorRat

variable {R : Type} [OrderedField R]

def p2flMu : R := ratF 41 125
def p2flA1 : R := ratF 28 125
def p2flA2 : R := ratF 13 125
def p2flB1 : R := ratF 24 125
def p2flFloor : R := ratF 18 625

/-- `P_2^{fl,rat}(c, s) = (28/125)(1 - c) + (13/125)(1 - cos2 c) - (24/125) s`. -/
def p2fl (c s : R) : R :=
  p2flA1 * (1 - c) + p2flA2 * (1 - cos2 c) - p2flB1 * s

theorem p2fl_mean_eq : (p2flA1 : R) + p2flA2 = p2flMu := by
  unfold p2flA1 p2flA2 p2flMu ratF
  rw [ofNatF_div_add (by decide) (by decide)]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

theorem p2fl_zero_at_zero : p2fl (R := R) 1 0 = 0 := by
  unfold p2fl cos2
  have hc2 : (ofNatF 2 : R) * (1 * 1) - 1 = 1 := by
    rw [mul_one, mul_one]; change (1 + 1) - 1 = 1; rw [add_sub_cancel]
  rw [hc2, sub_self, mul_zero, mul_zero, mul_zero, add_zero, sub_self]

theorem p2fl_convex_surplus : ofNatF 4 * (p2flMu : R) - 1 = ratF 39 125 := by
  unfold p2flMu ratF
  have h4 : (ofNatF 4 : R) * (ofNatF 41 / ofNatF 125) = ofNatF 164 / ofNatF 125 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  rw [h4]
  have hadd : (ofNatF 39 / ofNatF 125 : R) + 1 = ofNatF 164 / ofNatF 125 := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 := by
      change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
    rw [h1, ofNatF_div_add (by decide) (by decide)]
  rw [← hadd, add_sub_cancel]

/-- **Exact Two-Square SOS Identity for `P_2^{fl,rat}`:**
    `P_2^{fl,rat}(c, s) + 18/625 = (8/25)*(s - 3/10)^2 + (14/125)*(1 - c)^2` on `c^2 + s^2 = 1`. -/
theorem p2fl_two_square_identity {c s : R} (hu : c * c + s * s = 1) :
    p2fl c s + p2flFloor
      = ratF 8 25 * ((s - ratF 3 10) * (s - ratF 3 10))
        + ratF 14 125 * ((1 - c) * (1 - c)) := by
  have h625pos : (0 : R) < ofNatF 625 := ofNatF_pos (by decide)
  have h625ne : (ofNatF 625 : R) ≠ 0 := ne_zero_of_pos h625pos
  suffices h : ofNatF 625 * (p2fl c s + p2flFloor)
      = ofNatF 625 * (ratF 8 25 * ((s - ratF 3 10) * (s - ratF 3 10))
                      + ratF 14 125 * ((1 - c) * (1 - c))) by
    have h2 := congrArg (fun x => OrderedField.inv (ofNatF 625) * x) h
    rwa [← OrderedField.mul_assoc, ← OrderedField.mul_assoc,
         inv_mul_cancel (ofNatF 625) h625ne, OrderedField.one_mul, OrderedField.one_mul] at h2
  have hmul625 : ∀ a b k : Nat, 0 < b → a * 625 = k * b →
      (ofNatF 625 : R) * ratF a b = ofNatF k := by
    intro a b k hb heq
    unfold ratF
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, OrderedField.mul_comm (ofNatF 625),
        ← ofNatF_mul, heq, ofNatF_mul, OrderedField.mul_assoc,
        OrderedField.mul_inv_cancel (ofNatF b) (ofNatF_ne_zero hb), mul_one]
  have hs2 : s * s = 1 - c * c := by
    have h := congrArg (fun x => x - c * c) hu
    rw [OrderedField.add_comm (c * c) (s * s), add_sub_cancel] at h
    exact h
  -- LHS * 625 = 140*(1 - c) + 65*(2 - 2 c^2) - 120*s + 18 = 288 - 140 c - 130 c^2 - 120 s
  have hLHS : ofNatF 625 * (p2fl c s + p2flFloor)
      = ofNatF 288 - ofNatF 140 * c - ofNatF 130 * (c * c) - ofNatF 120 * s := by
    unfold p2fl p2flA1 p2flA2 p2flB1 p2flFloor cos2
    rw [OrderedField.left_distrib, left_distrib_sub, OrderedField.left_distrib,
        ← OrderedField.mul_assoc (ofNatF 625), hmul625 28 125 140 (by decide) (by decide),
        ← OrderedField.mul_assoc (ofNatF 625), hmul625 13 125 65 (by decide) (by decide),
        ← OrderedField.mul_assoc (ofNatF 625), hmul625 24 125 120 (by decide) (by decide),
        hmul625 18 625 18 (by decide) (by decide)]
    have h1mc2 : (1 : R) - (ofNatF 2 * (c * c) - 1) = ofNatF 2 - ofNatF 2 * (c * c) := by
      have h2 : (ofNatF 2 : R) = 1 + 1 := rfl
      rw [h2]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [h1mc2, left_distrib_sub, left_distrib_sub, mul_one,
        ← OrderedField.mul_assoc (ofNatF 65), ofNatF_mul_eq 65 2 130 (by decide)]
    have h288 : (ofNatF 140 : R) + ofNatF 130 + ofNatF 18 = ofNatF 288 := by
      rw [ofNatF_add_eq 140 130 270 (by decide), ofNatF_add_eq 270 18 288 (by decide)]
    rw [← h288]
    simp only [sub_eq_add_neg]; ac_rfl
  -- RHS * 625 = 200*(s^2 - 6/10 s + 9/100) + 70*(1 - 2c + c^2)
  have hRHS : ofNatF 625 * (ratF 8 25 * ((s - ratF 3 10) * (s - ratF 3 10))
                            + ratF 14 125 * ((1 - c) * (1 - c)))
      = ofNatF 288 - ofNatF 140 * c - ofNatF 130 * (c * c) - ofNatF 120 * s := by
    rw [OrderedField.left_distrib,
        ← OrderedField.mul_assoc (ofNatF 625) (ratF 8 25),
        ← OrderedField.mul_assoc (ofNatF 625) (ratF 14 125),
        hmul625 8 25 200 (by decide) (by decide),
        hmul625 14 125 70 (by decide) (by decide)]
    have hsq1 : ofNatF 200 * ((s - ratF 3 10) * (s - ratF 3 10))
        = ofNatF 200 * (1 - c * c) - ofNatF 120 * s + ofNatF 18 := by
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub, hs2]
      simp only [left_distrib_sub]
      have hm1 : ofNatF 200 * (s * ratF 3 10) = ofNatF 60 * s := by
        unfold ratF
        rw [OrderedField.mul_comm s, ← OrderedField.mul_assoc, div_eq_mul_inv,
            ← OrderedField.mul_assoc, ofNatF_mul_eq 200 3 600 (by decide)]
        have h200 : (ofNatF 600 : R) = ofNatF 60 * ofNatF 10 := (ofNatF_mul_eq 60 10 600 (by decide)).symm
        rw [h200, OrderedField.mul_assoc (ofNatF 60),
            OrderedField.mul_inv_cancel (ofNatF 10) (ofNatF_ne_zero (by decide)), mul_one]
      have hm2 : ofNatF 200 * (ratF 3 10 * s) = ofNatF 60 * s := by
        rw [OrderedField.mul_comm (ratF 3 10) s]; exact hm1
      have hm3 : (ofNatF 200 : R) * (ratF 3 10 * ratF 3 10) = ofNatF 18 := by
        unfold ratF
        rw [ofNatF_div_mul (by decide) (by decide), div_eq_mul_inv,
            ← OrderedField.mul_assoc, ofNatF_mul_eq 200 9 1800 (by decide)]
        have h1800 : (ofNatF 1800 : R) = ofNatF 18 * ofNatF 100 := (ofNatF_mul_eq 18 100 1800 (by decide)).symm
        rw [h1800, OrderedField.mul_assoc, OrderedField.mul_inv_cancel (ofNatF 100) (ofNatF_ne_zero (by decide)), mul_one]
      rw [hm1, hm2, hm3]
      have h120 : (ofNatF 60 : R) * s + ofNatF 60 * s = ofNatF 120 * s := by
        rw [← right_distrib, ofNatF_add_eq 60 60 120 (by decide)]
      rw [← h120]
      simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    have hsq2 : ofNatF 70 * ((1 - c) * (1 - c))
        = ofNatF 70 - ofNatF 140 * c + ofNatF 70 * (c * c) := by
      rw [right_distrib_sub, left_distrib_sub, OrderedField.one_mul]
      simp only [left_distrib_sub, mul_one]
      have h140 : (ofNatF 70 : R) * c + ofNatF 70 * c = ofNatF 140 * c := by
        rw [← right_distrib, ofNatF_add_eq 70 70 140 (by decide)]
      rw [← h140]
      simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hsq1, hsq2, left_distrib_sub, mul_one]
    have h200c2 : (ofNatF 200 : R) * (c * c) = ofNatF 130 * (c * c) + ofNatF 70 * (c * c) := by
      rw [← right_distrib, ofNatF_add_eq 130 70 200 (by decide)]
    have h288 : (ofNatF 200 : R) + ofNatF 18 + ofNatF 70 = ofNatF 288 := by
      rw [ofNatF_add_eq 200 18 218 (by decide), ofNatF_add_eq 218 70 288 (by decide)]
    rw [h200c2]
    simp only [sub_eq_add_neg, neg_add]
    have hcan :
        (ofNatF 200 + (-(ofNatF 130 * (c * c)) + -(ofNatF 70 * (c * c))) + -(ofNatF 120 * s) + ofNatF 18)
        + (ofNatF 70 + -(ofNatF 140 * c) + ofNatF 70 * (c * c))
        = (ofNatF 200 + ofNatF 18 + ofNatF 70)
          + (-(ofNatF 70 * (c * c)) + ofNatF 70 * (c * c))
          + (-(ofNatF 140 * c) + -(ofNatF 130 * (c * c)) + -(ofNatF 120 * s)) := by ac_rfl
    rw [hcan, h288, OrderedField.add_left_neg, add_zero]
    ac_rfl
  rw [hLHS, hRHS]

/-- **Certified Global Floor for `P_2^{fl,rat}`:** `-18/625 <= P_2^{fl,rat}(c, s)` for all `c^2 + s^2 = 1`. -/
theorem p2fl_ge_neg_floor {c s : R} (hu : c * c + s * s = 1) :
    -p2flFloor ≤ p2fl c s := by
  have h0 : (0 : R) ≤ p2fl c s + p2flFloor := by
    rw [p2fl_two_square_identity hu]
    exact add_nonneg
      (OrderedField.mul_nonneg (div_nonneg (ofNatF_nonneg 8) (ofNatF_pos (by decide))) (sq_nonneg _))
      (OrderedField.mul_nonneg (div_nonneg (ofNatF_nonneg 14) (ofNatF_pos (by decide))) (sq_nonneg _))
  have h1 := add_le_add_right h0 (-p2flFloor)
  rwa [OrderedField.zero_add, OrderedField.add_assoc, add_right_neg, add_zero] at h1

theorem p2fl_c1_gt_neg_floor : -(p2flFloor : R) < p2flMu - p2flA2 := by
  have heq : (p2flMu : R) - p2flA2 = p2flA1 := by rw [← p2fl_mean_eq, add_sub_cancel]
  rw [heq]
  have hp1 : (0 : R) < p2flA1 := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  have hnf : -(p2flFloor : R) ≤ 0 := by
    have h := neg_le_neg (div_nonneg (R := R) (ofNatF_nonneg 18) (ofNatF_pos (n := 625) (by decide)))
    rwa [neg_zero] at h
  exact lt_of_le_of_lt hnf hp1

theorem p2fl_third_deriv_bound :
    ((p2flA1 : R) * p2flA1 + p2flB1 * p2flB1 < ratF 37 125 * ratF 37 125)
    ∧ ((ratF 37 125 : R) + ofNatF 8 * p2flA2 < ratF 6 5) := by
  constructor
  · unfold p2flA1 p2flB1 ratF
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold p2flA2 ratF
    have h8 : (ofNatF 8 : R) * (ofNatF 13 / ofNatF 125) = ofNatF 104 / ofNatF 125 := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h8, ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)

theorem p2fl_anchor_intervals_ordered {piVal : R} (hpi : ratF 3141592 1000000 ≤ piVal) :
    ((0 : R) < ratF 37 20 - ratF 1 20)
    ∧ ((ratF 37 20 : R) + ratF 1 20 < ofNatF 4 - ratF 1 20)
    ∧ ((ofNatF 4 : R) + ratF 1 20 < ofNatF 2 * piVal) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ratF; apply sub_pos_of_lt; exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · unfold ratF
    apply lt_of_sub_pos
    have h4 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (ne_zero_of_pos zero_lt_one)
        rwa [OrderedField.one_mul] at h
      rw [this, mul_one]
    have hrew : (ofNatF 4 - ofNatF 1 / ofNatF 20 : R) - (ofNatF 37 / ofNatF 20 + ofNatF 1 / ofNatF 20)
        = ofNatF 4 / ofNatF 1 - (ofNatF 37 / ofNatF 20 + (ofNatF 1 / ofNatF 20 + ofNatF 1 / ofNatF 20)) := by
      rw [← h4]; simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rw [hrew]; apply sub_pos_of_lt
    rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · have h2pi : ofNatF 2 * ratF 3141592 1000000 ≤ ofNatF 2 * piVal :=
      mul_le_mul_of_nonneg_left hpi (ofNatF_nonneg 2)
    apply lt_of_lt_of_le _ h2pi
    unfold ratF
    have h4 : (ofNatF 4 : R) = ofNatF 4 / ofNatF 1 := by
      rw [ofNatF_one, div_eq_mul_inv]
      have : OrderedField.inv (1 : R) = 1 := by
        have h := OrderedField.mul_inv_cancel (1 : R) (ne_zero_of_pos zero_lt_one)
        rwa [OrderedField.one_mul] at h
      rw [this, mul_one]
    have h2 : (ofNatF 2 : R) * (ofNatF 3141592 / ofNatF 1000000) = ofNatF 6283184 / ofNatF 1000000 := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h4, h2, ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)

end P2FloorRat

-- ============================================================================
-- SECTION 3: Vaaler P_3^V Fejer-Riesz SOS Floor & Pareto Convex Family
-- ============================================================================

section VaalerAndPareto

variable {R : Type} [OrderedField R]

def vaaler3Mu : R := ratF 3 8
def vaaler3A1 : R := ratF 3 16
def vaaler3A2 : R := ratF 1 8
def vaaler3A3 : R := ratF 1 16
def vaaler3Floor : R := ratF 9 100
def vaaler4Mu : R := ratF 2 5

/-- Exact rational approximation `199/2500` to `1/(4*pi)`. -/
def inv4piRat : R := ratF 199 2500

/-- Rationalized Vaaler `P_3^V` with `1/(4*pi)` replaced by `199/2500`. -/
def vaaler3Rat (c s : R) : R :=
  vaaler3Mu
  - (vaaler3A1 * c + (inv4piRat + ratF 3 16) * s
     + vaaler3A2 * cos2 c + inv4piRat * sin2 c s
     + vaaler3A3 * cos3 c + (inv4piRat - ratF 1 16) * sin3 s)

/-- Exact Vaaler `P_3^V` parameterized by `p0 = 1/(4*pi)`. -/
def vaaler3Exact (p0 c s : R) : R :=
  vaaler3Mu
  - (vaaler3A1 * c + (p0 + ratF 3 16) * s
     + vaaler3A2 * cos2 c + p0 * sin2 c s
     + vaaler3A3 * cos3 c + (p0 - ratF 1 16) * sin3 s)

theorem vaaler3_mean_eq : (vaaler3A1 : R) + vaaler3A2 + vaaler3A3 = vaaler3Mu := by
  unfold vaaler3A1 vaaler3A2 vaaler3A3 vaaler3Mu ratF
  rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
  exact ofNatF_div_eq (by decide) (by decide) (by decide)

theorem vaaler3_convex_surplus : ofNatF 4 * (vaaler3Mu : R) - 1 = ratF 1 2 := by
  unfold vaaler3Mu ratF
  have h4 : (ofNatF 4 : R) * (ofNatF 3 / ofNatF 8) = ofNatF 12 / ofNatF 8 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  rw [h4]
  have hadd : (ofNatF 1 / ofNatF 2 : R) + 1 = ofNatF 12 / ofNatF 8 := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 := by
      change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
    rw [h1, ofNatF_div_add (by decide) (by decide)]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rw [← hadd, add_sub_cancel]

theorem vaaler4_convex_surplus : ofNatF 4 * (vaaler4Mu : R) - 1 = ratF 3 5 := by
  unfold vaaler4Mu ratF
  have h4 : (ofNatF 4 : R) * (ofNatF 2 / ofNatF 5) = ofNatF 8 / ofNatF 5 := by
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  rw [h4]
  have hadd : (ofNatF 3 / ofNatF 5 : R) + 1 = ofNatF 8 / ofNatF 5 := by
    have h1 : (1 : R) = ofNatF 1 / ofNatF 1 := by
      change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
    rw [h1, ofNatF_div_add (by decide) (by decide)]
  rw [← hadd, add_sub_cancel]

/-- Real and imaginary parts of the Fejer-Riesz polynomial
    `q_r(e^{it}) = 29/500 + (39/250 + 9/500 i) e^{it} + (163/500 + 13/100 i) e^{2it}
                  + (-67/125 + 73/500 i) e^{3it}`. -/
def frRe (c s : R) : R :=
  ratF 29 500 + (ratF 78 500 * c - ratF 9 500 * s)
  + (ratF 163 500 * cos2 c - ratF 65 500 * sin2 c s)
  + (-(ratF 268 500) * cos3 c - ratF 73 500 * sin3 s)

def frIm (c s : R) : R :=
  (ratF 78 500 * s + ratF 9 500 * c)
  + (ratF 163 500 * sin2 c s + ratF 65 500 * cos2 c)
  + (-(ratF 268 500) * sin3 s + ratF 73 500 * cos3 c)

/-- Exact trigonometric multiplication identities on `c^2 + s^2 = 1` used by the
    Fejer-Riesz expansion `|q_r(e^{it})|^2`. -/
theorem trig_prod_identities {c s : R} (hu : c * c + s * s = 1) :
    (c * cos2 c + s * sin2 c s = c)
    ∧ (cos2 c * cos3 c + sin2 c s * sin3 s = c)
    ∧ (c * cos3 c + s * sin3 s = cos2 c)
    ∧ (sin2 c s * c - cos2 c * s = s)
    ∧ (sin3 s * cos2 c - cos3 c * sin2 c s = s)
    ∧ (sin3 s * c - cos3 c * s = sin2 c s)
    ∧ (cos3 c * cos3 c + sin3 s * sin3 s = 1) := by
  have hs2 : s * s = 1 - c * c := by
    have h := congrArg (fun x => x - c * c) hu
    rw [OrderedField.add_comm (c * c) (s * s), add_sub_cancel] at h
    exact h
  have h1 : c * cos2 c + s * sin2 c s = c := by
    unfold cos2 sin2
    rw [left_distrib_sub, mul_one]
    have e1 : s * (ofNatF 2 * (c * s)) = ofNatF 2 * (c * (s * s)) := by ac_rfl
    have e2 : c * (ofNatF 2 * (c * c)) = ofNatF 2 * (c * (c * c)) := by ac_rfl
    rw [e1, e2, hs2, left_distrib_sub, mul_one, left_distrib_sub]
    have h2c : (ofNatF 2 : R) * c = c + c := by
      change (1 + 1) * c = c + c; rw [right_distrib, OrderedField.one_mul]
    rw [h2c]
    simp only [sub_eq_add_neg]
    have hcan : (ofNatF 2 * (c * (c * c)) + -c) + (c + c + -(ofNatF 2 * (c * (c * c))))
        = (ofNatF 2 * (c * (c * c)) + -(ofNatF 2 * (c * (c * c)))) + (-c + c) + c := by ac_rfl
    rw [hcan, add_right_neg, OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add]
  have h4 : sin2 c s * c - cos2 c * s = s := by
    unfold cos2 sin2
    rw [right_distrib_sub, OrderedField.one_mul]
    have e1 : ofNatF 2 * (c * s) * c = ofNatF 2 * (c * c * s) := by ac_rfl
    have e2 : ofNatF 2 * (c * c) * s = ofNatF 2 * (c * c * s) := by ac_rfl
    rw [e1, e2]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
  have h3 : c * cos3 c + s * sin3 s = cos2 c := by
    unfold cos3 sin3 cos2
    rw [left_distrib_sub, left_distrib_sub]
    have e1 : c * (ofNatF 4 * (c * c * c)) = ofNatF 4 * ((c * c) * (c * c)) := by ac_rfl
    have e2 : c * (ofNatF 3 * c) = ofNatF 3 * (c * c) := by ac_rfl
    have e3 : s * (ofNatF 3 * s) = ofNatF 3 * (s * s) := by ac_rfl
    have e4 : s * (ofNatF 4 * (s * s * s)) = ofNatF 4 * ((s * s) * (s * s)) := by ac_rfl
    rw [e1, e2, e3, e4, hs2]
    have hsq : (1 - c * c) * (1 - c * c) = 1 - ofNatF 2 * (c * c) + (c * c) * (c * c) := by
      rw [right_distrib_sub, left_distrib_sub, left_distrib_sub, OrderedField.one_mul, OrderedField.one_mul, mul_one]
      have h2m : ofNatF 2 * (c * c) = c * c + c * c := by
        change (1 + 1) * (c * c) = _; rw [right_distrib, OrderedField.one_mul]
      rw [h2m]; simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rw [hsq, left_distrib_sub, mul_one, OrderedField.left_distrib, left_distrib_sub, mul_one,
        ← OrderedField.mul_assoc (ofNatF 4) (ofNatF 2), ofNatF_mul_eq 4 2 8 (by decide)]
    have h8 : (ofNatF 8 : R) = ofNatF 6 + ofNatF 2 := (ofNatF_add_eq 6 2 8 (by decide)).symm
    have h6 : (ofNatF 3 : R) * (c * c) + ofNatF 3 * (c * c) = ofNatF 6 * (c * c) := by
      rw [← right_distrib, ofNatF_add_eq 3 3 6 (by decide)]
    have h34 : (ofNatF 3 : R) + -(ofNatF 4) = -1 := by
      have h43 : (ofNatF 4 : R) = ofNatF 3 + 1 := rfl
      rw [h43, neg_add, ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
    rw [h8, right_distrib]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        (ofNatF 4 * ((c * c) * (c * c)) + -(ofNatF 3 * (c * c)))
        + ((ofNatF 3 + -(ofNatF 3 * (c * c)))
           + (-(ofNatF 4) + (ofNatF 6 * (c * c) + ofNatF 2 * (c * c))
              + -(ofNatF 4 * ((c * c) * (c * c)))))
        = (ofNatF 4 * ((c * c) * (c * c)) + -(ofNatF 4 * ((c * c) * (c * c))))
          + (-(ofNatF 3 * (c * c) + ofNatF 3 * (c * c)) + ofNatF 6 * (c * c))
          + (ofNatF 3 + -(ofNatF 4))
          + ofNatF 2 * (c * c) := by rw [neg_add]; ac_rfl
    rw [hcan, h6, h34, add_right_neg, OrderedField.add_left_neg,
        OrderedField.zero_add, OrderedField.zero_add, OrderedField.add_comm]
  have h6 : sin3 s * c - cos3 c * s = sin2 c s := by
    unfold sin3 cos3 sin2
    rw [right_distrib_sub, right_distrib_sub]
    have e1 : ofNatF 3 * s * c = ofNatF 3 * (c * s) := by ac_rfl
    have e2 : ofNatF 4 * (s * s * s) * c = ofNatF 4 * ((s * s) * (c * s)) := by ac_rfl
    have e3 : ofNatF 4 * (c * c * c) * s = ofNatF 4 * ((c * c) * (c * s)) := by ac_rfl
    have e4 : ofNatF 3 * c * s = ofNatF 3 * (c * s) := by ac_rfl
    rw [e1, e2, e3, e4, hs2, right_distrib_sub, OrderedField.one_mul, left_distrib_sub]
    have h6c : (ofNatF 3 : R) + ofNatF 3 = ofNatF 4 + ofNatF 2 := by rw [← ofNatF_add, ← ofNatF_add]
    have h6cs : (ofNatF 3 : R) * (c * s) + ofNatF 3 * (c * s)
        = ofNatF 4 * (c * s) + ofNatF 2 * (c * s) := by
      rw [← right_distrib, h6c, right_distrib]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        (ofNatF 3 * (c * s) + (-(ofNatF 4 * (c * s)) + ofNatF 4 * (c * c * (c * s))))
        + (-(ofNatF 4 * (c * c * (c * s))) + ofNatF 3 * (c * s))
        = (ofNatF 3 * (c * s) + ofNatF 3 * (c * s)) + -(ofNatF 4 * (c * s))
          + (ofNatF 4 * (c * c * (c * s)) + -(ofNatF 4 * (c * c * (c * s)))) := by ac_rfl
    rw [hcan, h6cs, add_right_neg, add_zero, OrderedField.add_comm (ofNatF 4 * (c * s)),
        OrderedField.add_assoc, add_right_neg, add_zero]
  -- Derive cos3^2 + sin3^2 = 1 and the remaining two from h1, h3, h4, h6!
  have hu2 : cos2 c * cos2 c + sin2 c s * sin2 c s = 1 := cos2_sq_add_sin2_sq hu
  -- Notice (c * cos3 + s * sin3)^2 + (sin3 * c - cos3 * s)^2 = (c^2 + s^2)(cos3^2 + sin3^2)
  have h7 : cos3 c * cos3 c + sin3 s * sin3 s = 1 := by
    have hid : (c * cos3 c + s * sin3 s) * (c * cos3 c + s * sin3 s)
        + (sin3 s * c - cos3 c * s) * (sin3 s * c - cos3 c * s)
        = (c * c + s * s) * (cos3 c * cos3 c + sin3 s * sin3 s) := by
      have e1 : (c * cos3 c + s * sin3 s) * (c * cos3 c + s * sin3 s)
          = (c * c) * (cos3 c * cos3 c) + (s * s) * (sin3 s * sin3 s)
            + (c * s * cos3 c * sin3 s + c * s * cos3 c * sin3 s) := by
        rw [right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
        have p1 : c * cos3 c * (c * cos3 c) = (c * c) * (cos3 c * cos3 c) := by ac_rfl
        have p2 : s * sin3 s * (s * sin3 s) = (s * s) * (sin3 s * sin3 s) := by ac_rfl
        have p3 : c * cos3 c * (s * sin3 s) = c * s * cos3 c * sin3 s := by ac_rfl
        have p4 : s * sin3 s * (c * cos3 c) = c * s * cos3 c * sin3 s := by ac_rfl
        rw [p1, p2, p3, p4]; ac_rfl
      have e2 : (sin3 s * c - cos3 c * s) * (sin3 s * c - cos3 c * s)
          = (c * c) * (sin3 s * sin3 s) + (s * s) * (cos3 c * cos3 c)
            - (c * s * cos3 c * sin3 s + c * s * cos3 c * sin3 s) := by
        rw [right_distrib_sub, left_distrib_sub, left_distrib_sub]
        have p1 : sin3 s * c * (sin3 s * c) = (c * c) * (sin3 s * sin3 s) := by ac_rfl
        have p2 : cos3 c * s * (cos3 c * s) = (s * s) * (cos3 c * cos3 c) := by ac_rfl
        have p3 : sin3 s * c * (cos3 c * s) = c * s * cos3 c * sin3 s := by ac_rfl
        have p4 : cos3 c * s * (sin3 s * c) = c * s * cos3 c * sin3 s := by ac_rfl
        rw [p1, p2, p3, p4]
        simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
      rw [e1, e2, right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
      have hcan : ((c * c) * (cos3 c * cos3 c) + (s * s) * (sin3 s * sin3 s)
                   + (c * s * cos3 c * sin3 s + c * s * cos3 c * sin3 s))
          + ((c * c) * (sin3 s * sin3 s) + (s * s) * (cos3 c * cos3 c)
             - (c * s * cos3 c * sin3 s + c * s * cos3 c * sin3 s))
          = (c * c) * (cos3 c * cos3 c) + (c * c) * (sin3 s * sin3 s)
            + ((s * s) * (cos3 c * cos3 c) + (s * s) * (sin3 s * sin3 s))
            + ((c * s * cos3 c * sin3 s + c * s * cos3 c * sin3 s)
               - (c * s * cos3 c * sin3 s + c * s * cos3 c * sin3 s)) := by
        simp only [sub_eq_add_neg]; ac_rfl
      rw [hcan, sub_self, add_zero]
    rw [h3, h6, hu2, hu, OrderedField.one_mul] at hid
    exact hid.symm
  -- From h3 and h6, cos3 = c*cos2 - s*sin2 and sin3 = s*cos2 + c*sin2!
  have hcos3_add : cos3 c = c * cos2 c - s * sin2 c s := by
    have := congrArg (fun x => c * x) h3
    have h2 := congrArg (fun x => s * x) h6
    have hcomb : c * (c * cos3 c + s * sin3 s) - s * (sin3 s * c - cos3 c * s)
        = (c * c + s * s) * cos3 c := by
      rw [OrderedField.left_distrib, left_distrib_sub, right_distrib]
      have p1 : c * (c * cos3 c) = (c * c) * cos3 c := by ac_rfl
      have p2 : c * (s * sin3 s) = c * s * sin3 s := by ac_rfl
      have p3 : s * (sin3 s * c) = c * s * sin3 s := by ac_rfl
      have p4 : s * (cos3 c * s) = (s * s) * cos3 c := by ac_rfl
      rw [p1, p2, p3, p4]
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      have hcan : ((c * c) * cos3 c + c * s * sin3 s) + (-(c * s * sin3 s) + (s * s) * cos3 c)
          = (c * s * sin3 s + -(c * s * sin3 s)) + ((c * c) * cos3 c + (s * s) * cos3 c) := by ac_rfl
      rw [hcan, add_right_neg, OrderedField.zero_add]
    rw [h3, h6, hu, OrderedField.one_mul] at hcomb
    exact hcomb.symm
  have hsin3_add : sin3 s = s * cos2 c + c * sin2 c s := by
    have hcomb : s * (c * cos3 c + s * sin3 s) + c * (sin3 s * c - cos3 c * s)
        = (c * c + s * s) * sin3 s := by
      rw [OrderedField.left_distrib, left_distrib_sub, right_distrib]
      have p1 : s * (c * cos3 c) = c * s * cos3 c := by ac_rfl
      have p2 : s * (s * sin3 s) = (s * s) * sin3 s := by ac_rfl
      have p3 : c * (sin3 s * c) = (c * c) * sin3 s := by ac_rfl
      have p4 : c * (cos3 c * s) = c * s * cos3 c := by ac_rfl
      rw [p1, p2, p3, p4]
      simp only [sub_eq_add_neg]
      have hcan : (c * s * cos3 c + (s * s) * sin3 s) + ((c * c) * sin3 s + -(c * s * cos3 c))
          = (c * s * cos3 c + -(c * s * cos3 c)) + ((c * c) * sin3 s + (s * s) * sin3 s) := by ac_rfl
      rw [hcan, add_right_neg, OrderedField.zero_add]
    rw [h3, h6, hu, OrderedField.one_mul] at hcomb
    exact hcomb.symm
  have h2 : cos2 c * cos3 c + sin2 c s * sin3 s = c := by
    rw [hcos3_add, hsin3_add, left_distrib_sub, OrderedField.left_distrib]
    have p1 : cos2 c * (c * cos2 c) = (cos2 c * cos2 c) * c := by ac_rfl
    have p2 : cos2 c * (s * sin2 c s) = s * cos2 c * sin2 c s := by ac_rfl
    have p3 : sin2 c s * (s * cos2 c) = s * cos2 c * sin2 c s := by ac_rfl
    have p4 : sin2 c s * (c * sin2 c s) = (sin2 c s * sin2 c s) * c := by ac_rfl
    rw [p1, p2, p3, p4]
    simp only [sub_eq_add_neg]
    have hcan : ((cos2 c * cos2 c) * c + -(s * cos2 c * sin2 c s))
        + (s * cos2 c * sin2 c s + (sin2 c s * sin2 c s) * c)
        = (-(s * cos2 c * sin2 c s) + s * cos2 c * sin2 c s)
          + ((cos2 c * cos2 c + sin2 c s * sin2 c s) * c) := by rw [right_distrib]; ac_rfl
    rw [hcan, OrderedField.add_left_neg, OrderedField.zero_add, hu2, OrderedField.one_mul]
  have h5 : sin3 s * cos2 c - cos3 c * sin2 c s = s := by
    rw [hcos3_add, hsin3_add, right_distrib, right_distrib_sub]
    have p1 : s * cos2 c * cos2 c = (cos2 c * cos2 c) * s := by ac_rfl
    have p2 : c * sin2 c s * cos2 c = c * cos2 c * sin2 c s := by ac_rfl
    have p3 : c * cos2 c * sin2 c s = c * cos2 c * sin2 c s := rfl
    have p4 : s * sin2 c s * sin2 c s = (sin2 c s * sin2 c s) * s := by ac_rfl
    rw [p1, p2, p4]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan : ((cos2 c * cos2 c) * s + c * cos2 c * sin2 c s)
        + (-(c * cos2 c * sin2 c s) + (sin2 c s * sin2 c s) * s)
        = (c * cos2 c * sin2 c s + -(c * cos2 c * sin2 c s))
          + ((cos2 c * cos2 c + sin2 c s * sin2 c s) * s) := by rw [right_distrib]; ac_rfl
    rw [hcan, add_right_neg, OrderedField.zero_add, hu2, OrderedField.one_mul]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- General algebraic expansion of `|q_0 + q_1 z + q_2 z^2 + q_3 z^3|^2` on `z = c + i s`
    with `c^2 + s^2 = 1`: equals its exact trigonometric Fourier series! -/
theorem fejer_riesz_deg3_expand (a0 a1 b1 a2 b2 a3 b3 c s : R) (hu : c * c + s * s = 1) :
    let re := a0 + (a1 * c - b1 * s) + (a2 * cos2 c - b2 * sin2 c s) + (a3 * cos3 c - b3 * sin3 s)
    let im := (a1 * s + b1 * c) + (a2 * sin2 c s + b2 * cos2 c) + (a3 * sin3 s + b3 * cos3 c)
    re * re + im * im
      = (a0 * a0 + a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2 + a3 * a3 + b3 * b3)
        + ofNatF 2 * (a1 * a0 + a2 * a1 + b2 * b1 + a3 * a2 + b3 * b2) * c
        - ofNatF 2 * (b1 * a0 + (b2 * a1 - a2 * b1) + (b3 * a2 - a3 * b2)) * s
        + ofNatF 2 * (a2 * a0 + a3 * a1 + b3 * b1) * cos2 c
        - ofNatF 2 * (b2 * a0 + (b3 * a1 - a3 * b1)) * sin2 c s
        + ofNatF 2 * (a3 * a0) * cos3 c
        - ofNatF 2 * (b3 * a0) * sin3 s := by
  intro re im
  -- Write z_k = (x_k, y_k) where (x_0, y_0) = (a0, 0),
  -- (x_1, y_1) = (a1 c - b1 s, a1 s + b1 c), etc., and expand |sum z_k|^2 = sum |z_k|^2 + 2 sum_{j>k} Re(z_j conj(z_k))!
  let x0 : R := a0; let y0 : R := 0
  let x1 : R := a1 * c - b1 * s; let y1 : R := a1 * s + b1 * c
  let x2 : R := a2 * cos2 c - b2 * sin2 c s; let y2 : R := a2 * sin2 c s + b2 * cos2 c
  let x3 : R := a3 * cos3 c - b3 * sin3 s; let y3 : R := a3 * sin3 s + b3 * cos3 c
  have hre : re = x0 + x1 + x2 + x3 := rfl
  have him : im = y0 + y1 + y2 + y3 := by
    change _ = 0 + y1 + y2 + y3; rw [OrderedField.zero_add]
  -- Helper: (x_j x_k + y_j y_k) for each pair
  have hu2 := cos2_sq_add_sin2_sq hu
  have ht := trig_prod_identities hu
  have hpair : ∀ p q r t u v : R,
      (p * u - q * v) * (r * u - t * v) + (p * v + q * u) * (r * v + t * u)
      = (p * r + q * t) * (u * u + v * v) := by
    intro p q r t u v
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib]
    have e1 : p * u * (r * u) = p * r * (u * u) := by ac_rfl
    have e2 : p * u * (t * v) = p * t * u * v := by ac_rfl
    have e3 : q * v * (r * u) = q * r * u * v := by ac_rfl
    have e4 : q * v * (t * v) = q * t * (v * v) := by ac_rfl
    have e5 : p * v * (r * v) = p * r * (v * v) := by ac_rfl
    have e6 : p * v * (t * u) = p * t * u * v := by ac_rfl
    have e7 : q * u * (r * v) = q * r * u * v := by ac_rfl
    have e8 : q * u * (t * u) = q * t * (u * u) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        (p * r * (u * u) + -(p * t * u * v) + (-(q * r * u * v) + q * t * (v * v)))
        + (p * r * (v * v) + p * t * u * v + (q * r * u * v + q * t * (u * u)))
        = (-(p * t * u * v) + p * t * u * v) + (-(q * r * u * v) + q * r * u * v)
          + (p * r * (u * u) + p * r * (v * v) + (q * t * (u * u) + q * t * (v * v))) := by ac_rfl
    rw [hcan, OrderedField.add_left_neg, OrderedField.add_left_neg, OrderedField.zero_add, OrderedField.zero_add]
  have hcross : ∀ p q r t u1 v1 u2 v2 : R,
      (p * u1 - q * v1) * (r * u2 - t * v2) + (p * v1 + q * u1) * (r * v2 + t * u2)
      = (p * r + q * t) * (u1 * u2 + v1 * v2) - (q * r - p * t) * (v1 * u2 - u1 * v2) := by
    intro p q r t u1 v1 u2 v2
    rw [right_distrib_sub, left_distrib_sub, left_distrib_sub,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        right_distrib, OrderedField.left_distrib, OrderedField.left_distrib,
        right_distrib_sub, left_distrib_sub, left_distrib_sub]
    have p1 : p * u1 * (r * u2) = p * r * (u1 * u2) := by ac_rfl
    have p2 : p * u1 * (t * v2) = p * t * (u1 * v2) := by ac_rfl
    have p3 : q * v1 * (r * u2) = q * r * (v1 * u2) := by ac_rfl
    have p4 : q * v1 * (t * v2) = q * t * (v1 * v2) := by ac_rfl
    have p5 : p * v1 * (r * v2) = p * r * (v1 * v2) := by ac_rfl
    have p6 : p * v1 * (t * u2) = p * t * (v1 * u2) := by ac_rfl
    have p7 : q * u1 * (r * v2) = q * r * (u1 * v2) := by ac_rfl
    have p8 : q * u1 * (t * u2) = q * t * (u1 * u2) := by ac_rfl
    rw [p1, p2, p3, p4, p5, p6, p7, p8]
    simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  -- Now expand (x0+x1+x2+x3)^2 + (y0+y1+y2+y3)^2 = sum_i (x_i^2+y_i^2) + 2 sum_{j>i} (x_j x_i + y_j y_i)
  have h4sq : ∀ u0 u1 u2 u3 : R,
      (u0 + u1 + u2 + u3) * (u0 + u1 + u2 + u3)
      = (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3)
        + ofNatF 2 * (u1 * u0 + u2 * u1 + u3 * u2 + u2 * u0 + u3 * u1 + u3 * u0) := by
    intro u0 u1 u2 u3
    have h2 : ∀ z : R, ofNatF 2 * z = z + z := fun z => by
      change (1 + 1) * z = z + z; rw [right_distrib, OrderedField.one_mul]
    simp only [right_distrib, OrderedField.left_distrib, h2]
    have c10 : u0 * u1 = u1 * u0 := OrderedField.mul_comm _ _
    have c20 : u0 * u2 = u2 * u0 := OrderedField.mul_comm _ _
    have c30 : u0 * u3 = u3 * u0 := OrderedField.mul_comm _ _
    have c21 : u1 * u2 = u2 * u1 := OrderedField.mul_comm _ _
    have c31 : u1 * u3 = u3 * u1 := OrderedField.mul_comm _ _
    have c32 : u2 * u3 = u3 * u2 := OrderedField.mul_comm _ _
    rw [c10, c20, c30, c21, c31, c32]; ac_rfl
  rw [hre, him, h4sq x0 x1 x2 x3, h4sq y0 y1 y2 y3]
  have hcombine :
      ((x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3)
       + ofNatF 2 * (x1 * x0 + x2 * x1 + x3 * x2 + x2 * x0 + x3 * x1 + x3 * x0))
      + ((y0 * y0 + y1 * y1 + y2 * y2 + y3 * y3)
         + ofNatF 2 * (y1 * y0 + y2 * y1 + y3 * y2 + y2 * y0 + y3 * y1 + y3 * y0))
      = ((x0 * x0 + y0 * y0) + (x1 * x1 + y1 * y1) + (x2 * x2 + y2 * y2) + (x3 * x3 + y3 * y3))
        + ofNatF 2 * ((x1 * x0 + y1 * y0) + (x2 * x1 + y2 * y1) + (x3 * x2 + y3 * y2)
                      + (x2 * x0 + y2 * y0) + (x3 * x1 + y3 * y1) + (x3 * x0 + y3 * y0)) := by
    simp only [OrderedField.left_distrib]; ac_rfl
  rw [hcombine]
  -- Evaluate each diagonal and off-diagonal dot product!
  have d0 : x0 * x0 + y0 * y0 = a0 * a0 := by show a0 * a0 + 0 * 0 = a0 * a0; rw [mul_zero, add_zero]
  have d1 : x1 * x1 + y1 * y1 = a1 * a1 + b1 * b1 := by
    have h := hpair a1 b1 a1 b1 c s; rw [hu, mul_one] at h; exact h
  have d2 : x2 * x2 + y2 * y2 = a2 * a2 + b2 * b2 := by
    have h := hpair a2 b2 a2 b2 (cos2 c) (sin2 c s); rw [hu2, mul_one] at h; exact h
  have d3 : x3 * x3 + y3 * y3 = a3 * a3 + b3 * b3 := by
    have h := hpair a3 b3 a3 b3 (cos3 c) (sin3 s); rw [ht.2.2.2.2.2.2, mul_one] at h; exact h
  have o10 : x1 * x0 + y1 * y0 = (a1 * a0) * c - (b1 * a0) * s := by
    show (a1 * c - b1 * s) * a0 + (a1 * s + b1 * c) * 0 = _
    rw [mul_zero, add_zero, right_distrib_sub]; congr 1 <;> ac_rfl
  have o20 : x2 * x0 + y2 * y0 = (a2 * a0) * cos2 c - (b2 * a0) * sin2 c s := by
    show (a2 * cos2 c - b2 * sin2 c s) * a0 + (a2 * sin2 c s + b2 * cos2 c) * 0 = _
    rw [mul_zero, add_zero, right_distrib_sub]; congr 1 <;> ac_rfl
  have o30 : x3 * x0 + y3 * y0 = (a3 * a0) * cos3 c - (b3 * a0) * sin3 s := by
    show (a3 * cos3 c - b3 * sin3 s) * a0 + (a3 * sin3 s + b3 * cos3 c) * 0 = _
    rw [mul_zero, add_zero, right_distrib_sub]; congr 1 <;> ac_rfl
  have o21 : x2 * x1 + y2 * y1 = (a2 * a1 + b2 * b1) * c - (b2 * a1 - a2 * b1) * s := by
    have h := hcross a2 b2 a1 b1 (cos2 c) (sin2 c s) c s
    have hcomm : cos2 c * c + sin2 c s * s = c := by
      rw [OrderedField.mul_comm (cos2 c) c, OrderedField.mul_comm (sin2 c s) s]; exact ht.1
    rw [hcomm, ht.2.2.2.1] at h; exact h
  have o32 : x3 * x2 + y3 * y2 = (a3 * a2 + b3 * b2) * c - (b3 * a2 - a3 * b2) * s := by
    have h := hcross a3 b3 a2 b2 (cos3 c) (sin3 s) (cos2 c) (sin2 c s)
    have hcomm : cos3 c * cos2 c + sin3 s * sin2 c s = c := by
      rw [OrderedField.mul_comm (cos3 c), OrderedField.mul_comm (sin3 s)]; exact ht.2.1
    rw [hcomm, ht.2.2.2.2.1] at h; exact h
  have o31 : x3 * x1 + y3 * y1 = (a3 * a1 + b3 * b1) * cos2 c - (b3 * a1 - a3 * b1) * sin2 c s := by
    have h := hcross a3 b3 a1 b1 (cos3 c) (sin3 s) c s
    have hcomm : cos3 c * c + sin3 s * s = cos2 c := by
      rw [OrderedField.mul_comm (cos3 c), OrderedField.mul_comm (sin3 s)]; exact ht.2.2.1
    rw [hcomm, ht.2.2.2.2.2.1] at h; exact h
  rw [d0, d1, d2, d3, o10, o21, o32, o20, o31, o30]
  simp only [OrderedField.left_distrib, right_distrib,
             sub_eq_add_neg, neg_add, neg_neg, mul_neg, neg_mul, OrderedField.mul_assoc]
  ac_rfl

/-- **Exact Fejer-Riesz SOS Lower Bound for `vaaler3Rat`:**
    `vaaler3Rat c s + 9/100 >= 71/50000` everywhere on `c^2 + s^2 = 1`. -/
theorem vaaler3Rat_ge_neg_nine_hundredths_plus_margin {c s : R} (hu : c * c + s * s = 1) :
    ratF 71 50000 ≤ vaaler3Rat c s + vaaler3Floor := by
  have hfejer := fejer_riesz_deg3_expand
    (ratF 29 500) (ratF 78 500) (ratF 9 500) (ratF 163 500) (ratF 65 500)
    (-(ratF 268 500)) (ratF 73 500) c s hu
  have hqnn : (0 : R) ≤ frRe c s * frRe c s + frIm c s * frIm c s :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  -- Compute exact rational coefficients of |q_r|^2 (denominators 250000):
  have h500 : ∀ a b : Nat, (ofNatF a / ofNatF 500 : R) * (ofNatF b / ofNatF 500)
      = ofNatF (a * b) / ofNatF 250000 := by
    intro a b; rw [ofNatF_div_mul (by decide) (by decide)]
  have hadd250 : ∀ a b : Nat, (ofNatF a / ofNatF 250000 : R) + ofNatF b / ofNatF 250000
      = ofNatF (a + b) / ofNatF 250000 := by
    intro a b; rw [← add_div, ← ofNatF_add]
  have hmul2 : ∀ a b : Nat, (ofNatF 2 : R) * (ofNatF a / ofNatF b) = ofNatF (2 * a) / ofNatF b := by
    intro a b; rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
  have hc0 : (ratF 29 500 : R) * ratF 29 500 + ratF 78 500 * ratF 78 500 + ratF 9 500 * ratF 9 500
      + ratF 163 500 * ratF 163 500 + ratF 65 500 * ratF 65 500
      + (-(ratF 268 500)) * (-(ratF 268 500)) + ratF 73 500 * ratF 73 500
      = ratF 114953 250000 := by
    unfold ratF; rw [neg_mul_neg]
    simp only [h500, hadd250]
  have h_a1 : (ofNatF 2 : R) * (ratF 78 500 * ratF 29 500 + ratF 163 500 * ratF 78 500
      + ratF 65 500 * ratF 9 500 + (-(ratF 268 500)) * ratF 163 500 + ratF 73 500 * ratF 65 500)
      = -(ratF 46756 250000) := by
    unfold ratF; rw [neg_mul]
    have heq : (ofNatF 78 / ofNatF 500 : R) * (ofNatF 29 / ofNatF 500)
        + (ofNatF 163 / ofNatF 500) * (ofNatF 78 / ofNatF 500)
        + (ofNatF 65 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
        + (ofNatF 73 / ofNatF 500) * (ofNatF 65 / ofNatF 500)
        + ofNatF 23378 / ofNatF 250000
        = (ofNatF 268 / ofNatF 500) * (ofNatF 163 / ofNatF 500) := by
      simp only [h500, hadd250]
    have hsub : (ofNatF 78 / ofNatF 500 : R) * (ofNatF 29 / ofNatF 500)
        + (ofNatF 163 / ofNatF 500) * (ofNatF 78 / ofNatF 500)
        + (ofNatF 65 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
        + -((ofNatF 268 / ofNatF 500) * (ofNatF 163 / ofNatF 500))
        + (ofNatF 73 / ofNatF 500) * (ofNatF 65 / ofNatF 500)
        = -(ofNatF 23378 / ofNatF 250000) := by
      rw [← heq]; simp only [neg_add]
      have hcan :
          ((ofNatF 78 / ofNatF 500 : R) * (ofNatF 29 / ofNatF 500)
           + (ofNatF 163 / ofNatF 500) * (ofNatF 78 / ofNatF 500)
           + (ofNatF 65 / ofNatF 500) * (ofNatF 9 / ofNatF 500))
          + (-(ofNatF 78 / ofNatF 500 * (ofNatF 29 / ofNatF 500))
             + -(ofNatF 163 / ofNatF 500 * (ofNatF 78 / ofNatF 500))
             + -(ofNatF 65 / ofNatF 500 * (ofNatF 9 / ofNatF 500))
             + -(ofNatF 73 / ofNatF 500 * (ofNatF 65 / ofNatF 500))
             + -(ofNatF 23378 / ofNatF 250000))
          + (ofNatF 73 / ofNatF 500) * (ofNatF 65 / ofNatF 500)
          = ((ofNatF 78 / ofNatF 500 * (ofNatF 29 / ofNatF 500) + -(ofNatF 78 / ofNatF 500 * (ofNatF 29 / ofNatF 500)))
             + (ofNatF 163 / ofNatF 500 * (ofNatF 78 / ofNatF 500) + -(ofNatF 163 / ofNatF 500 * (ofNatF 78 / ofNatF 500)))
             + (ofNatF 65 / ofNatF 500 * (ofNatF 9 / ofNatF 500) + -(ofNatF 65 / ofNatF 500 * (ofNatF 9 / ofNatF 500)))
             + (ofNatF 73 / ofNatF 500 * (ofNatF 65 / ofNatF 500) + -(ofNatF 73 / ofNatF 500 * (ofNatF 65 / ofNatF 500))))
            + -(ofNatF 23378 / ofNatF 250000) := by ac_rfl
      rw [hcan, add_right_neg, add_right_neg, add_right_neg, add_right_neg,
          add_zero, add_zero, add_zero, OrderedField.zero_add]
    rw [hsub, mul_neg, hmul2]
  have h_b1 : (ofNatF 2 : R) * (ratF 9 500 * ratF 29 500
      + (ratF 65 500 * ratF 78 500 - ratF 163 500 * ratF 9 500)
      + (ratF 73 500 * ratF 163 500 - (-(ratF 268 500)) * ratF 65 500))
      = ratF 66366 250000 := by
    unfold ratF; rw [neg_mul, sub_eq_add_neg (ofNatF 73 / ofNatF 500 * _), neg_neg]
    have hsub : (ofNatF 65 / ofNatF 500 : R) * (ofNatF 78 / ofNatF 500)
        - (ofNatF 163 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
        = ofNatF 3603 / ofNatF 250000 := by
      have ha : (ofNatF 3603 / ofNatF 250000 : R) + (ofNatF 163 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
          = (ofNatF 65 / ofNatF 500) * (ofNatF 78 / ofNatF 500) := by
        simp only [h500, hadd250]
      rw [← ha, add_sub_cancel]
    rw [hsub]
    simp only [h500, hadd250]
    rw [hmul2]
  have h_a2 : (ofNatF 2 : R) * (ratF 163 500 * ratF 29 500 + (-(ratF 268 500)) * ratF 78 500
      + ratF 73 500 * ratF 9 500) = -(ratF 31040 250000) := by
    unfold ratF; rw [neg_mul]
    have heq : (ofNatF 163 / ofNatF 500 : R) * (ofNatF 29 / ofNatF 500)
        + (ofNatF 73 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
        + ofNatF 15520 / ofNatF 250000
        = (ofNatF 268 / ofNatF 500) * (ofNatF 78 / ofNatF 500) := by
      simp only [h500, hadd250]
    have hsub : (ofNatF 163 / ofNatF 500 : R) * (ofNatF 29 / ofNatF 500)
        + -((ofNatF 268 / ofNatF 500) * (ofNatF 78 / ofNatF 500))
        + (ofNatF 73 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
        = -(ofNatF 15520 / ofNatF 250000) := by
      rw [← heq]; simp only [neg_add]
      have hcan :
          (ofNatF 163 / ofNatF 500 : R) * (ofNatF 29 / ofNatF 500)
          + (-(ofNatF 163 / ofNatF 500 * (ofNatF 29 / ofNatF 500))
             + -(ofNatF 73 / ofNatF 500 * (ofNatF 9 / ofNatF 500))
             + -(ofNatF 15520 / ofNatF 250000))
          + (ofNatF 73 / ofNatF 500) * (ofNatF 9 / ofNatF 500)
          = ((ofNatF 163 / ofNatF 500 * (ofNatF 29 / ofNatF 500) + -(ofNatF 163 / ofNatF 500 * (ofNatF 29 / ofNatF 500)))
             + (ofNatF 73 / ofNatF 500 * (ofNatF 9 / ofNatF 500) + -(ofNatF 73 / ofNatF 500 * (ofNatF 9 / ofNatF 500))))
            + -(ofNatF 15520 / ofNatF 250000) := by ac_rfl
      rw [hcan, add_right_neg, add_right_neg, add_zero, OrderedField.zero_add]
    rw [hsub, mul_neg, hmul2]
  have h_b2 : (ofNatF 2 : R) * (ratF 65 500 * ratF 29 500
      + (ratF 73 500 * ratF 78 500 - (-(ratF 268 500)) * ratF 9 500))
      = ratF 19982 250000 := by
    unfold ratF; rw [neg_mul, sub_eq_add_neg (ofNatF 73 / ofNatF 500 * _), neg_neg]
    simp only [h500, hadd250]
    rw [hmul2]
  have h_a3 : (ofNatF 2 : R) * (-(ratF 268 500) * ratF 29 500) = -(ratF 15544 250000) := by
    unfold ratF; rw [neg_mul, mul_neg, h500, hmul2]
  have h_b3 : (ofNatF 2 : R) * (ratF 73 500 * ratF 29 500) = ratF 4234 250000 := by
    unfold ratF; rw [h500, hmul2]
  -- Express (vaaler3Rat c s + 9/100) - |q_r|^2 = 1297/250000 - (119/250000) c - (210/250000) c2
  --   - (81/250000) c3 - (409/250000) s + (82/250000) s2 - (41/250000) s3!
  have hres : (vaaler3Rat c s + vaaler3Floor) - (frRe c s * frRe c s + frIm c s * frIm c s)
      = ratF 1297 250000 - ratF 119 250000 * c - ratF 210 250000 * cos2 c
        - ratF 81 250000 * cos3 c - ratF 409 250000 * s + ratF 82 250000 * sin2 c s
        - ratF 41 250000 * sin3 s := by
    change _ - _ = _
    rw [show frRe c s * frRe c s + frIm c s * frIm c s = _ from hfejer]
    rw [hc0, h_a1, h_b1, h_a2, h_b2, h_a3, h_b3]
    unfold vaaler3Rat vaaler3Mu vaaler3Floor vaaler3A1 vaaler3A2 vaaler3A3 inv4piRat ratF
    have e0 : (ofNatF 3 / ofNatF 8 : R) + ofNatF 9 / ofNatF 100
        = ofNatF 114953 / ofNatF 250000 + ofNatF 1297 / ofNatF 250000 := by
      rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have ea1 : (ofNatF 3 / ofNatF 16 : R) = ofNatF 46756 / ofNatF 250000 + ofNatF 119 / ofNatF 250000 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have ea2 : (ofNatF 1 / ofNatF 8 : R) = ofNatF 31040 / ofNatF 250000 + ofNatF 210 / ofNatF 250000 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have ea3 : (ofNatF 1 / ofNatF 16 : R) = ofNatF 15544 / ofNatF 250000 + ofNatF 81 / ofNatF 250000 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have eb1 : (ofNatF 199 / ofNatF 2500 : R) + ofNatF 3 / ofNatF 16
        = ofNatF 66366 / ofNatF 250000 + ofNatF 409 / ofNatF 250000 := by
      rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have eb2 : (ofNatF 199 / ofNatF 2500 : R) + ofNatF 82 / ofNatF 250000
        = ofNatF 19982 / ofNatF 250000 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have eb3 : (ofNatF 199 / ofNatF 2500 : R) - ofNatF 1 / ofNatF 16
        = ofNatF 4234 / ofNatF 250000 + ofNatF 41 / ofNatF 250000 := by
      have ha : (ofNatF 4234 / ofNatF 250000 + ofNatF 41 / ofNatF 250000 : R) + ofNatF 1 / ofNatF 16
          = ofNatF 199 / ofNatF 2500 := by
        rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
        exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← ha, add_sub_cancel]
    have hrearr : (ofNatF 3 / ofNatF 8 - (ofNatF 3 / ofNatF 16 * c + ((ofNatF 199 / ofNatF 2500 + ofNatF 3 / ofNatF 16) * s)
        + ofNatF 1 / ofNatF 8 * cos2 c + ofNatF 199 / ofNatF 2500 * sin2 c s
        + ofNatF 1 / ofNatF 16 * cos3 c + (ofNatF 199 / ofNatF 2500 - ofNatF 1 / ofNatF 16) * sin3 s))
        + ofNatF 9 / ofNatF 100
        = (ofNatF 3 / ofNatF 8 + ofNatF 9 / ofNatF 100)
          - (ofNatF 3 / ofNatF 16 * c + ((ofNatF 199 / ofNatF 2500 + ofNatF 3 / ofNatF 16) * s)
             + ofNatF 1 / ofNatF 8 * cos2 c + ofNatF 199 / ofNatF 2500 * sin2 c s
             + ofNatF 1 / ofNatF 16 * cos3 c + (ofNatF 199 / ofNatF 2500 - ofNatF 1 / ofNatF 16) * sin3 s) := by
      simp only [sub_eq_add_neg]; ac_rfl
    rw [hrearr, e0, eb1, eb3, ea1, ea2, ea3, ← eb2]
    simp only [right_distrib, neg_mul, sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        (ofNatF 114953 / ofNatF 250000 + ofNatF 1297 / ofNatF 250000 : R)
        + ((-(ofNatF 46756 / ofNatF 250000 * c) + -(ofNatF 119 / ofNatF 250000 * c))
           + (-(ofNatF 66366 / ofNatF 250000 * s) + -(ofNatF 409 / ofNatF 250000 * s))
           + (-(ofNatF 31040 / ofNatF 250000 * cos2 c) + -(ofNatF 210 / ofNatF 250000 * cos2 c))
           + -(ofNatF 199 / ofNatF 2500 * sin2 c s)
           + (-(ofNatF 15544 / ofNatF 250000 * cos3 c) + -(ofNatF 81 / ofNatF 250000 * cos3 c))
           + (-(ofNatF 4234 / ofNatF 250000 * sin3 s) + -(ofNatF 41 / ofNatF 250000 * sin3 s)))
        + (-(ofNatF 114953 / ofNatF 250000)
           + ofNatF 46756 / ofNatF 250000 * c + ofNatF 66366 / ofNatF 250000 * s
           + ofNatF 31040 / ofNatF 250000 * cos2 c
           + (ofNatF 199 / ofNatF 2500 * sin2 c s + ofNatF 82 / ofNatF 250000 * sin2 c s)
           + ofNatF 15544 / ofNatF 250000 * cos3 c + ofNatF 4234 / ofNatF 250000 * sin3 s)
        = (ofNatF 114953 / ofNatF 250000 + -(ofNatF 114953 / ofNatF 250000))
          + (-(ofNatF 46756 / ofNatF 250000 * c) + ofNatF 46756 / ofNatF 250000 * c)
          + (-(ofNatF 66366 / ofNatF 250000 * s) + ofNatF 66366 / ofNatF 250000 * s)
          + (-(ofNatF 31040 / ofNatF 250000 * cos2 c) + ofNatF 31040 / ofNatF 250000 * cos2 c)
          + (-(ofNatF 199 / ofNatF 2500 * sin2 c s) + ofNatF 199 / ofNatF 2500 * sin2 c s)
          + (-(ofNatF 15544 / ofNatF 250000 * cos3 c) + ofNatF 15544 / ofNatF 250000 * cos3 c)
          + (-(ofNatF 4234 / ofNatF 250000 * sin3 s) + ofNatF 4234 / ofNatF 250000 * sin3 s)
          + (ofNatF 1297 / ofNatF 250000 + -(ofNatF 119 / ofNatF 250000 * c)
             + -(ofNatF 210 / ofNatF 250000 * cos2 c) + -(ofNatF 81 / ofNatF 250000 * cos3 c)
             + -(ofNatF 409 / ofNatF 250000 * s) + ofNatF 82 / ofNatF 250000 * sin2 c s
             + -(ofNatF 41 / ofNatF 250000 * sin3 s)) := by ac_rfl
    rw [hcan, add_right_neg, OrderedField.add_left_neg, OrderedField.add_left_neg,
        OrderedField.add_left_neg, OrderedField.add_left_neg, OrderedField.add_left_neg,
        OrderedField.add_left_neg]
    simp only [OrderedField.zero_add]
  -- Bound the 6 trig terms using |c|,|s|,|cos2|,|sin2|,|cos3|,|sin3| <= 1:
  have b1 := unit_circle_bounds hu
  have b2 := unit_circle_bounds (cos2_sq_add_sin2_sq hu)
  have b3 := unit_circle_bounds (trig_prod_identities hu).2.2.2.2.2.2
  have hneg_ge : ∀ (a : R) (x : R), 0 ≤ a → -1 ≤ x ∧ x ≤ 1 → -a ≤ -(a * x) := by
    intro a x ha hx
    have h := mul_le_mul_of_nonneg_left hx.2 ha
    rw [mul_one] at h; exact neg_le_neg h
  have hpos_ge : ∀ (a : R) (x : R), 0 ≤ a → -1 ≤ x ∧ x ≤ 1 → -a ≤ a * x := by
    intro a x ha hx
    have h := mul_le_mul_of_nonneg_left hx.1 ha
    rwa [mul_neg, mul_one] at h
  have t1 := hneg_ge (ratF 119 250000) c (div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))) b1.1
  have t2 := hneg_ge (ratF 210 250000) (cos2 c) (div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))) b2.1
  have t3 := hneg_ge (ratF 81 250000) (cos3 c) (div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))) b3.1
  have t4 := hneg_ge (ratF 409 250000) s (div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))) b1.2
  have t5 := hpos_ge (ratF 82 250000) (sin2 c s) (div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))) b2.2
  have t6 := hneg_ge (ratF 41 250000) (sin3 s) (div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))) b3.2
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5) t6
  have htot := OrderedField.add_le_add_left _ _ (ratF 1297 250000) hsum
  have hL : (ratF 1297 250000 : R) + (((((-(ratF 119 250000) + -(ratF 210 250000)) + -(ratF 81 250000))
      + -(ratF 409 250000)) + -(ratF 82 250000)) + -(ratF 41 250000))
      = ratF 71 50000 := by
    unfold ratF
    have hadd : (ofNatF 71 / ofNatF 50000 : R)
        + (((((ofNatF 119 / ofNatF 250000 + ofNatF 210 / ofNatF 250000) + ofNatF 81 / ofNatF 250000)
              + ofNatF 409 / ofNatF 250000) + ofNatF 82 / ofNatF 250000) + ofNatF 41 / ofNatF 250000)
        = ofNatF 1297 / ofNatF 250000 := by
      simp only [hadd250]
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hadd]
    simp only [← neg_add, OrderedField.add_assoc, add_right_neg, add_zero]
  have hR : ratF 1297 250000 + (((((-(ratF 119 250000 * c) + -(ratF 210 250000 * cos2 c))
      + -(ratF 81 250000 * cos3 c)) + -(ratF 409 250000 * s)) + ratF 82 250000 * sin2 c s)
      + -(ratF 41 250000 * sin3 s))
      = (vaaler3Rat c s + vaaler3Floor) - (frRe c s * frRe c s + frIm c s * frIm c s) := by
    rw [hres]; simp only [sub_eq_add_neg]; ac_rfl
  rw [hL, hR] at htot
  have haddq := add_le_add htot hqnn
  rwa [add_zero, sub_add_cancel] at haddq

/-- **Certified Global Floor for Exact Vaaler `P_3^V`:**
    Whenever `|p0 - 199/2500| <= 3/100000` (which holds for `p0 = 1/(4*pi)`),
    `-9/100 <= vaaler3Exact p0 c s` for all `c^2 + s^2 = 1`. -/
theorem vaaler3_ge_neg_nine_hundredths {p0 c s : R} (hu : c * c + s * s = 1)
    (hp0 : -(ratF 3 100000) ≤ p0 - inv4piRat ∧ p0 - inv4piRat ≤ ratF 3 100000) :
    -vaaler3Floor ≤ vaaler3Exact p0 c s := by
  have hdiff : vaaler3Exact p0 c s - vaaler3Rat c s
      = -(p0 - inv4piRat) * (s + sin2 c s + sin3 s) := by
    unfold vaaler3Exact vaaler3Rat
    simp only [right_distrib, OrderedField.left_distrib,
               neg_mul, sub_eq_add_neg, neg_add, neg_neg]
    have hcan :
        (vaaler3Mu + (-(vaaler3A1 * c) + (-(p0 * s) + -(ratF 3 16 * s))
         + -(vaaler3A2 * cos2 c) + -(p0 * sin2 c s) + -(vaaler3A3 * cos3 c)
         + (-(p0 * sin3 s) + ratF 1 16 * sin3 s)))
        + (-vaaler3Mu + (vaaler3A1 * c + (inv4piRat * s + ratF 3 16 * s)
           + vaaler3A2 * cos2 c + inv4piRat * sin2 c s + vaaler3A3 * cos3 c
           + (inv4piRat * sin3 s + -(ratF 1 16 * sin3 s))))
        = (vaaler3Mu + -vaaler3Mu)
          + (-(vaaler3A1 * c) + vaaler3A1 * c)
          + (-(ratF 3 16 * s) + ratF 3 16 * s)
          + (-(vaaler3A2 * cos2 c) + vaaler3A2 * cos2 c)
          + (-(vaaler3A3 * cos3 c) + vaaler3A3 * cos3 c)
          + (ratF 1 16 * sin3 s + -(ratF 1 16 * sin3 s))
          + (-(p0 * s) + inv4piRat * s + -(p0 * sin2 c s) + inv4piRat * sin2 c s
             + -(p0 * sin3 s) + inv4piRat * sin3 s) := by ac_rfl
    rw [hcan, add_right_neg, OrderedField.add_left_neg, OrderedField.add_left_neg,
        OrderedField.add_left_neg, OrderedField.add_left_neg, add_right_neg]
    simp only [OrderedField.zero_add]; ac_rfl
  -- Bound |-(p0 - inv4piRat) * (s + sin2 + sin3)| <= 9/100000
  have b1 := (unit_circle_bounds hu).2
  have b2 := (unit_circle_bounds (cos2_sq_add_sin2_sq hu)).2
  have b3 := (unit_circle_bounds (trig_prod_identities hu).2.2.2.2.2.2).2
  have hsum_lo : -(ofNatF 3 : R) ≤ s + sin2 c s + sin3 s := by
    have h := add_le_add (add_le_add b1.1 b2.1) b3.1
    have h3 : (-(1 : R) + -1) + -1 = -(ofNatF 3) := by
      change (-1 + -1) + -1 = -((1 + 1) + 1); simp only [neg_add]
    rwa [h3] at h
  have hsum_hi : s + sin2 c s + sin3 s ≤ ofNatF 3 := by
    have h := add_le_add (add_le_add b1.2 b2.2) b3.2
    exact h
  have hpert : -(ratF 9 100000) ≤ -(p0 - inv4piRat) * (s + sin2 c s + sin3 s) := by
    rcases OrderedField.le_total 0 (p0 - inv4piRat) with hge | hle
    · have h1 := mul_le_mul_of_nonneg_left hsum_hi hge
      have h2 := mul_le_mul_of_nonneg_right hp0.2 (ofNatF_nonneg 3)
      have h3 : (p0 - inv4piRat) * (s + sin2 c s + sin3 s) ≤ ratF 9 100000 := by
        apply OrderedField.le_trans h1
        apply OrderedField.le_trans h2
        unfold ratF
        rw [div_eq_mul_inv, mul_right_comm, ← ofNatF_mul, ← div_eq_mul_inv]
        exact ofNatF_div_le (by decide) (by decide) (by decide)
      rw [neg_mul]; exact neg_le_neg h3
    · have hneg : (0 : R) ≤ -(p0 - inv4piRat) := neg_nonneg_of_nonpos hle
      have h1 := mul_le_mul_of_nonneg_left hsum_lo hneg
      have hnb : -(p0 - inv4piRat) ≤ ratF 3 100000 := by
        have h := neg_le_neg hp0.1; rwa [neg_neg] at h
      have h2 := mul_le_mul_of_nonneg_right hnb (ofNatF_nonneg 3)
      have h3 : -(ratF 9 100000) ≤ -(p0 - inv4piRat) * -(ofNatF 3) := by
        rw [mul_neg]; apply neg_le_neg
        apply OrderedField.le_trans h2
        unfold ratF
        rw [div_eq_mul_inv, mul_right_comm, ← ofNatF_mul, ← div_eq_mul_inv]
        exact ofNatF_div_le (by decide) (by decide) (by decide)
      exact OrderedField.le_trans h3 h1
  have hbase := vaaler3Rat_ge_neg_nine_hundredths_plus_margin hu
  have hcomb := add_le_add hbase hpert
  rw [← hdiff] at hcomb
  have hmargin : (0 : R) ≤ ratF 71 50000 + -(ratF 9 100000) := by
    apply sub_nonneg_of_le
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)
  have hnn : (0 : R) ≤ vaaler3Exact p0 c s + vaaler3Floor := by
    have hrearr : (vaaler3Rat c s + vaaler3Floor) + (vaaler3Exact p0 c s - vaaler3Rat c s)
        = vaaler3Exact p0 c s + vaaler3Floor := by
      simp only [sub_eq_add_neg]
      have hcan : (vaaler3Rat c s + vaaler3Floor) + (vaaler3Exact p0 c s + -vaaler3Rat c s)
          = (vaaler3Rat c s + -vaaler3Rat c s) + (vaaler3Exact p0 c s + vaaler3Floor) := by ac_rfl
      rw [hcan, add_right_neg, OrderedField.zero_add]
    rw [← hrearr]
    exact OrderedField.le_trans hmargin hcomb
  have hfinal := add_le_add_right hnn (-vaaler3Floor)
  rwa [OrderedField.zero_add, OrderedField.add_assoc, add_right_neg, add_zero] at hfinal

/-- Certified rational upper bounds on harmonic amplitudes `r_2, r_3` of Vaaler `P_3^V`
    whenever `199/2500 - 3/100000 <= p0 <= 199/2500 + 3/100000`. -/
theorem vaaler3_harmonic_bounds {p0 : R}
    (hp0_lo : ratF 1 16 ≤ p0) (hp0_hi : p0 ≤ ratF 8 100) :
    ((vaaler3A2 : R) * vaaler3A2 + p0 * p0 < ratF 149 1000 * ratF 149 1000)
    ∧ ((vaaler3A3 : R) * vaaler3A3 + (p0 - ratF 1 16) * (p0 - ratF 1 16)
       < ratF 13 200 * ratF 13 200) := by
  have hp0_nn : (0 : R) ≤ p0 :=
    OrderedField.le_trans (div_nonneg (ofNatF_nonneg 1) (ofNatF_pos (by decide))) hp0_lo
  constructor
  · have hp2 : p0 * p0 ≤ ratF 8 100 * ratF 8 100 :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_left hp0_hi hp0_nn)
        (mul_le_mul_of_nonneg_right hp0_hi (div_nonneg (ofNatF_nonneg 8) (ofNatF_pos (by decide))))
    apply lt_of_le_of_lt (OrderedField.add_le_add_left _ _ (vaaler3A2 * vaaler3A2) hp2)
    unfold vaaler3A2 ratF
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)
  · have hd_nn : (0 : R) ≤ p0 - ratF 1 16 := sub_nonneg_of_le hp0_lo
    have hd_hi : p0 - ratF 1 16 ≤ ratF 7 400 := by
      have h1 := add_le_add_right hp0_hi (-(ratF 1 16))
      apply OrderedField.le_trans h1
      have heq : (ratF 8 100 : R) + -(ratF 1 16) = ratF 7 400 := by
        unfold ratF
        have ha : (ofNatF 7 / ofNatF 400 : R) + ofNatF 1 / ofNatF 16 = ofNatF 8 / ofNatF 100 := by
          rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
        rw [← ha, OrderedField.add_assoc, add_right_neg, add_zero]
      exact heq ▸ OrderedField.le_refl _
    have hd2 : (p0 - ratF 1 16) * (p0 - ratF 1 16) ≤ ratF 7 400 * ratF 7 400 :=
      OrderedField.le_trans (mul_le_mul_of_nonneg_left hd_hi hd_nn)
        (mul_le_mul_of_nonneg_right hd_hi (div_nonneg (ofNatF_nonneg 7) (ofNatF_pos (by decide))))
    apply lt_of_le_of_lt (OrderedField.add_le_add_left _ _ (vaaler3A3 * vaaler3A3) hd2)
    unfold vaaler3A3 ratF
    rw [ofNatF_div_mul (by decide) (by decide), ofNatF_div_mul (by decide) (by decide),
        ofNatF_div_add (by decide) (by decide), ofNatF_div_mul (by decide) (by decide)]
    exact ofNatF_div_lt (by decide) (by decide) (by decide)

/-- **Pareto Small-Floor Convex Family `P_3^{(lam)} = (1 - lam) P_3^{+,rat} + lam P_3^V`:**
    For any `lam in [0, 1]`, if `0 <= P_plus <= x` and `-m <= P_V <= x`, then
    `-lam * m <= (1 - lam) * P_plus + lam * P_V <= x`, with exact mean
    `17/50 + (7/200) * lam`. -/
theorem pareto_convex_family_bounds {lam pPlus pV m x : R}
    (hlam0 : (0 : R) ≤ lam) (hlam1 : lam ≤ 1)
    (hpPlus_lo : (0 : R) ≤ pPlus) (hpPlus_hi : pPlus ≤ x)
    (hpV_lo : -m ≤ pV) (hpV_hi : pV ≤ x) :
    -(lam * m) ≤ (1 - lam) * pPlus + lam * pV
    ∧ (1 - lam) * pPlus + lam * pV ≤ x := by
  have h1mlam : (0 : R) ≤ 1 - lam := sub_nonneg_of_le hlam1
  constructor
  · have h1 : (0 : R) ≤ (1 - lam) * pPlus := OrderedField.mul_nonneg h1mlam hpPlus_lo
    have h2 : -(lam * m) ≤ lam * pV := by
      have h := mul_le_mul_of_nonneg_left hpV_lo hlam0
      rwa [mul_neg] at h
    have h3 := add_le_add h1 h2
    rwa [OrderedField.zero_add] at h3
  · have h1 : (1 - lam) * pPlus ≤ (1 - lam) * x := mul_le_mul_of_nonneg_left hpPlus_hi h1mlam
    have h2 : lam * pV ≤ lam * x := mul_le_mul_of_nonneg_left hpV_hi hlam0
    have h3 := add_le_add h1 h2
    have hsum : (1 - lam) * x + lam * x = x := by
      rw [← right_distrib, sub_add_cancel, OrderedField.one_mul]
    rwa [hsum] at h3

theorem pareto_convex_family_mean (lam : R) :
    (1 - lam) * p3pMu + lam * vaaler3Mu = ratF 17 50 + ratF 7 200 * lam := by
  unfold p3pMu vaaler3Mu ratF
  rw [right_distrib_sub, OrderedField.one_mul]
  have hdiff : (ofNatF 3 / ofNatF 8 : R) - ofNatF 17 / ofNatF 50 = ofNatF 7 / ofNatF 200 := by
    have ha : (ofNatF 7 / ofNatF 200 : R) + ofNatF 17 / ofNatF 50 = ofNatF 3 / ofNatF 8 := by
      rw [ofNatF_div_add (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← ha, add_sub_cancel]
  rw [OrderedField.mul_comm lam (ofNatF 3 / ofNatF 8),
      OrderedField.mul_comm lam (ofNatF 17 / ofNatF 50),
      ← hdiff, right_distrib_sub]
  simp only [sub_eq_add_neg]; ac_rfl

end VaalerAndPareto

end PolyaNeumannNonconvex
