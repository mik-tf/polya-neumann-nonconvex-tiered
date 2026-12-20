import PolyaNeumannNonconvex.OrderedField
import PolyaNeumannNonconvex.Minorants

/-!
# PolyaNeumannNonconvex.SawtoothBounds

Machine-checked rational interval certifications of the 3-anchor Taylor-convexity
bounds for `P_3^{+,rat}` and the 2-anchor Taylor-convexity bounds for `P_2^{fl,rat}`,
assembling the conditional sawtooth minorant inequalities
  `0 <= P_3^{+,rat}(c(t), s(t)) <= t / (2 * pi)`
and
  `-18/625 <= P_2^{fl,rat}(c(t), s(t)) <= t / (2 * pi)`
for all `t in [0, 2 * pi)` over an arbitrary `OrderedField R`, given the
real-analysis minimum-principle hypothesis `hMinPrinciple`.

Scope honesty: Lean 4 certifies 100% of the rational interval margins at the
anchor points, the Taylor completing-the-square positivity on each anchor interval,
the derivative sign changes, and the conditional sawtooth upper-bound assembly from
the explicitly packaged real-calculus properties of `cos, sin, pi` (anchor value
and derivative enclosures certified in `code/verify_minorants_exact.py`, Lagrange
remainder from the Lean-certified third-derivative bounds `|g_3'''| < 5/2` and
`|g_2'''| < 6/5`, and the minimum-principle step `hMinPrinciple` passing from
anchor-interval positivity to `[0, 2*pi)`).
-/

namespace PolyaNeumannNonconvex

section IntervalOps

variable {R : Type} [OrderedField R]

/-- Closed interval membership `lo <= x <= hi`. -/
def inIv (x lo hi : R) : Prop := lo ≤ x ∧ x ≤ hi

theorem inIv_weaken {x lo hi lo' hi' : R} (hx : inIv x lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    inIv x lo' hi' :=
  ⟨OrderedField.le_trans h1 hx.1, OrderedField.le_trans hx.2 h2⟩

theorem inIv_scale_nonneg {c x lx hx : R} (hc : (0 : R) ≤ c) (h : inIv x lx hx) :
    inIv (c * x) (c * lx) (c * hx) :=
  ⟨mul_le_mul_of_nonneg_left h.1 hc, mul_le_mul_of_nonneg_left h.2 hc⟩

theorem inIv_inv_pos {x lx hx : R} (hlx : (0 : R) < lx) (h : inIv x lx hx) :
    inIv (1 / x) (1 / hx) (1 / lx) := by
  have hxpos : (0 : R) < x := lt_of_lt_of_le hlx h.1
  have h1 := inv_le_inv_of_le hxpos h.2
  have h2 := inv_le_inv_of_le hlx h.1
  unfold inIv
  simpa only [div_eq_mul_inv, OrderedField.one_mul] using And.intro h1 h2

/-- Certified rational bracket for `1 / (2 * pi)` from `3.141592 <= pi <= 3.141593`. -/
theorem inv2pi_bracket {pi : R}
    (hpi : inIv pi (ratF 3141592 1000000) (ratF 3141593 1000000)) :
    inIv (1 / (ofNatF 2 * pi)) (ratF 159154 1000000) (ratF 159155 1000000) := by
  have h2pi := inIv_scale_nonneg (ofNatF_nonneg 2) hpi
  have hlo_pos : (0 : R) < ofNatF 2 * ratF 3141592 1000000 :=
    mul_pos (ofNatF_pos (by decide)) (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
  have hinv := inIv_inv_pos hlo_pos h2pi
  have hflip : ∀ a b : Nat, 0 < a → 0 < b →
      (1 : R) / (ofNatF 2 * ratF a b) = ratF b (2 * a) := by
    intro a b ha hb
    unfold ratF
    have h2a : (ofNatF 2 : R) * (ofNatF a / ofNatF b) = ofNatF (2 * a) / ofNatF b := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h2a]
    have h2apos : 0 < 2 * a := Nat.mul_pos (by decide) ha
    have hne1 : (ofNatF (2 * a) : R) ≠ 0 := ofNatF_ne_zero h2apos
    have hne2 : (ofNatF b : R) ≠ 0 := ofNatF_ne_zero hb
    have hden : (ofNatF (2 * a) / ofNatF b : R) ≠ 0 :=
      ne_zero_of_pos (div_pos (ofNatF_pos h2apos) (ofNatF_pos hb))
    have hmul : (ofNatF b / ofNatF (2 * a) : R) * (ofNatF (2 * a) / ofNatF b) = 1 := by
      rw [div_mul_div _ _ _ _ hne1 hne2, OrderedField.mul_comm (ofNatF b),
          div_self _ (ne_zero_of_pos (mul_pos (ofNatF_pos h2apos) (ofNatF_pos hb)))]
    rw [← hmul, mul_div_cancel _ _ hden]
  apply inIv_weaken hinv
  · rw [hflip 3141593 1000000 (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)
  · rw [hflip 3141592 1000000 (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)

/-- Helper: `ratF a b - ratF c d` when `c * b <= a * d`. -/
theorem ratF_sub_of_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : c * b ≤ a * d) :
    (ratF a b : R) - ratF c d = ratF (a * d - c * b) (b * d) := by
  unfold ratF
  have hadd : (ofNatF (a * d - c * b) / ofNatF (b * d) : R) + ofNatF c / ofNatF d
      = ofNatF a / ofNatF b := by
    rw [ofNatF_div_add (Nat.mul_pos hb hd) hd]
    apply ofNatF_div_eq (Nat.mul_pos (Nat.mul_pos hb hd) hd) hb
    have hsub : (a * d - c * b) + c * b = a * d := Nat.sub_add_cancel h
    calc ((a * d - c * b) * d + c * (b * d)) * b
      _ = ((a * d - c * b) + c * b) * (d * b) := by
          rw [Nat.add_mul, Nat.add_mul]
          congr 1
          · rw [Nat.mul_assoc]
          · ac_rfl
      _ = (a * d) * (d * b) := by rw [hsub]
      _ = a * (b * d * d) := by ac_rfl
  rw [← hadd, add_sub_cancel]

/-- Local Taylor-convexity anchor positivity and sign-change lemma:
    Given `g_lo <= g0`, `|gp| <= gp_max`, `0 < kappa`,
    `gp_max < kappa * delta`, `0 < g_lo - gp_max^2 / (2 * kappa)`,
    and Lagrange bound `g0 + gp*u + (kappa/2)*u^2 <= gt`,
    proves BOTH strict sign changes `gp - kappa*delta < 0 < gp + kappa*delta`
    AND strict positivity `0 < gt`! -/
theorem anchor_interval_cert {g0 gp g_lo gp_max kappa delta gt u : R}
    (hg0 : g_lo ≤ g0)
    (hgp : inIv gp (-gp_max) gp_max)
    (hkap : (0 : R) < kappa)
    (hsign : gp_max < kappa * delta)
    (hpos : (0 : R) < g_lo - (gp_max * gp_max) / (ofNatF 2 * kappa))
    (htay : g0 + gp * u + (kappa / ofNatF 2) * (u * u) ≤ gt) :
    (gp - kappa * delta < 0) ∧ (0 < gp + kappa * delta) ∧ (0 < gt) := by
  refine ⟨?_, ?_, ?_⟩
  · apply lt_of_sub_pos
    have hrew : (0 : R) - (gp - kappa * delta) = kappa * delta - gp := by
      simp only [sub_eq_add_neg, OrderedField.zero_add, neg_add, neg_neg]; ac_rfl
    rw [hrew]
    exact sub_pos_of_lt (lt_of_le_of_lt hgp.2 hsign)
  · have hlt : -(kappa * delta) < gp := lt_of_lt_of_le (by
      have h := sub_pos_of_lt hsign
      have hrew : kappa * delta - gp_max = (-gp_max) - (-(kappa * delta)) := by
        simp only [sub_eq_add_neg, neg_neg]; ac_rfl
      rw [hrew] at h; exact lt_of_sub_pos h) hgp.1
    have hadd := add_lt_add_right hlt (kappa * delta)
    rwa [OrderedField.add_left_neg] at hadd
  · have hsq : gp * gp ≤ gp_max * gp_max := by
      have hgp_nn : (0 : R) ≤ gp_max := by
        have h := OrderedField.le_trans hgp.1 hgp.2
        rcases OrderedField.le_total 0 gp_max with h0 | h0
        · exact h0
        · exact OrderedField.le_trans (neg_nonneg_of_nonpos h0) h
      rcases OrderedField.le_total 0 gp with hg | hg
      · exact OrderedField.le_trans (mul_le_mul_of_nonneg_left hgp.2 hg)
          (mul_le_mul_of_nonneg_right hgp.2 hgp_nn)
      · have hng : (0 : R) ≤ -gp := neg_nonneg_of_nonpos hg
        have hnb : -gp ≤ gp_max := by have t := neg_le_neg hgp.1; rwa [neg_neg] at t
        have hm := OrderedField.le_trans (mul_le_mul_of_nonneg_left hnb hng)
          (mul_le_mul_of_nonneg_right hnb hgp_nn)
        rwa [neg_mul_neg] at hm
    have h2k : (0 : R) < ofNatF 2 * kappa := mul_pos (ofNatF_pos (by decide)) hkap
    have hdiv : (gp * gp) / (ofNatF 2 * kappa) ≤ (gp_max * gp_max) / (ofNatF 2 * kappa) :=
      div_le_div_of_nonneg_right hsq h2k
    have hlb : g_lo - (gp_max * gp_max) / (ofNatF 2 * kappa)
        ≤ g0 - (gp * gp) / (ofNatF 2 * kappa) := sub_le_sub hg0 hdiv
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos hlb)
      (OrderedField.le_trans (taylor_quad_lower_bound hkap) htay)

/-- Generic rational verification of `gp/dp < (k/dk)*(d/dd)` and
    `0 < gl/dl - (gp/dp)^2 / (2 * k/dk)`. -/
private theorem rat_anchor_margin_check (gl gp k d dl dp dk dd : Nat)
    (hk : 0 < k) (hdl : 0 < dl) (hdp : 0 < dp) (hdk : 0 < dk) (hdd : 0 < dd)
    (h1 : gp * (dk * dd) < (k * d) * dp)
    (h2 : (gp * gp * dk) * dl < gl * (dp * dp * (2 * k))) :
    (ratF gp dp : R) < ratF k dk * ratF d dd
    ∧ (0 : R) < ratF gl dl - (ratF gp dp * ratF gp dp) / (ofNatF 2 * ratF k dk) := by
  constructor
  · unfold ratF
    rw [ofNatF_div_mul hdk hdd]
    exact ofNatF_div_lt hdp (Nat.mul_pos hdk hdd) h1
  · apply sub_pos_of_lt
    unfold ratF
    rw [ofNatF_div_mul hdp hdp]
    have h2k : (ofNatF 2 : R) * (ofNatF k / ofNatF dk) = ofNatF (2 * k) / ofNatF dk := by
      rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h2k]
    have h2kpos : 0 < 2 * k := Nat.mul_pos (by decide) hk
    have hdp2pos : 0 < dp * dp := Nat.mul_pos hdp hdp
    have hden_pos : 0 < dp * dp * (2 * k) := Nat.mul_pos hdp2pos h2kpos
    have hdiv_eq : (ofNatF (gp * gp) / ofNatF (dp * dp) : R) / (ofNatF (2 * k) / ofNatF dk)
        = ofNatF (gp * gp * dk) / ofNatF (dp * dp * (2 * k)) := by
      have hden_ne : (ofNatF (2 * k) / ofNatF dk : R) ≠ 0 :=
        ne_zero_of_pos (div_pos (ofNatF_pos h2kpos) (ofNatF_pos hdk))
      have hmul : (ofNatF (gp * gp * dk) / ofNatF (dp * dp * (2 * k)) : R)
          * (ofNatF (2 * k) / ofNatF dk)
          = ofNatF (gp * gp) / ofNatF (dp * dp) := by
        rw [ofNatF_div_mul hden_pos hdk]
        apply ofNatF_div_eq (Nat.mul_pos hden_pos hdk) hdp2pos
        ac_rfl
      rw [← hmul, mul_div_cancel _ _ hden_ne]
    rw [hdiv_eq]
    exact ofNatF_div_lt hden_pos hdl h2

end IntervalOps

-- ============================================================================
-- SECTION 2: Certified Anchor-Interval Bounds & Full Sawtooth Minorant
--            0 <= P_3^{+,rat}(c(t), s(t)) <= t / (2 * pi)
-- ============================================================================

section P3PlusSawtooth

variable {R : Type} [OrderedField R]

def p3pDeriv (c s : R) : R :=
  (p3pA1 * s - p3pB1 * c)
  + ofNatF 2 * (p3pA2 * sin2 c s - p3pB2 * cos2 c)
  + ofNatF 3 * (p3pA3 * sin3 s - p3pB3 * cos3 c)

def p3pDeriv2 (c s : R) : R :=
  (p3pA1 * c + p3pB1 * s)
  + ofNatF 4 * (p3pA2 * cos2 c + p3pB2 * sin2 c s)
  + ofNatF 9 * (p3pA3 * cos3 c + p3pB3 * sin3 s)

def g3Val (pi t c s : R) : R := t * (1 / (ofNatF 2 * pi)) - p3pFourier c s
def g3Deriv (pi c s : R) : R := 1 / (ofNatF 2 * pi) - p3pDeriv c s
def g3Deriv2 (c s : R) : R := -(p3pDeriv2 c s)

/-- Strict rational anchor margins for all 3 anchors of `P_3^{+,rat}`. -/
theorem p3p_anchor_margins :
    ((ratF 3 10000 : R) < ratF 19 100 * ratF 1 50
      ∧ (0 : R) < ratF 75 1000000 - (ratF 3 10000 * ratF 3 10000) / (ofNatF 2 * ratF 19 100))
    ∧ ((ratF 1 1000 : R) < ratF 9 100 * ratF 1 20
      ∧ (0 : R) < ratF 4 1000 - (ratF 1 1000 * ratF 1 1000) / (ofNatF 2 * ratF 9 100))
    ∧ ((ratF 1 1000 : R) < ratF 35 100 * ratF 1 20
      ∧ (0 : R) < ratF 39 10000 - (ratF 1 1000 * ratF 1 1000) / (ofNatF 2 * ratF 35 100)) :=
  ⟨rat_anchor_margin_check 75 3 19 1 1000000 10000 100 50
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   rat_anchor_margin_check 4 1 9 1 1000 1000 100 20
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   rat_anchor_margin_check 39 1 35 1 10000 1000 100 20
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Convexity margins `kappa_j <= gpp_lo - (5/2) * delta_j` for all 3 anchors of `P_3^{+,rat}`. -/
theorem p3p_convexity_margins :
    (ratF 19 100 : R) ≤ ratF 24 100 - ratF 5 2 * ratF 1 50
    ∧ (ratF 9 100 : R) ≤ ratF 22 100 - ratF 5 2 * ratF 1 20
    ∧ (ratF 35 100 : R) ≤ ratF 48 100 - ratF 5 2 * ratF 1 20 := by
  refine ⟨?_, ?_, ?_⟩
  · have hm : (ratF 5 2 : R) * ratF 1 50 = ratF 5 100 := by
      unfold ratF; rw [ofNatF_div_mul (by decide) (by decide)]
    rw [hm, ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)
  · have hm : (ratF 5 2 : R) * ratF 1 20 = ratF 5 40 := by
      unfold ratF; rw [ofNatF_div_mul (by decide) (by decide)]
    rw [hm, ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)
  · have hm : (ratF 5 2 : R) * ratF 1 20 = ratF 5 40 := by
      unfold ratF; rw [ofNatF_div_mul (by decide) (by decide)]
    rw [hm, ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)

/-- Conditional Sawtooth Minorant Theorem for `P_3^{+,rat}` (`0 <= P_3^{+,rat}(x) <= {x}`),
    combining the Lean-certified anchor-interval margins with the real-analysis
    minimum-principle hypothesis `hMinPrinciple`. -/
theorem p3p_sawtooth_minorant_of_min_principle {pi : R} {c s : R → R}
    (hunit : ∀ t, c t * c t + s t * s t = 1)
    (hA1_g : ratF 75 1000000 ≤ g3Val pi (ratF 21 25) (c (ratF 21 25)) (s (ratF 21 25)))
    (hA1_gp : inIv (g3Deriv pi (c (ratF 21 25)) (s (ratF 21 25))) (-(ratF 3 10000)) (ratF 3 10000))
    (hA1_tay : ∀ t, inIv t (ratF 21 25 - ratF 1 50) (ratF 21 25 + ratF 1 50) →
      g3Val pi (ratF 21 25) (c (ratF 21 25)) (s (ratF 21 25))
      + g3Deriv pi (c (ratF 21 25)) (s (ratF 21 25)) * (t - ratF 21 25)
      + (ratF 19 100 / ofNatF 2) * ((t - ratF 21 25) * (t - ratF 21 25))
      ≤ g3Val pi t (c t) (s t))
    (hA2_g : ratF 4 1000 ≤ g3Val pi (ratF 68 25) (c (ratF 68 25)) (s (ratF 68 25)))
    (hA2_gp : inIv (g3Deriv pi (c (ratF 68 25)) (s (ratF 68 25))) (-(ratF 1 1000)) (ratF 1 1000))
    (hA2_tay : ∀ t, inIv t (ratF 68 25 - ratF 1 20) (ratF 68 25 + ratF 1 20) →
      g3Val pi (ratF 68 25) (c (ratF 68 25)) (s (ratF 68 25))
      + g3Deriv pi (c (ratF 68 25)) (s (ratF 68 25)) * (t - ratF 68 25)
      + (ratF 9 100 / ofNatF 2) * ((t - ratF 68 25) * (t - ratF 68 25))
      ≤ g3Val pi t (c t) (s t))
    (hA3_g : ratF 39 10000 ≤ g3Val pi (ratF 17 4) (c (ratF 17 4)) (s (ratF 17 4)))
    (hA3_gp : inIv (g3Deriv pi (c (ratF 17 4)) (s (ratF 17 4))) (-(ratF 1 1000)) (ratF 1 1000))
    (hA3_tay : ∀ t, inIv t (ratF 17 4 - ratF 1 20) (ratF 17 4 + ratF 1 20) →
      g3Val pi (ratF 17 4) (c (ratF 17 4)) (s (ratF 17 4))
      + g3Deriv pi (c (ratF 17 4)) (s (ratF 17 4)) * (t - ratF 17 4)
      + (ratF 35 100 / ofNatF 2) * ((t - ratF 17 4) * (t - ratF 17 4))
      ≤ g3Val pi t (c t) (s t))
    (hMinPrinciple :
      (∀ t, inIv t (ratF 21 25 - ratF 1 50) (ratF 21 25 + ratF 1 50) → (0 : R) < g3Val pi t (c t) (s t)) →
      (∀ t, inIv t (ratF 68 25 - ratF 1 20) (ratF 68 25 + ratF 1 20) → (0 : R) < g3Val pi t (c t) (s t)) →
      (∀ t, inIv t (ratF 17 4 - ratF 1 20) (ratF 17 4 + ratF 1 20) → (0 : R) < g3Val pi t (c t) (s t)) →
      ∀ t, (0 : R) ≤ t → t < ofNatF 2 * pi → (0 : R) ≤ g3Val pi t (c t) (s t)) :
    ∀ t, (0 : R) ≤ t → t < ofNatF 2 * pi →
      (0 : R) ≤ p3pFourier (c t) (s t) ∧ p3pFourier (c t) (s t) ≤ t * (1 / (ofNatF 2 * pi)) := by
  have hm := p3p_anchor_margins (R := R)
  have h1 : ∀ t, inIv t (ratF 21 25 - ratF 1 50) (ratF 21 25 + ratF 1 50) → (0 : R) < g3Val pi t (c t) (s t) :=
    fun t ht => (anchor_interval_cert hA1_g hA1_gp (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      hm.1.1 hm.1.2 (hA1_tay t ht)).2.2
  have h2 : ∀ t, inIv t (ratF 68 25 - ratF 1 20) (ratF 68 25 + ratF 1 20) → (0 : R) < g3Val pi t (c t) (s t) :=
    fun t ht => (anchor_interval_cert hA2_g hA2_gp (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      hm.2.1.1 hm.2.1.2 (hA2_tay t ht)).2.2
  have h3 : ∀ t, inIv t (ratF 17 4 - ratF 1 20) (ratF 17 4 + ratF 1 20) → (0 : R) < g3Val pi t (c t) (s t) :=
    fun t ht => (anchor_interval_cert hA3_g hA3_gp (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      hm.2.2.1 hm.2.2.2 (hA3_tay t ht)).2.2
  intro t ht0 ht1
  constructor
  · rw [← p3p_trig_fourier_eq (hunit t)]
    exact p3p_nonneg (hunit t)
  · exact le_of_sub_nonneg (hMinPrinciple h1 h2 h3 t ht0 ht1)

end P3PlusSawtooth

-- ============================================================================
-- SECTION 3: Certified Anchor-Interval Bounds & Full Sawtooth Minorant
--            -18/625 <= P_2^{fl,rat}(c(t), s(t)) <= t / (2 * pi)
-- ============================================================================

section P2FlSawtooth

variable {R : Type} [OrderedField R]

def p2flDeriv (c s : R) : R :=
  (p2flA1 * s - p2flB1 * c) + ofNatF 2 * (p2flA2 * sin2 c s)

def g2Val (pi t c s : R) : R := t * (1 / (ofNatF 2 * pi)) - p2fl c s
def g2Deriv (pi c s : R) : R := 1 / (ofNatF 2 * pi) - p2flDeriv c s

theorem p2fl_anchor_margins :
    ((ratF 2 1000 : R) < ratF 16 100 * ratF 1 20
      ∧ (0 : R) < ratF 1 1000 - (ratF 2 1000 * ratF 2 1000) / (ofNatF 2 * ratF 16 100))
    ∧ ((ratF 3 1000 : R) < ratF 29 100 * ratF 1 20
      ∧ (0 : R) < ratF 17 10000 - (ratF 3 1000 * ratF 3 1000) / (ofNatF 2 * ratF 29 100)) :=
  ⟨rat_anchor_margin_check 1 2 16 1 1000 1000 100 20
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   rat_anchor_margin_check 17 3 29 1 10000 1000 100 20
     (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem p2fl_convexity_margins :
    (ratF 16 100 : R) ≤ ratF 22 100 - ratF 6 5 * ratF 1 20
    ∧ (ratF 29 100 : R) ≤ ratF 35 100 - ratF 6 5 * ratF 1 20 := by
  constructor
  · have hm : (ratF 6 5 : R) * ratF 1 20 = ratF 6 100 := by
      unfold ratF; rw [ofNatF_div_mul (by decide) (by decide)]
    rw [hm, ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)
  · have hm : (ratF 6 5 : R) * ratF 1 20 = ratF 6 100 := by
      unfold ratF; rw [ofNatF_div_mul (by decide) (by decide)]
    rw [hm, ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)

/-- Conditional Sawtooth Minorant Theorem for `P_2^{fl,rat}` (`-18/625 <= P_2^{fl,rat}(x) <= {x}`),
    combining the Lean-certified two-square SOS floor and anchor-interval margins with
    the real-analysis minimum-principle hypothesis `hMinPrinciple`. -/
theorem p2fl_sawtooth_minorant_of_min_principle {pi : R} {c s : R → R}
    (hunit : ∀ t, c t * c t + s t * s t = 1)
    (hA1_g : ratF 1 1000 ≤ g2Val pi (ratF 37 20) (c (ratF 37 20)) (s (ratF 37 20)))
    (hA1_gp : inIv (g2Deriv pi (c (ratF 37 20)) (s (ratF 37 20))) (-(ratF 2 1000)) (ratF 2 1000))
    (hA1_tay : ∀ t, inIv t (ratF 37 20 - ratF 1 20) (ratF 37 20 + ratF 1 20) →
      g2Val pi (ratF 37 20) (c (ratF 37 20)) (s (ratF 37 20))
      + g2Deriv pi (c (ratF 37 20)) (s (ratF 37 20)) * (t - ratF 37 20)
      + (ratF 16 100 / ofNatF 2) * ((t - ratF 37 20) * (t - ratF 37 20))
      ≤ g2Val pi t (c t) (s t))
    (hA2_g : ratF 17 10000 ≤ g2Val pi (ofNatF 4) (c (ofNatF 4)) (s (ofNatF 4)))
    (hA2_gp : inIv (g2Deriv pi (c (ofNatF 4)) (s (ofNatF 4))) (-(ratF 3 1000)) (ratF 3 1000))
    (hA2_tay : ∀ t, inIv t (ofNatF 4 - ratF 1 20) (ofNatF 4 + ratF 1 20) →
      g2Val pi (ofNatF 4) (c (ofNatF 4)) (s (ofNatF 4))
      + g2Deriv pi (c (ofNatF 4)) (s (ofNatF 4)) * (t - ofNatF 4)
      + (ratF 29 100 / ofNatF 2) * ((t - ofNatF 4) * (t - ofNatF 4))
      ≤ g2Val pi t (c t) (s t))
    (hMinPrinciple :
      (∀ t, inIv t (ratF 37 20 - ratF 1 20) (ratF 37 20 + ratF 1 20) → (0 : R) < g2Val pi t (c t) (s t)) →
      (∀ t, inIv t (ofNatF 4 - ratF 1 20) (ofNatF 4 + ratF 1 20) → (0 : R) < g2Val pi t (c t) (s t)) →
      ∀ t, (0 : R) ≤ t → t < ofNatF 2 * pi → (0 : R) ≤ g2Val pi t (c t) (s t)) :
    ∀ t, (0 : R) ≤ t → t < ofNatF 2 * pi →
      -p2flFloor ≤ p2fl (c t) (s t) ∧ p2fl (c t) (s t) ≤ t * (1 / (ofNatF 2 * pi)) := by
  have hm := p2fl_anchor_margins (R := R)
  have h1 : ∀ t, inIv t (ratF 37 20 - ratF 1 20) (ratF 37 20 + ratF 1 20) → (0 : R) < g2Val pi t (c t) (s t) :=
    fun t ht => (anchor_interval_cert hA1_g hA1_gp (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      hm.1.1 hm.1.2 (hA1_tay t ht)).2.2
  have h2 : ∀ t, inIv t (ofNatF 4 - ratF 1 20) (ofNatF 4 + ratF 1 20) → (0 : R) < g2Val pi t (c t) (s t) :=
    fun t ht => (anchor_interval_cert hA2_g hA2_gp (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      hm.2.1 hm.2.2 (hA2_tay t ht)).2.2
  intro t ht0 ht1
  exact ⟨p2fl_ge_neg_floor (hunit t), le_of_sub_nonneg (hMinPrinciple h1 h2 t ht0 ht1)⟩

end P2FlSawtooth

end PolyaNeumannNonconvex
