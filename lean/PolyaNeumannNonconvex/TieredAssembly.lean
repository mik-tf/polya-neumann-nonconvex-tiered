import PolyaNeumannNonconvex.OrderedField
import PolyaNeumannNonconvex.Minorants
import PolyaNeumannNonconvex.SawtoothBounds

/-!
# PolyaNeumannNonconvex.TieredAssembly

Formalizes the Tiered-Harmonic Unitarity Bound, the exact symplectic single-bounce
reduction `rho1 - rho2 <= rho - rho1 <= 1 - rho1` (yielding the zero-periodic-orbit
threshold `rho1 > 319/384` for `P_2^{fl,rat}` in all `d >= 2`), the Neumann Mirror
Inside-Outside Duality assembly (wired directly through the summation-by-parts
identities `tiered_harmonic_identity_deg2` and `tiered_harmonic_identity_deg3`),
convex boundary-surplus corollaries (`39/125`, `9/25`, `1/2`, `3/5`), the
multiply-connected Neumann bracketing theorem, the unified Dirichlet corollary,
and rational surplus witnesses strictly matching the standalone C99 zero-libm
directed-rounding Santalo interval certifier (`code/certify_rays_c99.c`).

Honest scope: Lean 4 certifies finite rational and abstract `OrderedField`
arithmetic of the minorant coefficients, summation-by-parts identities, and
conditional asymptotic linear assemblies given the analytic hypotheses proved
or cited in `paper.md` and the interval-certified `rho1` inputs from
`code/certify_rays_c99.c`. No `sorry`, no `native_decide`, no custom axioms.
-/

namespace PolyaNeumannNonconvex

section CoreAsymptotics

variable {R : Type} [OrderedField R]

/-- Symmetric bound `|x| <= b`. -/
def absLe (x b : R) : Prop := -b ≤ x ∧ x ≤ b

/-- Standard `eps`-`K` definition of `E(k) = o(k^m)` as `k -> infinity`. -/
def IsLittleO (m : Nat) (E : R → R) : Prop :=
  ∀ eps : R, (0 : R) < eps → ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → absLe (E k) (eps * powF k m)

/-- One-sided lower asymptotic `f(k) >= L(k) - o(k^m)`. -/
def IsLowerAsymp (m : Nat) (f L : R → R) : Prop :=
  ∀ eps : R, (0 : R) < eps → ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → L k - eps * powF k m ≤ f k

/-- One-sided upper asymptotic `f(k) <= U(k) + o(k^m)`. -/
def IsUpperAsymp (m : Nat) (f U : R → R) : Prop :=
  ∀ eps : R, (0 : R) < eps → ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → f k ≤ U k + eps * powF k m

/-- Monotonicity of `IsLowerAsymp`: weakening the leading lower bound preserves `IsLowerAsymp`. -/
theorem isLowerAsymp_mono {m : Nat} {f L1 L2 : R → R}
    (h1 : IsLowerAsymp m f L1) (hle : ∀ k : R, (0 : R) < k → L2 k ≤ L1 k) :
    IsLowerAsymp m f L2 := by
  intro eps heps
  rcases h1 eps heps with ⟨K, hK, hbd⟩
  refine ⟨K, hK, ?_⟩
  intro k hk
  have hkpos : (0 : R) < k := lt_of_lt_of_le hK hk
  exact OrderedField.le_trans (add_le_add_right (hle k hkpos) (-(eps * powF k m))) (hbd k hk)

/-- Finite sum over `0 .. n-1` in an `OrderedField R`. -/
def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

/-- Finite PSD spectral quadratic form: `sum_{m=0}^{n-1} p_m * w_m >= 0`. -/
theorem fin_psd_sum_nonneg (n : Nat) (p w : Nat → R)
    (hp : ∀ m, m < n → (0 : R) ≤ p m)
    (hw : ∀ m, m < n → (0 : R) ≤ w m) :
    (0 : R) ≤ finSum n (fun m => p m * w m) := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    unfold finSum
    exact add_nonneg
      (ih (fun m hm => hp m (Nat.lt_succ_of_lt hm)) (fun m hm => hw m (Nat.lt_succ_of_lt hm)))
      (OrderedField.mul_nonneg (hp k (Nat.lt_succ_self k)) (hw k (Nat.lt_succ_self k)))

/-- Mirror Neumann positive-operator trace-drop inequality. -/
theorem positive_operator_trace_drop_neumann {N_N s_ext trQ I_K I_comp : R}
    (hdual : s_ext + trQ ≤ N_N)
    (hsplit : trQ = I_K + I_comp)
    (hcomp : (0 : R) ≤ I_comp) :
    s_ext + I_K ≤ N_N := by
  have h1 : I_K ≤ I_K + I_comp := by
    have h := OrderedField.add_le_add_left 0 I_comp I_K hcomp
    rwa [add_zero] at h
  rw [← hsplit] at h1
  exact OrderedField.le_trans (OrderedField.add_le_add_left I_K trQ s_ext h1) hdual

/-- Mirror Dirichlet positive-operator trace-drop inequality. -/
theorem positive_operator_trace_drop_dirichlet {N_D s_ext trQ I_K I_comp : R}
    (hdual : N_D ≤ s_ext - trQ)
    (hsplit : trQ = I_K + I_comp)
    (hcomp : (0 : R) ≤ I_comp) :
    N_D ≤ s_ext - I_K := by
  have h1 : I_K ≤ I_K + I_comp := by
    have h := OrderedField.add_le_add_left 0 I_comp I_K hcomp
    rwa [add_zero] at h
  rw [← hsplit] at h1
  have h2 : s_ext - trQ ≤ s_ext - I_K :=
    OrderedField.add_le_add_left (-trQ) (-I_K) s_ext (neg_le_neg h1)
  exact OrderedField.le_trans hdual h2

end CoreAsymptotics

-- ============================================================================
-- SECTION 1: Tiered-Harmonic Unitarity & Symplectic Single-Bounce Reduction
-- ============================================================================

section TieredUnitarity

variable {R : Type} [OrderedField R]

theorem tiered_unitarity_per_state_deg2 {mu0 z2 r2 : R} (hz2 : absLe z2 r2) :
    mu0 - r2 ≤ mu0 - z2 :=
  OrderedField.add_le_add_left (-r2) (-z2) mu0 (neg_le_neg hz2.2)

theorem tiered_unitarity_per_state_deg3 {mu0 z2 z3 r2 r3 : R}
    (hz2 : absLe z2 r2) (hz3 : absLe z3 r3) :
    (mu0 - r2 - r3 ≤ mu0 - z2 - z3) ∧ (mu0 - r3 ≤ mu0 - z3) := by
  constructor
  · have h1 : mu0 - r2 ≤ mu0 - z2 :=
      OrderedField.add_le_add_left (-r2) (-z2) mu0 (neg_le_neg hz2.2)
    exact add_le_add h1 (neg_le_neg hz3.2)
  · exact OrderedField.add_le_add_left (-r3) (-z3) mu0 (neg_le_neg hz3.2)

/-- Exact Degree-2 Tiered-Harmonic Summation Identity. -/
theorem tiered_harmonic_identity_deg2 (mu0 r2 m rho rho1 rho2 : R) :
    mu0 * rho2 + (mu0 - r2) * (rho1 - rho2) - m * (rho - rho1)
      = mu0 * rho1 - r2 * (rho1 - rho2) - m * (rho - rho1) := by
  rw [right_distrib_sub, left_distrib_sub]
  simp only [sub_eq_add_neg]
  have hcan :
      mu0 * rho2 + (mu0 * rho1 + -(mu0 * rho2) + -(r2 * (rho1 + -rho2))) + -(m * (rho + -rho1))
      = (mu0 * rho2 + -(mu0 * rho2))
        + (mu0 * rho1 + -(r2 * (rho1 + -rho2)) + -(m * (rho + -rho1))) := by ac_rfl
  rw [hcan, add_right_neg, OrderedField.zero_add]

/-- Exact Degree-3 Tiered-Harmonic Summation Identity. -/
theorem tiered_harmonic_identity_deg3 (mu0 r2 r3 m rho rho1 rho2 rho3 : R) :
    mu0 * rho3 + (mu0 - r3) * (rho2 - rho3) + (mu0 - r2 - r3) * (rho1 - rho2)
    - m * (rho - rho1)
      = mu0 * rho1 - r2 * (rho1 - rho2) - r3 * (rho1 - rho3) - m * (rho - rho1) := by
  simp only [sub_eq_add_neg, OrderedField.left_distrib, right_distrib, mul_neg, neg_mul, neg_add, neg_neg]
  have hcan :
      mu0 * rho3 + (mu0 * rho2 + -(mu0 * rho3) + (-(r3 * rho2) + r3 * rho3))
      + (mu0 * rho1 + -(mu0 * rho2) + (-(r2 * rho1) + r2 * rho2) + (-(r3 * rho1) + r3 * rho2))
      + (-(m * rho) + m * rho1)
      = (mu0 * rho3 + -(mu0 * rho3))
        + (mu0 * rho2 + -(mu0 * rho2))
        + (-(r3 * rho2) + r3 * rho2)
        + (mu0 * rho1 + (-(r2 * rho1) + r2 * rho2) + (-(r3 * rho1) + r3 * rho3)
           + (-(m * rho) + m * rho1)) := by ac_rfl
  have hL :
      mu0 * rho3 + (mu0 * rho2 + -(r3 * rho2) + (-(mu0 * rho3) + r3 * rho3))
      + (mu0 * rho1 + -(r2 * rho1) + -(r3 * rho1) + (-(mu0 * rho2) + r2 * rho2 + r3 * rho2))
      + (-(m * rho) + m * rho1)
      = mu0 * rho3 + (mu0 * rho2 + -(mu0 * rho3) + (-(r3 * rho2) + r3 * rho3))
        + (mu0 * rho1 + -(mu0 * rho2) + (-(r2 * rho1) + r2 * rho2) + (-(r3 * rho1) + r3 * rho2))
        + (-(m * rho) + m * rho1) := by ac_rfl
  rw [hL, hcan, add_right_neg, add_right_neg, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add, OrderedField.zero_add]

def tieredLB2 (mu0 r2 m rho rho1 rho2 : R) : R :=
  mu0 * rho1 - r2 * (rho1 - rho2) - m * (rho - rho1)

def tieredLB3 (mu0 r2 r3 m rho rho1 rho2 rho3 : R) : R :=
  mu0 * rho1 - r2 * (rho1 - rho2) - r3 * (rho1 - rho3) - m * (rho - rho1)

theorem tieredLB2_convex (mu0 r2 m : R) : tieredLB2 mu0 r2 m 1 1 1 = mu0 := by
  unfold tieredLB2; rw [sub_self, mul_zero, mul_zero, mul_one, sub_eq_add_neg, neg_zero, add_zero,
                        sub_eq_add_neg, neg_zero, add_zero]

theorem tieredLB3_convex (mu0 r2 r3 m : R) : tieredLB3 mu0 r2 r3 m 1 1 1 1 = mu0 := by
  unfold tieredLB3; rw [sub_self, mul_zero, mul_zero, mul_zero, mul_one]
  simp only [sub_eq_add_neg, neg_zero, add_zero]

/-- **Exact Symplectic Single-Bounce Reduction for `P_2^{fl,rat}` (0 PO, all `d >= 2`):**
    Because `kappa : I_1 -> I` is an injective measure-preserving map,
    `rho1 - rho2 <= rho - rho1 <= 1 - rho1`, which collapses `tieredLB2` to the
    pure single-bounce lower bound `(288/625) * rho1 - 83/625`. -/
theorem symplectic_p2fl_single_bounce_lb {rho rho1 rho2 : R}
    (hsymp : rho1 - rho2 ≤ rho - rho1) (hcauchy : rho ≤ 1) :
    ratF 288 625 * rho1 - ratF 83 625 ≤ tieredLB2 p2flMu p2flA2 p2flFloor rho rho1 rho2 := by
  have h1 : rho - rho1 ≤ 1 - rho1 := add_le_add_right hcauchy (-rho1)
  have h2 : rho1 - rho2 ≤ 1 - rho1 := OrderedField.le_trans hsymp h1
  have ha2_nn : (0 : R) ≤ p2flA2 := div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))
  have hm_nn : (0 : R) ≤ p2flFloor := div_nonneg (ofNatF_nonneg _) (ofNatF_pos (by decide))
  have ht1 : -(p2flA2 * (1 - rho1)) ≤ -(p2flA2 * (rho1 - rho2)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left h2 ha2_nn)
  have ht2 : -(p2flFloor * (1 - rho1)) ≤ -(p2flFloor * (rho - rho1)) :=
    neg_le_neg (mul_le_mul_of_nonneg_left h1 hm_nn)
  have hcomb : p2flMu * rho1 - p2flA2 * (1 - rho1) - p2flFloor * (1 - rho1)
      ≤ tieredLB2 p2flMu p2flA2 p2flFloor rho rho1 rho2 := by
    unfold tieredLB2
    simp only [sub_eq_add_neg]
    exact add_le_add (OrderedField.add_le_add_left _ _ (p2flMu * rho1) ht1) ht2
  have hid : p2flMu * rho1 - p2flA2 * (1 - rho1) - p2flFloor * (1 - rho1)
      = ratF 288 625 * rho1 - ratF 83 625 := by
    rw [left_distrib_sub, left_distrib_sub, mul_one, mul_one]
    have hcoeff1 : (p2flMu : R) + p2flA2 + p2flFloor = ratF 288 625 := by
      unfold p2flMu p2flA2 p2flFloor ratF
      rw [ofNatF_div_add (by decide) (by decide), ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    have hcoeff2 : (p2flA2 : R) + p2flFloor = ratF 83 625 := by
      unfold p2flA2 p2flFloor ratF
      rw [ofNatF_div_add (by decide) (by decide)]
      exact ofNatF_div_eq (by decide) (by decide) (by decide)
    rw [← hcoeff1, ← hcoeff2]
    simp only [right_distrib, sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  rwa [hid] at hcomb

/-- **Exact Single-Bounce Threshold `rho1 > 319/384 ==> 4 * ((288/625)*rho1 - 83/625) > 1`:** -/
theorem symplectic_p2fl_threshold {rho1 : R} (hr1 : ratF 319 384 < rho1) :
    (1 : R) < ofNatF 4 * (ratF 288 625 * rho1 - ratF 83 625) := by
  have hpos : (0 : R) < ratF 288 625 := div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))
  have h1 := mul_lt_mul_of_pos_left hr1 hpos
  have h2 := add_lt_add_right h1 (-(ratF 83 625))
  have h3 := mul_lt_mul_of_pos_left h2 (ofNatF_pos (R := R) (n := 4) (by decide))
  have heq : (ofNatF 4 : R) * (ratF 288 625 * ratF 319 384 + -(ratF 83 625)) = 1 := by
    have hm : (ratF 288 625 : R) * ratF 319 384 = ratF (288 * 319) (625 * 384) := by
      unfold ratF; rw [ofNatF_div_mul (by decide) (by decide)]
    rw [hm, ← sub_eq_add_neg, ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF
    rw [div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    have h1r : (1 : R) = ofNatF 1 / ofNatF 1 := by
      change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
    rw [h1r]
    exact ofNatF_div_eq (by decide) (by decide) (by decide)
  rwa [heq] at h3

end TieredUnitarity

-- ============================================================================
-- SECTION 2: Neumann Mirror Duality & Unified Dirichlet Asymptotic Assembly
-- ============================================================================

section MainAssemblies

variable {R : Type} [OrderedField R]

/-- Analytic interface for a smooth bounded exterior-nontrapping domain in `R^d` (`d >= 2`)
    under Neumann boundary conditions (Theorems 1 and 2 in `paper.md`). -/
structure NeumannAnalyticHyp (R : Type) [OrderedField R] where
  d : Nat
  hd : 2 ≤ d
  N_N : R → R
  W_d : R → R
  B_d : R → R
  s_ext_N : R → R
  trQ : R → R
  b0 : R
  hb0 : (0 : R) < b0
  hBd_eq : ∀ k : R, B_d k = b0 * powF k (d - 1)
  hDuality : ∀ k : R, (0 : R) < k → s_ext_N k + trQ k ≤ N_N k
  hPhase : IsLittleO (d - 1) (fun k => s_ext_N k - (W_d k - B_d k))

/-- Master Neumann Boundary-Surplus Assembly. -/
theorem theorem_neumann_master_surplus (H : NeumannAnalyticHyp R) (L : R)
    (htr : IsLowerAsymp (H.d - 1) H.trQ (fun k => ofNatF 4 * L * H.B_d k)) :
    IsLowerAsymp (H.d - 1) H.N_N (fun k => H.W_d k + (ofNatF 4 * L - 1) * H.B_d k) := by
  intro eps heps
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have heps2 : (0 : R) < eps / ofNatF 2 := div_pos heps h2pos
  rcases H.hPhase (eps / ofNatF 2) heps2 with ⟨K1, hK1, hP1⟩
  rcases htr (eps / ofNatF 2) heps2 with ⟨K2, hK2, hP2⟩
  refine ⟨maxF K1 K2, lt_of_lt_of_le hK1 (le_maxF_left K1 K2), ?_⟩
  intro k hk
  have hk1 : K1 ≤ k := OrderedField.le_trans (le_maxF_left K1 K2) hk
  have hk2 : K2 ≤ k := OrderedField.le_trans (le_maxF_right K1 K2) hk
  have hkpos : (0 : R) < k := lt_of_lt_of_le hK1 hk1
  have hphase_lo : H.W_d k - H.B_d k - (eps / ofNatF 2) * powF k (H.d - 1) ≤ H.s_ext_N k := by
    have h := (hP1 k hk1).1
    have hadd := add_le_add_right h (H.W_d k - H.B_d k)
    rw [sub_add_cancel] at hadd
    have hcomm : -((eps / ofNatF 2) * powF k (H.d - 1)) + (H.W_d k - H.B_d k)
        = H.W_d k - H.B_d k - (eps / ofNatF 2) * powF k (H.d - 1) := by
      simp only [sub_eq_add_neg]; ac_rfl
    rwa [hcomm] at hadd
  have htr_lo : ofNatF 4 * L * H.B_d k - (eps / ofNatF 2) * powF k (H.d - 1) ≤ H.trQ k := hP2 k hk2
  have hsum := add_le_add hphase_lo htr_lo
  have hcomb := OrderedField.le_trans hsum (H.hDuality k hkpos)
  have hhalf : (eps / ofNatF 2) * powF k (H.d - 1) + (eps / ofNatF 2) * powF k (H.d - 1)
      = eps * powF k (H.d - 1) := by
    rw [← right_distrib, ← add_div]
    have h2e : eps + eps = eps * ofNatF 2 := by
      change eps + eps = eps * (1 + 1); rw [OrderedField.left_distrib, mul_one]
    rw [h2e, mul_div_cancel eps (ofNatF 2) (ne_zero_of_pos h2pos)]
  have hrew :
      (H.W_d k - H.B_d k - (eps / ofNatF 2) * powF k (H.d - 1))
      + (ofNatF 4 * L * H.B_d k - (eps / ofNatF 2) * powF k (H.d - 1))
      = H.W_d k + (ofNatF 4 * L - 1) * H.B_d k - eps * powF k (H.d - 1) := by
    rw [right_distrib_sub, OrderedField.one_mul, ← hhalf]
    simp only [sub_eq_add_neg, neg_add]; ac_rfl
  rwa [hrew] at hcomb

private theorem sub_half_mul (a p : R) :
    a * p - (a / ofNatF 2) * p = (a / ofNatF 2) * p := by
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have hsum : (a / ofNatF 2) * p + (a / ofNatF 2) * p = a * p := by
    rw [← right_distrib, ← add_div]
    have hd : a + a = a * ofNatF 2 := by
      change a + a = a * (1 + 1); rw [OrderedField.left_distrib, mul_one]
    rw [hd, mul_div_cancel a (ofNatF 2) (ne_zero_of_pos h2pos)]
  rw [← hsum, add_sub_cancel]

/-- Strict Asymptotic Neumann Polya from Positive Surplus `4 * L > 1`. -/
theorem theorem_neumann_strict_polya (H : NeumannAnalyticHyp R) (L : R)
    (htr : IsLowerAsymp (H.d - 1) H.trQ (fun k => ofNatF 4 * L * H.B_d k))
    (hsurp : (1 : R) < ofNatF 4 * L) :
    ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → H.W_d k < H.N_N k := by
  have hsurp_pos : (0 : R) < ofNatF 4 * L - 1 := sub_pos_of_lt hsurp
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  let eps : R := ((ofNatF 4 * L - 1) * H.b0) / ofNatF 2
  have heps : (0 : R) < eps := div_pos (mul_pos hsurp_pos H.hb0) h2pos
  rcases theorem_neumann_master_surplus H L htr eps heps with ⟨K, hK, hbound⟩
  refine ⟨K, hK, ?_⟩
  intro k hk
  have hkpos : (0 : R) < k := lt_of_lt_of_le hK hk
  have hpow : (0 : R) < powF k (H.d - 1) := powF_pos hkpos (H.d - 1)
  have hb := hbound k hk
  dsimp only at hb
  rw [H.hBd_eq k] at hb
  have hpos_term : (0 : R) < (ofNatF 4 * L - 1) * (H.b0 * powF k (H.d - 1)) - eps * powF k (H.d - 1) := by
    rw [← OrderedField.mul_assoc, sub_half_mul ((ofNatF 4 * L - 1) * H.b0) (powF k (H.d - 1))]
    exact mul_pos heps hpow
  have hlt : H.W_d k < H.W_d k + ((ofNatF 4 * L - 1) * (H.b0 * powF k (H.d - 1)) - eps * powF k (H.d - 1)) := by
    have h := add_lt_add_left hpos_term (H.W_d k)
    rwa [add_zero] at h
  have hassoc : H.W_d k + ((ofNatF 4 * L - 1) * (H.b0 * powF k (H.d - 1)) - eps * powF k (H.d - 1))
      = H.W_d k + (ofNatF 4 * L - 1) * (H.b0 * powF k (H.d - 1)) - eps * powF k (H.d - 1) := by
    simp only [sub_eq_add_neg]; ac_rfl
  rw [hassoc] at hlt
  exact lt_of_lt_of_le hlt hb

/-- **Main Unconditional Zero-PO Degree-2 Tiered Assembly (`P_2^{fl,rat}`, all `d >= 2`):**
    Takes the 2-stratum trace lower bound directly from Theorem 3.4, applies
    `tiered_harmonic_identity_deg2` by summation by parts, and deduces strict
    asymptotic Neumann Polya. Requires ZERO periodic-orbit theorems. -/
theorem theorem_neumann_p2fl_tiered_zero_po (H : NeumannAnalyticHyp R)
    (rho rho1 rho2 : R)
    (hstrata : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * (p2flMu * rho2 + (p2flMu - p2flA2) * (rho1 - rho2)
                            - p2flFloor * (rho - rho1)) * H.B_d k))
    (hsurp : (1 : R) < ofNatF 4 * tieredLB2 p2flMu p2flA2 p2flFloor rho rho1 rho2) :
    ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → H.W_d k < H.N_N k := by
  have htr : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * tieredLB2 p2flMu p2flA2 p2flFloor rho rho1 rho2 * H.B_d k) := by
    simpa only [tiered_harmonic_identity_deg2, tieredLB2] using hstrata
  exact theorem_neumann_strict_polya H _ htr hsurp

/-- **Main Unconditional Zero-PO Symplectic Single-Bounce Assembly (all `d >= 2`):**
    Chains `tiered_harmonic_identity_deg2`, `symplectic_p2fl_single_bounce_lb`,
    and `symplectic_p2fl_threshold` to prove strict asymptotic Neumann Polya
    strictly from `rho1 > 319/384`, `rho1 - rho2 <= rho - rho1`, and `rho <= 1`. -/
theorem theorem_neumann_p2fl_symplectic_zero_po (H : NeumannAnalyticHyp R)
    (rho rho1 rho2 : R)
    (hsymp : rho1 - rho2 ≤ rho - rho1)
    (hcauchy : rho ≤ 1)
    (hr1 : ratF 319 384 < rho1)
    (hstrata : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * (p2flMu * rho2 + (p2flMu - p2flA2) * (rho1 - rho2)
                            - p2flFloor * (rho - rho1)) * H.B_d k)) :
    ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → H.W_d k < H.N_N k := by
  have hsurp : (1 : R) < ofNatF 4 * tieredLB2 p2flMu p2flA2 p2flFloor rho rho1 rho2 :=
    lt_of_lt_of_le (symplectic_p2fl_threshold hr1)
      (mul_le_mul_of_nonneg_left (symplectic_p2fl_single_bounce_lb hsymp hcauchy) (ofNatF_nonneg 4))
  exact theorem_neumann_p2fl_tiered_zero_po H rho rho1 rho2 hstrata hsurp

/-- **Degree-3 Pure Positive-Operator Tiered Assembly (`P_3^{+,rat}`, wired via `tiered_harmonic_identity_deg3`):**
    Applies unconditionally on smooth convex domains (via exact conjugacy + [Vor94])
    and conditionally on non-convex domains satisfying `Vol(P'_3) = 0`. -/
theorem theorem_neumann_p3plus_tiered (H : NeumannAnalyticHyp R)
    (rho1 rho2 rho3 : R)
    (hstrata : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * (p3pMu * rho3
                            + (p3pMu - ratF 197 4000) * (rho2 - rho3)
                            + (p3pMu - ratF 33 320 - ratF 197 4000) * (rho1 - rho2)
                            - 0 * (1 - rho1)) * H.B_d k))
    (hsurp : (1 : R) < ofNatF 4 * tieredLB3 p3pMu (ratF 33 320) (ratF 197 4000) 0 1 rho1 rho2 rho3) :
    ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → H.W_d k < H.N_N k := by
  have htr : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * tieredLB3 p3pMu (ratF 33 320) (ratF 197 4000) 0 1 rho1 rho2 rho3 * H.B_d k) := by
    simpa only [tiered_harmonic_identity_deg3, tieredLB3] using hstrata
  exact theorem_neumann_strict_polya H _ htr hsurp

/-- **Degree-3 Tiered Vaaler `P_3^V` Assembly (wired via `tiered_harmonic_identity_deg3`):** -/
theorem theorem_neumann_vaaler3_tiered (H : NeumannAnalyticHyp R)
    (rho rho1 rho2 rho3 : R)
    (hstrata : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * (vaaler3Mu * rho3
                            + (vaaler3Mu - ratF 13 200) * (rho2 - rho3)
                            + (vaaler3Mu - ratF 149 1000 - ratF 13 200) * (rho1 - rho2)
                            - vaaler3Floor * (rho - rho1)) * H.B_d k))
    (hsurp : (1 : R) < ofNatF 4 * tieredLB3 vaaler3Mu (ratF 149 1000) (ratF 13 200) vaaler3Floor rho rho1 rho2 rho3) :
    ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → H.W_d k < H.N_N k := by
  have htr : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * tieredLB3 vaaler3Mu (ratF 149 1000) (ratF 13 200) vaaler3Floor rho rho1 rho2 rho3 * H.B_d k) := by
    simpa only [tiered_harmonic_identity_deg3, tieredLB3] using hstrata
  exact theorem_neumann_strict_polya H _ htr hsurp

/-- **Smooth Convex Neumann Corollaries (all `d >= 2`):**
    1. Zero-PO `P_2^{fl,rat}`: `+ (39/125) B_d - o(k^{d-1})` (all `d >= 2`, zero PO),
    2. Pure positive `P_3^{+,rat}`: `+ (9/25) B_d - o(k^{d-1})` (all `d >= 2`, via conjugacy + [Vor94]),
    3. Vaaler `P_3^V`: `+ (1/2) B_d - o(k^{d-1})` (all `d >= 2`, via conjugacy + [Vor94]),
    4. Vaaler `P_4^V`: `+ (3/5) B_2 - o(k)` (`d = 2`, via conjugacy + [GK12]). -/
theorem theorem_neumann_convex_p2fl_zero_po (H : NeumannAnalyticHyp R)
    (htr : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * tieredLB2 p2flMu p2flA2 p2flFloor 1 1 1 * H.B_d k)) :
    IsLowerAsymp (H.d - 1) H.N_N (fun k => H.W_d k + ratF 39 125 * H.B_d k) := by
  rw [tieredLB2_convex] at htr
  have h := theorem_neumann_master_surplus H p2flMu htr
  rwa [p2fl_convex_surplus] at h

theorem theorem_neumann_convex_p3plus_all_dim (H : NeumannAnalyticHyp R)
    (htr : IsLowerAsymp (H.d - 1) H.trQ
      (fun k => ofNatF 4 * tieredLB3 p3pMu (ratF 33 320) (ratF 197 4000) 0 1 1 1 1 * H.B_d k)) :
    IsLowerAsymp (H.d - 1) H.N_N (fun k => H.W_d k + ratF 9 25 * H.B_d k) := by
  rw [tieredLB3_convex] at htr
  have h := theorem_neumann_master_surplus H p3pMu htr
  rwa [p3p_convex_surplus] at h

theorem theorem_neumann_convex_vaaler3_all_dim (H : NeumannAnalyticHyp R)
    (htr : IsLowerAsymp (H.d - 1) H.trQ (fun k => ofNatF 4 * vaaler3Mu * H.B_d k)) :
    IsLowerAsymp (H.d - 1) H.N_N (fun k => H.W_d k + ratF 1 2 * H.B_d k) := by
  have h := theorem_neumann_master_surplus H vaaler3Mu htr
  rwa [vaaler3_convex_surplus] at h

theorem theorem_neumann_convex_vaaler4_dim2 (H : NeumannAnalyticHyp R)
    (_hd2 : H.d = 2)
    (htr : IsLowerAsymp (H.d - 1) H.trQ (fun k => ofNatF 4 * vaaler4Mu * H.B_d k)) :
    IsLowerAsymp (H.d - 1) H.N_N (fun k => H.W_d k + ratF 3 5 * H.B_d k) := by
  have h := theorem_neumann_master_surplus H vaaler4Mu htr
  rwa [vaaler4_convex_surplus] at h

/-- **Multiply-Connected Neumann Bracketing Theorem (all `d >= 2`, smooth outer boundary & smooth holes):** -/
theorem theorem_neumann_multiply_connected_bracketing
    (d : Nat) (N_Om N_out N_H W_Om W_out W_H B_Om B_out B_H : R → R)
    (c_out a_out a_H s0 : R)
    (ha_out : (0 : R) < a_out) (ha_H : (0 : R) < a_H) (hs0 : (0 : R) < s0)
    (hW : ∀ k, W_Om k = W_out k - W_H k)
    (hBout : ∀ k, B_out k = a_out * (s0 * powF k (d - 1)))
    (hBH : ∀ k, B_H k = a_H * (s0 * powF k (d - 1)))
    (hBOm : ∀ k, B_Om k = (a_out + a_H) * (s0 * powF k (d - 1)))
    (hBrack : ∀ k, (0 : R) < k → N_out k - N_H k ≤ N_Om k)
    (hOut : IsLowerAsymp (d - 1) N_out (fun k => W_out k + c_out * B_out k))
    (hHole : IsUpperAsymp (d - 1) N_H (fun k => W_H k + B_H k))
    (hArea : a_H < c_out * a_out) :
    IsLowerAsymp (d - 1) N_Om
      (fun k => W_Om k + ((c_out * a_out - a_H) / (a_out + a_H)) * B_Om k)
    ∧ (∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → W_Om k < N_Om k) := by
  have hsum_pos : (0 : R) < a_out + a_H := add_pos ha_out ha_H
  have hsum_ne : a_out + a_H ≠ 0 := ne_zero_of_pos hsum_pos
  have hcoeff_B : ∀ k, ((c_out * a_out - a_H) / (a_out + a_H)) * B_Om k
      = c_out * B_out k - B_H k := by
    intro k
    rw [hBOm k, hBout k, hBH k, ← OrderedField.mul_assoc, div_mul_cancel _ (a_out + a_H) hsum_ne,
        right_distrib_sub, OrderedField.mul_assoc]
  have hLower : IsLowerAsymp (d - 1) N_Om
      (fun k => W_Om k + ((c_out * a_out - a_H) / (a_out + a_H)) * B_Om k) := by
    intro eps heps
    have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
    have heps2 : (0 : R) < eps / ofNatF 2 := div_pos heps h2pos
    rcases hOut (eps / ofNatF 2) heps2 with ⟨K1, hK1, h1⟩
    rcases hHole (eps / ofNatF 2) heps2 with ⟨K2, hK2, h2⟩
    refine ⟨maxF K1 K2, lt_of_lt_of_le hK1 (le_maxF_left K1 K2), ?_⟩
    intro k hk
    have hk1 : K1 ≤ k := OrderedField.le_trans (le_maxF_left K1 K2) hk
    have hk2 : K2 ≤ k := OrderedField.le_trans (le_maxF_right K1 K2) hk
    have hkpos : (0 : R) < k := lt_of_lt_of_le hK1 hk1
    have hsub := add_le_add (h1 k hk1) (neg_le_neg (h2 k hk2))
    have hcomb := OrderedField.le_trans hsub (hBrack k hkpos)
    have hhalf : (eps / ofNatF 2) * powF k (d - 1) + (eps / ofNatF 2) * powF k (d - 1)
        = eps * powF k (d - 1) := by
      rw [← right_distrib, ← add_div]
      have h2e : eps + eps = eps * ofNatF 2 := by
        change eps + eps = eps * (1 + 1); rw [OrderedField.left_distrib, mul_one]
      rw [h2e, mul_div_cancel eps (ofNatF 2) (ne_zero_of_pos h2pos)]
    have hrew : (W_out k + c_out * B_out k - (eps / ofNatF 2) * powF k (d - 1))
        + -(W_H k + B_H k + (eps / ofNatF 2) * powF k (d - 1))
        = W_Om k + ((c_out * a_out - a_H) / (a_out + a_H)) * B_Om k - eps * powF k (d - 1) := by
      rw [hW k, hcoeff_B k, ← hhalf]
      simp only [sub_eq_add_neg, neg_add]; ac_rfl
    rwa [hrew] at hcomb
  refine ⟨hLower, ?_⟩
  have hdiff_pos : (0 : R) < c_out * a_out - a_H := sub_pos_of_lt hArea
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  let eps : R := ((c_out * a_out - a_H) * s0) / ofNatF 2
  have heps : (0 : R) < eps := div_pos (mul_pos hdiff_pos hs0) h2pos
  rcases hLower eps heps with ⟨K, hK, hbd⟩
  refine ⟨K, hK, ?_⟩
  intro k hk
  have hkpos : (0 : R) < k := lt_of_lt_of_le hK hk
  have hpow : (0 : R) < powF k (d - 1) := powF_pos hkpos (d - 1)
  have h1orig := hbd k hk
  dsimp only at h1orig
  rw [hcoeff_B k, hBout k, hBH k] at h1orig
  have hpos_term : (0 : R) < (c_out * a_out - a_H) * (s0 * powF k (d - 1)) - eps * powF k (d - 1) := by
    rw [← OrderedField.mul_assoc, sub_half_mul ((c_out * a_out - a_H) * s0) (powF k (d - 1))]
    exact mul_pos heps hpow
  have hlt : W_Om k < W_Om k + ((c_out * a_out - a_H) * (s0 * powF k (d - 1)) - eps * powF k (d - 1)) := by
    have h := add_lt_add_left hpos_term (W_Om k)
    rwa [add_zero] at h
  have hassoc : W_Om k + ((c_out * a_out - a_H) * (s0 * powF k (d - 1)) - eps * powF k (d - 1))
      = W_Om k + (c_out * a_out - a_H) * (s0 * powF k (d - 1)) - eps * powF k (d - 1) := by
    simp only [sub_eq_add_neg]; ac_rfl
  rw [hassoc] at hlt
  have hrew2 : c_out * (a_out * (s0 * powF k (d - 1))) - a_H * (s0 * powF k (d - 1))
      = (c_out * a_out - a_H) * (s0 * powF k (d - 1)) := by
    rw [right_distrib_sub, OrderedField.mul_assoc]
  rw [hrew2] at h1orig
  exact lt_of_lt_of_le hlt h1orig

/-- Unified Sharpened Dirichlet Corollary (given the companion Dirichlet duality, doi:10.5281/zenodo.25428329). -/
theorem corollary_dirichlet_tiered_unified
    (d : Nat) (N_D W_d B_d s_ext_D trQ : R → R) (b0 L : R)
    (hb0 : (0 : R) < b0)
    (hBd_eq : ∀ k, B_d k = b0 * powF k (d - 1))
    (hDuality : ∀ k, (0 : R) < k → N_D k ≤ s_ext_D k - trQ k)
    (hPhase : IsLittleO (d - 1) (fun k => s_ext_D k - (W_d k + B_d k)))
    (htr : IsLowerAsymp (d - 1) trQ (fun k => ofNatF 4 * L * B_d k))
    (hsurp : (1 : R) < ofNatF 4 * L) :
    IsUpperAsymp (d - 1) N_D (fun k => W_d k - (ofNatF 4 * L - 1) * B_d k)
    ∧ (∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k → N_D k < W_d k) := by
  have hUpper : IsUpperAsymp (d - 1) N_D (fun k => W_d k - (ofNatF 4 * L - 1) * B_d k) := by
    intro eps heps
    have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
    have heps2 : (0 : R) < eps / ofNatF 2 := div_pos heps h2pos
    rcases hPhase (eps / ofNatF 2) heps2 with ⟨K1, hK1, hP1⟩
    rcases htr (eps / ofNatF 2) heps2 with ⟨K2, hK2, hP2⟩
    refine ⟨maxF K1 K2, lt_of_lt_of_le hK1 (le_maxF_left K1 K2), ?_⟩
    intro k hk
    have hk1 : K1 ≤ k := OrderedField.le_trans (le_maxF_left K1 K2) hk
    have hk2 : K2 ≤ k := OrderedField.le_trans (le_maxF_right K1 K2) hk
    have hkpos : (0 : R) < k := lt_of_lt_of_le hK1 hk1
    have hp_hi : s_ext_D k ≤ W_d k + B_d k + (eps / ofNatF 2) * powF k (d - 1) := by
      have h := add_le_add_right (hP1 k hk1).2 (W_d k + B_d k)
      rw [sub_add_cancel] at h
      rwa [OrderedField.add_comm ((eps / ofNatF 2) * powF k (d - 1))] at h
    have hcomb := OrderedField.le_trans (hDuality k hkpos) (add_le_add hp_hi (neg_le_neg (hP2 k hk2)))
    have hhalf : (eps / ofNatF 2) * powF k (d - 1) + (eps / ofNatF 2) * powF k (d - 1)
        = eps * powF k (d - 1) := by
      rw [← right_distrib, ← add_div]
      have h2e : eps + eps = eps * ofNatF 2 := by
        change eps + eps = eps * (1 + 1); rw [OrderedField.left_distrib, mul_one]
      rw [h2e, mul_div_cancel eps (ofNatF 2) (ne_zero_of_pos h2pos)]
    have hrew : (W_d k + B_d k + (eps / ofNatF 2) * powF k (d - 1))
        + -(ofNatF 4 * L * B_d k - (eps / ofNatF 2) * powF k (d - 1))
        = W_d k - (ofNatF 4 * L - 1) * B_d k + eps * powF k (d - 1) := by
      rw [right_distrib_sub, OrderedField.one_mul, ← hhalf]
      simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
    rwa [hrew] at hcomb
  refine ⟨hUpper, ?_⟩
  have hsurp_pos : (0 : R) < ofNatF 4 * L - 1 := sub_pos_of_lt hsurp
  have h2pos : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  let eps : R := ((ofNatF 4 * L - 1) * b0) / ofNatF 2
  have heps : (0 : R) < eps := div_pos (mul_pos hsurp_pos hb0) h2pos
  rcases hUpper eps heps with ⟨K, hK, hbd⟩
  refine ⟨K, hK, ?_⟩
  intro k hk
  have hkpos : (0 : R) < k := lt_of_lt_of_le hK hk
  have hpow : (0 : R) < powF k (d - 1) := powF_pos hkpos (d - 1)
  have h1 := hbd k hk
  dsimp only at h1
  rw [hBd_eq k] at h1
  have hpos_term : (0 : R) < (ofNatF 4 * L - 1) * (b0 * powF k (d - 1)) - eps * powF k (d - 1) := by
    rw [← OrderedField.mul_assoc, sub_half_mul ((ofNatF 4 * L - 1) * b0) (powF k (d - 1))]
    exact mul_pos heps hpow
  have hlt : W_d k - ((ofNatF 4 * L - 1) * (b0 * powF k (d - 1)) - eps * powF k (d - 1)) < W_d k := by
    apply lt_of_sub_pos
    have hdiff : W_d k - (W_d k - ((ofNatF 4 * L - 1) * (b0 * powF k (d - 1)) - eps * powF k (d - 1)))
        = (ofNatF 4 * L - 1) * (b0 * powF k (d - 1)) - eps * powF k (d - 1) := by
      simp only [sub_eq_add_neg, neg_add, neg_neg]
      rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
    rwa [hdiff]
  have hrew : W_d k - ((ofNatF 4 * L - 1) * (b0 * powF k (d - 1)) - eps * powF k (d - 1))
      = W_d k - (ofNatF 4 * L - 1) * (b0 * powF k (d - 1)) + eps * powF k (d - 1) := by
    simp only [sub_eq_add_neg, neg_add, neg_neg]; ac_rfl
  rw [hrew] at hlt
  exact lt_of_le_of_lt h1 hlt

end MainAssemblies

-- ============================================================================
-- SECTION 3: C99 Interval-Certified Rational Witnesses (Zero Uncertified Floats)
-- ============================================================================

section CertifiedWitnesses

variable {R : Type} [OrderedField R]

/-- Helper: strict inequality `319/384 < p/q` from natural cross-multiplication. -/
private theorem gt_symplectic_thresh {p q : Nat} (hq : 0 < q) (h : 319 * q < p * 384) :
    (ratF 319 384 : R) < ratF p q := by
  unfold ratF
  exact ofNatF_div_lt (by decide) hq h

/-- Certified Witness 1 (3D Axisymmetric Peanut `eps = 0.85`, 12.3:1 pinch, genuinely new in `d = 3`).
    Rational lower bound `8740/10000 <= 0.874038` from `results/certify_rays_c99.txt` (line `3D Peanut eps=0.85`,
    `rat_r1=8740/10000`, verified against `results/certify_rays_c99.txt` by `code/crosscheck_results.py`). -/
theorem witness_3d_peanut85_c99_certified :
    (ratF 319 384 : R) < ratF 8740 10000
    ∧ (1 : R) < ofNatF 4 * (ratF 288 625 * ratF 8740 10000 - ratF 83 625) :=
  ⟨gt_symplectic_thresh (by decide) (by decide),
   symplectic_p2fl_threshold (gt_symplectic_thresh (by decide) (by decide))⟩

/-- Certified Witness 2 (3D Axisymmetric Star `P_4`, `eps = 0.45`, genuinely new in `d = 3`).
    Rational lower bound `8868/10000 <= 0.886894` from `results/certify_rays_c99.txt` (line `3D Star P4 eps=0.45`,
    `rat_r1=8868/10000`, verified against `results/certify_rays_c99.txt` by `code/crosscheck_results.py`). -/
theorem witness_3d_starP4_45_c99_certified :
    (ratF 319 384 : R) < ratF 8868 10000
    ∧ (1 : R) < ofNatF 4 * (ratF 288 625 * ratF 8868 10000 - ratF 83 625) :=
  ⟨gt_symplectic_thresh (by decide) (by decide),
   symplectic_p2fl_threshold (gt_symplectic_thresh (by decide) (by decide))⟩

/-- Certified Witness 3 (2D Peanut `eps = 0.75`, 7:1 pinch, cross-method illustration).
    Rational lower bound `8531/10000 <= 0.853156` from `results/certify_rays_c99.txt` (line `2D Peanut eps=0.75`,
    `rat_r1=8531/10000`, verified against `results/certify_rays_c99.txt` by `code/crosscheck_results.py`). -/
theorem witness_2d_peanut75_c99_certified :
    (ratF 319 384 : R) < ratF 8531 10000
    ∧ (1 : R) < ofNatF 4 * (ratF 288 625 * ratF 8531 10000 - ratF 83 625) :=
  ⟨gt_symplectic_thresh (by decide) (by decide),
   symplectic_p2fl_threshold (gt_symplectic_thresh (by decide) (by decide))⟩

/-- Certified Witness 4 (2D Cassini Dumbbell `b/a = 1.01`, 10:1 pinch, cross-method illustration).
    Rational lower bound `8641/10000 <= 0.864156` from `results/certify_rays_c99.txt` (line `2D Cassini b/a=1.01`,
    `rat_r1=8641/10000`, verified against `results/certify_rays_c99.txt` by `code/crosscheck_results.py`). -/
theorem witness_2d_cassini101_c99_certified :
    (ratF 319 384 : R) < ratF 8641 10000
    ∧ (1 : R) < ofNatF 4 * (ratF 288 625 * ratF 8641 10000 - ratF 83 625) :=
  ⟨gt_symplectic_thresh (by decide) (by decide),
   symplectic_p2fl_threshold (gt_symplectic_thresh (by decide) (by decide))⟩

/-- Certified Witness 5 (2D 4-Lobe Star `eps = 0.25`, cross-method illustration).
    Rational lower bound `8868/10000 <= 0.886842` from `results/certify_rays_c99.txt` (line `2D 4-star eps=0.25`,
    `rat_r1=8868/10000`, verified against `results/certify_rays_c99.txt` by `code/crosscheck_results.py`). -/
theorem witness_2d_4star25_c99_certified :
    (ratF 319 384 : R) < ratF 8868 10000
    ∧ (1 : R) < ofNatF 4 * (ratF 288 625 * ratF 8868 10000 - ratF 83 625) :=
  ⟨gt_symplectic_thresh (by decide) (by decide),
   symplectic_p2fl_threshold (gt_symplectic_thresh (by decide) (by decide))⟩

/-- Analytic Witness 6 (Convex-Hull Touching Fraction, all `d >= 2`, zero numerics).
    Any smooth exterior-nontrapping domain with hull-contact fraction `alpha_conv >= 7/8`
    (for example, a shallow radial graph over the unit ball supported in `<= 1/8` of `S^{d-1}`)
    satisfies `alpha_conv > 319/384` and strict asymptotic Neumann Polya with zero PO and zero numerics. -/
theorem witness_convex_hull_touching_all_dim :
    (ratF 319 384 : R) < ratF 7 8
    ∧ (1 : R) < ofNatF 4 * (ratF 288 625 * ratF 7 8 - ratF 83 625) :=
  ⟨gt_symplectic_thresh (by decide) (by decide),
   symplectic_p2fl_threshold (gt_symplectic_thresh (by decide) (by decide))⟩

/-- **Analytic Witness 7 (Multiply-Connected Punctured General Smooth Convex Domains, `d = 2` and `d >= 3`):**
    - In `d = 2`: any smooth non-Ivrii convex outer boundary (`c_out = 3/5`) punctured by smooth
      Ivrii-admissible holes of total perimeter `a_H = (1/2) a_out < (3/5) a_out` yields surplus `1/15`.
    - In `d >= 3`: any smooth non-Ivrii convex outer boundary (`c_out = 1/2`) punctured by smooth
      Ivrii-admissible holes of total area `a_H = (2/5) a_out < (1/2) a_out` yields surplus `1/14`. -/
theorem witness_multiply_connected_general_convex :
    ((ratF 1 2 : R) < ratF 3 5 * 1 ∧ ((ratF 3 5 : R) * 1 - ratF 1 2) / (1 + ratF 1 2) = ratF 1 15)
    ∧ ((ratF 2 5 : R) < ratF 1 2 * 1 ∧ ((ratF 1 2 : R) * 1 - ratF 2 5) / (1 + ratF 2 5) = ratF 1 14) := by
  have h1 : (1 : R) = ratF 1 1 := by
    unfold ratF; change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
  constructor
  · constructor
    · rw [mul_one]; unfold ratF; exact ofNatF_div_lt (by decide) (by decide) (by decide)
    · rw [mul_one, ratF_sub_of_le (by decide) (by decide) (by decide), h1]
      unfold ratF
      rw [ofNatF_div_add (by decide) (by decide)]
      have hden_ne : (ofNatF (1 * 2 + 1 * 1) / ofNatF (1 * 2) : R) ≠ 0 :=
        ne_zero_of_pos (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      have hmul : (ofNatF 1 / ofNatF 15 : R) * (ofNatF (1 * 2 + 1 * 1) / ofNatF (1 * 2))
          = ofNatF (3 * 2 - 1 * 5) / ofNatF (5 * 2) := by
        rw [ofNatF_div_mul (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← hmul, mul_div_cancel _ _ hden_ne]
  · constructor
    · rw [mul_one]; unfold ratF; exact ofNatF_div_lt (by decide) (by decide) (by decide)
    · rw [mul_one, ratF_sub_of_le (by decide) (by decide) (by decide), h1]
      unfold ratF
      rw [ofNatF_div_add (by decide) (by decide)]
      have hden_ne : (ofNatF (1 * 5 + 2 * 1) / ofNatF (1 * 5) : R) ≠ 0 :=
        ne_zero_of_pos (div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide)))
      have hmul : (ofNatF 1 / ofNatF 14 : R) * (ofNatF (1 * 5 + 2 * 1) / ofNatF (1 * 5))
          = ofNatF (1 * 5 - 2 * 2) / ofNatF (2 * 5) := by
        rw [ofNatF_div_mul (by decide) (by decide)]; exact ofNatF_div_eq (by decide) (by decide) (by decide)
      rw [← hmul, mul_div_cancel _ _ hden_ne]

/-- Toy algebraic polynomial satisfiability model for `NeumannAnalyticHyp` (not a geometric domain).
    Sets `W_d(k) = k^3`, `B_d(k) = k^2`, and evaluates the linear tiered bound with the C99 lower
    endpoint `rho1 = 8740/10000` (and arbitrary feasible `rho = 1`, `rho2 = 7480/10000` obeying
    `rho1 - rho2 <= rho - rho1`) solely to confirm that the hypotheses of
    `theorem_neumann_p2fl_symplectic_zero_po` are jointly satisfiable in `ExactRat.Q`. -/
def toyPolyCoeff (R : Type) [OrderedField R] : R :=
  ofNatF 4 * (p2flMu * ratF 7480 10000
              + (p2flMu - p2flA2) * (ratF 8740 10000 - ratF 7480 10000)
              - p2flFloor * (1 - ratF 8740 10000))

def toyPolyNeumannModel (R : Type) [OrderedField R] : NeumannAnalyticHyp R where
  d := 3
  hd := by decide
  W_d := fun k => powF k 3
  B_d := fun k => powF k 2
  s_ext_N := fun k => powF k 3 - powF k 2
  trQ := fun k => toyPolyCoeff R * powF k 2
  N_N := fun k => (powF k 3 - powF k 2) + toyPolyCoeff R * powF k 2
  b0 := 1
  hb0 := zero_lt_one
  hBd_eq := fun k => by rw [OrderedField.one_mul]
  hDuality := fun k _ => OrderedField.le_refl _
  hPhase := by
    intro eps heps
    refine ⟨1, zero_lt_one, ?_⟩
    intro k hk
    dsimp only
    rw [sub_self]
    have hnn : (0 : R) ≤ eps * powF k 2 :=
      OrderedField.mul_nonneg (le_of_lt heps) (powF_nonneg (OrderedField.le_trans (le_of_lt zero_lt_one) hk) 2)
    exact ⟨by have h := neg_le_neg hnn; rwa [neg_zero] at h, hnn⟩

theorem toyPolyNeumannModel_strict_polya (R : Type) [OrderedField R] :
    ∃ K : R, (0 : R) < K ∧ ∀ k : R, K ≤ k →
      (toyPolyNeumannModel R).W_d k < (toyPolyNeumannModel R).N_N k := by
  apply theorem_neumann_p2fl_symplectic_zero_po (toyPolyNeumannModel R)
    1 (ratF 8740 10000) (ratF 7480 10000)
  · have h1 : (1 : R) = ratF 1 1 := by
      unfold ratF; change (1 : R) = 1 / 1; rw [div_self 1 (ne_zero_of_pos zero_lt_one)]
    rw [h1, ratF_sub_of_le (by decide) (by decide) (by decide),
        ratF_sub_of_le (by decide) (by decide) (by decide)]
    unfold ratF; exact ofNatF_div_le (by decide) (by decide) (by decide)
  · exact OrderedField.le_refl 1
  · exact witness_3d_peanut85_c99_certified.1
  · intro eps heps
    refine ⟨1, zero_lt_one, ?_⟩
    intro k hk
    have hnn : (0 : R) ≤ eps * powF k 2 :=
      OrderedField.mul_nonneg (le_of_lt heps) (powF_nonneg (OrderedField.le_trans (le_of_lt zero_lt_one) hk) 2)
    have hneg : -(eps * powF k 2) ≤ 0 := by have h := neg_le_neg hnn; rwa [neg_zero] at h
    have h := OrderedField.add_le_add_left (-(eps * powF k 2)) 0 (toyPolyCoeff R * powF k 2) hneg
    rw [add_zero] at h
    exact h

theorem toyPolyNeumannModelQ_strict_polya :
    ∃ K : ExactRat.Q, (0 : ExactRat.Q) < K ∧ ∀ k : ExactRat.Q, K ≤ k →
      (toyPolyNeumannModel ExactRat.Q).W_d k < (toyPolyNeumannModel ExactRat.Q).N_N k :=
  toyPolyNeumannModel_strict_polya ExactRat.Q

end CertifiedWitnesses

end PolyaNeumannNonconvex
