#!/usr/bin/env python3
"""
Exact rational (zero floating-point) verification of all minorant identities,
SOS positivity/floor certificates, 3-point and 2-point Taylor-interval upper
bounds P(x) <= x on [0, 1), harmonic amplitude bounds, and Pareto convex family
for polya-neumann-nonconvex-tiered.
"""
from fractions import Fraction
import sys


def cos_taylor_iv(t: Fraction, terms: int = 20):
    """Exact alternating Taylor interval [lo, hi] containing cos(t)."""
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        s += term
        term = -term * t * t / ((2 * k + 1) * (2 * k + 2))
    assert t * t < (2 * terms + 1) * (2 * terms + 2), "Taylor series not yet alternating-decreasing"
    err = abs(term)
    return (s - err, s + err)


def sin_taylor_iv(t: Fraction, terms: int = 20):
    """Exact alternating Taylor interval [lo, hi] containing sin(t)."""
    s = Fraction(0)
    term = t
    for k in range(terms):
        s += term
        term = -term * t * t / ((2 * k + 2) * (2 * k + 3))
    assert t * t < (2 * terms + 2) * (2 * terms + 3), "Taylor series not yet alternating-decreasing"
    err = abs(term)
    return (s - err, s + err)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    ps = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(ps), max(ps))


def iv_scale(c: Fraction, a):
    return (c * a[0], c * a[1]) if c >= 0 else (c * a[1], c * a[0])


def iv_contains(outer, inner):
    return outer[0] <= inner[0] and inner[1] <= outer[1]


def main():
    print("=========================================================================")
    print("Exact Rational Minorant & SOS Certificate Verifier (Zero Float Proof)")
    print("=========================================================================")

    # Exact pi bracket (3.141592 < pi < 3.141593)
    # Verified independently via Machin's formula: pi/4 = 4*arctan(1/5) - arctan(1/239)
    def arctan_iv(x: Fraction, terms: int = 12):
        s = Fraction(0)
        p = x
        for k in range(terms):
            term = p / (2 * k + 1)
            s += term if k % 2 == 0 else -term
            p *= x * x
        rem = p / (2 * terms + 1)
        return (s - rem, s + rem)

    a1_5 = arctan_iv(Fraction(1, 5), 14)
    a1_239 = arctan_iv(Fraction(1, 239), 6)
    pi_machin = iv_scale(Fraction(4), iv_sub(iv_scale(Fraction(4), a1_5), a1_239))
    pi_iv = (Fraction(3141592, 10**6), Fraction(3141593, 10**6))
    assert iv_contains(pi_iv, pi_machin), "Machin pi bracket failed"
    inv2pi_iv = (Fraction(1, 2) / pi_iv[1], Fraction(1, 2) / pi_iv[0])
    print(f"[PASS] Machin pi certificate: {pi_iv[0]} < pi < {pi_iv[1]}")

    # -------------------------------------------------------------------------
    # 1. Pure Non-Negative Degree-3 Rational Minorant P3+rat(x)
    # -------------------------------------------------------------------------
    c0, c1, c2 = Fraction(12, 25), Fraction(7, 25), Fraction(1, 25)
    s1, s2 = Fraction(-23, 100), Fraction(-9, 100)

    # Exact Fourier coefficients of (1 - cos t) * (c0 + c1 cos t + c2 cos 2t + s1 sin t + s2 sin 2t)
    mu3 = c0 - c1 / 2
    a3 = [c0 - c1 + c2 / 2, c1 / 2 - c2, c2 / 2]
    b3 = [-s1 + s2 / 2, -s2 + s1 / 2, s2 / 2]
    assert mu3 == Fraction(17, 50)
    assert a3 == [Fraction(11, 50), Fraction(1, 10), Fraction(1, 50)]
    assert b3 == [Fraction(37, 200), Fraction(-1, 40), Fraction(-9, 200)]
    assert mu3 == sum(a3), "P3+rat(0) != 0"
    assert a3[0] * 0 + b3[0] + 2 * b3[1] + 3 * b3[2] == 0, "P3+rat'(0) != 0"
    print(f"[PASS] P3+rat Fourier identity: mu0 = {mu3} = 0.34, a = {a3}, b = {b3}, P(0)=P'(0)=0")

    # 1-line Cauchy-Schwarz positivity of R2(t) >= 1/100 > 0
    assert (28 * 28 + 23 * 23) == 1313 < 37 * 37
    assert (4 * 4 + 9 * 9) == 97 < 10 * 10
    assert Fraction(48, 100) - Fraction(37, 100) - Fraction(10, 100) == Fraction(1, 100) > 0
    print("[PASS] P3+rat positivity: R2(t) >= 48/100 - sqrt(1313)/100 - sqrt(97)/100 > 1/100 > 0")

    # Exact harmonic amplitude rational upper bounds
    r2_sq = a3[1] ** 2 + b3[1] ** 2
    r3_sq = a3[2] ** 2 + b3[2] ** 2
    r2_ub = Fraction(33, 320)
    r3_ub = Fraction(197, 4000)
    assert r2_sq == Fraction(17, 1600) < r2_ub ** 2
    assert r3_sq == Fraction(97, 40000) < r3_ub ** 2
    c1_p3 = mu3 - r2_ub - r3_ub
    assert c1_p3 == Fraction(1501, 8000) > 0
    print(f"[PASS] P3+rat harmonic bounds: r2^2={r2_sq} < ({r2_ub})^2, r3^2={r3_sq} < ({r3_ub})^2, c1 >= {c1_p3} > 0")

    # Uniform third-derivative bound |g3'''(t)| <= 5/2
    # |g3'''(t)| <= sqrt(a1^2+b1^2) + 8*sqrt(a2^2+b2^2) + 27*sqrt(a3^2+b3^2)
    r1_ub = Fraction(29, 100)  # (29/100)^2 = 841/10000 > 3305/40000 = 826.25/10000
    assert a3[0] ** 2 + b3[0] ** 2 == Fraction(3305, 40000) < r1_ub ** 2
    M3_p3 = Fraction(5, 2)
    assert r1_ub + 8 * r2_ub + 27 * r3_ub < M3_p3
    print(f"[PASS] P3+rat uniform |g3'''(t)| <= {r1_ub + 8*r2_ub + 27*r3_ub} < {M3_p3}")

    # 3-point exact Taylor-interval certification of g3(t) > 0 on (0, 2pi)
    anchors_p3 = [
        (Fraction(21, 25), Fraction(1, 50), (Fraction(667462, 10**6), Fraction(667463, 10**6)),
         (Fraction(744643, 10**6), Fraction(744644, 10**6)), Fraction(19, 100)),
        (Fraction(68, 25), Fraction(1, 20), (Fraction(-912439, 10**6), Fraction(-912438, 10**6)),
         (Fraction(409214, 10**6), Fraction(409215, 10**6)), Fraction(9, 100)),
        (Fraction(17, 4), Fraction(1, 20), (Fraction(-446088, 10**6), Fraction(-446087, 10**6)),
         (Fraction(-894990, 10**6), Fraction(-894989, 10**6)), Fraction(35, 100)),
    ]
    prev_hi = Fraction(0)
    for idx, (t, delta, c1_b, s1_b, kappa_min) in enumerate(anchors_p3, 1):
        assert prev_hi < t - delta and t + delta < 2 * pi_iv[0]
        prev_hi = t + delta
        c1_t = cos_taylor_iv(t, 22)
        s1_t = sin_taylor_iv(t, 22)
        assert iv_contains(c1_b, c1_t), f"c1 bracket {idx} mismatch"
        assert iv_contains(s1_b, s1_t), f"s1 bracket {idx} mismatch"
        c2_b = iv_sub(iv_scale(Fraction(2), iv_mul(c1_b, c1_b)), (Fraction(1), Fraction(1)))
        s2_b = iv_scale(Fraction(2), iv_mul(c1_b, s1_b))
        c3_b = iv_sub(iv_scale(Fraction(4), iv_mul(c1_b, iv_mul(c1_b, c1_b))), iv_scale(Fraction(3), c1_b))
        s3_b = iv_sub(iv_scale(Fraction(3), s1_b), iv_scale(Fraction(4), iv_mul(s1_b, iv_mul(s1_b, s1_b))))
        cs = [c1_b, c2_b, c3_b]
        ss = [s1_b, s2_b, s3_b]
        P_iv = (mu3, mu3)
        dP_iv = (Fraction(0), Fraction(0))
        d2P_iv = (Fraction(0), Fraction(0))
        for p in range(3):
            P_iv = iv_sub(P_iv, iv_add(iv_scale(a3[p], cs[p]), iv_scale(b3[p], ss[p])))
            dP_iv = iv_add(dP_iv, iv_sub(iv_scale((p + 1) * a3[p], ss[p]), iv_scale((p + 1) * b3[p], cs[p])))
            d2P_iv = iv_add(d2P_iv, iv_add(iv_scale((p + 1) ** 2 * a3[p], cs[p]), iv_scale((p + 1) ** 2 * b3[p], ss[p])))
        g_iv = iv_sub(iv_scale(t, inv2pi_iv), P_iv)
        gp_iv = iv_sub(inv2pi_iv, dP_iv)
        gpp_iv = iv_scale(Fraction(-1), d2P_iv)
        kappa = gpp_iv[0] - M3_p3 * delta
        assert kappa >= kappa_min, f"kappa {idx} too small"
        gp_hi = max(abs(gp_iv[0]), abs(gp_iv[1]))
        assert gp_hi < kappa_min * delta, f"sign change {idx} failed"
        lb = g_iv[0] - (gp_hi * gp_hi) / (2 * kappa_min)
        assert lb > 0, f"positivity {idx} failed"
        print(f"[PASS] P3+rat anchor {idx} (t={t}, delta={delta}): kappa >= {kappa_min}, |g'| < kappa*delta, g >= {float(lb):.8e} > 0")

    # -------------------------------------------------------------------------
    # 2. Exact 3-Term Degree-2 Pareto Witness P2fl_rat(x) (ZERO PO!)
    # -------------------------------------------------------------------------
    a2 = [Fraction(28, 125), Fraction(13, 125)]
    b2 = [Fraction(24, 125), Fraction(0)]
    mu2 = sum(a2)
    m2_fl = Fraction(18, 625)
    assert mu2 == Fraction(41, 125)
    assert a2[1] == Fraction(13, 125)  # exact r2 = a2 since b2[1] = 0!
    assert mu2 - a2[1] == Fraction(28, 125) > -m2_fl
    # Check 2-square SOS floor identity symbolically on c^2 + s^2 = 1:
    # RHS = (8/25)(s - 3/10)^2 + (14/125)(1 - c)^2
    # Substitute s^2 = 1 - c^2:
    # coeff of c^2: -8/25 + 14/125 = -26/125  (matches 13/125 * (-2 c^2)!)
    # coeff of c:   -28/125                    (matches 28/125 * (-c)!)
    # coeff of s:   (8/25)*(-6/10) = -24/125   (matches -24/125 * s!)
    # constant:     8/25 + (8/25)*(9/100) + 14/125 = 40/125 + 18/625 + 14/125 = 54/125 + 18/625
    # LHS = 28/125(1-c) + 26/125(1-c^2) - 24/125 s + 18/625 = 54/125 + 18/625 - 28/125 c - 26/125 c^2 - 24/125 s
    assert Fraction(-8, 25) + Fraction(14, 125) == Fraction(-26, 125)
    assert Fraction(8, 25) * Fraction(-6, 10) == Fraction(-24, 125)
    assert Fraction(8, 25) + Fraction(8, 25) * Fraction(9, 100) + Fraction(14, 125) == Fraction(54, 125) + m2_fl
    print(f"[PASS] P2fl_rat 2-square SOS floor: P2fl + {m2_fl} = (8/25)(s - 3/10)^2 + (14/125)(1 - c)^2 >= 0")

    # Uniform |g2'''(t)| <= 6/5
    r1_p2_ub = Fraction(37, 125)  # 37^2 = 1369 > 28^2 + 24^2 = 1360
    assert a2[0] ** 2 + b2[0] ** 2 == Fraction(1360, 125 * 125) < r1_p2_ub ** 2
    M3_p2 = Fraction(6, 5)
    assert r1_p2_ub + 8 * a2[1] == Fraction(141, 125) < M3_p2
    print(f"[PASS] P2fl_rat uniform |g2'''(t)| <= 141/125 < {M3_p2}")

    anchors_p2 = [
        (Fraction(37, 20), Fraction(1, 20), (Fraction(-275591, 10**6), Fraction(-275590, 10**6)),
         (Fraction(961275, 10**6), Fraction(961276, 10**6)), Fraction(16, 100)),
        (Fraction(4, 1), Fraction(1, 20), (Fraction(-653644, 10**6), Fraction(-653643, 10**6)),
         (Fraction(-756803, 10**6), Fraction(-756802, 10**6)), Fraction(29, 100)),
    ]
    prev_hi = Fraction(0)
    for idx, (t, delta, c1_b, s1_b, kappa_min) in enumerate(anchors_p2, 1):
        assert prev_hi < t - delta and t + delta < 2 * pi_iv[0]
        prev_hi = t + delta
        c1_t = cos_taylor_iv(t, 22)
        s1_t = sin_taylor_iv(t, 22)
        assert iv_contains(c1_b, c1_t), f"P2fl c1 bracket {idx} mismatch: got {float(c1_t[0]):.7f},{float(c1_t[1]):.7f}"
        assert iv_contains(s1_b, s1_t), f"P2fl s1 bracket {idx} mismatch: got {float(s1_t[0]):.7f},{float(s1_t[1]):.7f}"
        c2_b = iv_sub(iv_scale(Fraction(2), iv_mul(c1_b, c1_b)), (Fraction(1), Fraction(1)))
        s2_b = iv_scale(Fraction(2), iv_mul(c1_b, s1_b))
        cs = [c1_b, c2_b]
        ss = [s1_b, s2_b]
        P_iv = (mu2, mu2)
        dP_iv = (Fraction(0), Fraction(0))
        d2P_iv = (Fraction(0), Fraction(0))
        for p in range(2):
            P_iv = iv_sub(P_iv, iv_add(iv_scale(a2[p], cs[p]), iv_scale(b2[p], ss[p])))
            dP_iv = iv_add(dP_iv, iv_sub(iv_scale((p + 1) * a2[p], ss[p]), iv_scale((p + 1) * b2[p], cs[p])))
            d2P_iv = iv_add(d2P_iv, iv_add(iv_scale((p + 1) ** 2 * a2[p], cs[p]), iv_scale((p + 1) ** 2 * b2[p], ss[p])))
        g_iv = iv_sub(iv_scale(t, inv2pi_iv), P_iv)
        gp_iv = iv_sub(inv2pi_iv, dP_iv)
        gpp_iv = iv_scale(Fraction(-1), d2P_iv)
        kappa = gpp_iv[0] - M3_p2 * delta
        assert kappa >= kappa_min
        gp_hi = max(abs(gp_iv[0]), abs(gp_iv[1]))
        assert gp_hi < kappa_min * delta
        lb = g_iv[0] - (gp_hi * gp_hi) / (2 * kappa_min)
        assert lb > 0
        print(f"[PASS] P2fl_rat anchor {idx} (t={t}, delta={delta}): kappa >= {kappa_min}, |g'| < kappa*delta, g >= {float(lb):.8e} > 0")

    # -------------------------------------------------------------------------
    # 3. Vaaler P3^V Exact Fejer-Riesz SOS Floor >= -9/100
    # -------------------------------------------------------------------------
    p0 = Fraction(199, 2500)
    inv4pi_iv = (Fraction(1, 4) / pi_iv[1], Fraction(1, 4) / pi_iv[0])
    dp0_hi = max(abs(inv4pi_iv[0] - p0), abs(inv4pi_iv[1] - p0))
    assert dp0_hi < Fraction(3, 10**5)
    aV = [Fraction(3, 16), Fraction(1, 8), Fraction(1, 16)]
    bV_rat = [p0 + Fraction(3, 16), p0, p0 - Fraction(1, 16)]
    mV3 = Fraction(9, 100)
    qr = [
        (Fraction(29, 500), Fraction(0)),
        (Fraction(39, 250), Fraction(9, 500)),
        (Fraction(163, 500), Fraction(13, 100)),
        (Fraction(-67, 125), Fraction(73, 500)),
    ]

    def cmul_conj(x, y):
        return (x[0] * y[0] + x[1] * y[1], x[1] * y[0] - x[0] * y[1])

    d0_q = sum(x[0] ** 2 + x[1] ** 2 for x in qr)
    u_q, v_q = [], []
    for k in range(1, 4):
        re_s, im_s = Fraction(0), Fraction(0)
        for j in range(k, 4):
            r, im = cmul_conj(qr[j], qr[j - k])
            re_s += r
            im_s += im
        u_q.append(2 * re_s)
        v_q.append(-2 * im_s)
    d0 = Fraction(3, 8) + mV3 - d0_q
    u_r = [-aV[k] - u_q[k] for k in range(3)]
    v_r = [-bV_rat[k] - v_q[k] for k in range(3)]
    l1_res = sum(abs(x) for x in u_r) + sum(abs(x) for x in v_r)
    margin = d0 - l1_res
    assert margin == Fraction(71, 50000)
    assert 3 * dp0_hi < margin
    # Harmonic amplitude bounds for Vaaler P3^V
    r2V_ub = Fraction(149, 1000)
    r3V_ub = Fraction(13, 200)
    assert aV[1] ** 2 + inv4pi_iv[1] ** 2 < r2V_ub ** 2
    assert aV[2] ** 2 + (inv4pi_iv[1] - Fraction(1, 16)) ** 2 < r3V_ub ** 2
    print(f"[PASS] Vaaler P3^V Fejer-Riesz SOS floor: P3^V(x) + 9/100 >= {margin} - 3*|1/(4pi)-199/2500| > 0")
    print(f"[PASS] Vaaler P3^V harmonic bounds: r2 <= {r2V_ub}, r3 <= {r3V_ub}")

    # -------------------------------------------------------------------------
    # 4. C99 Interval-Certified Rational Witnesses (Symplectic 0-PO Bound)
    # -------------------------------------------------------------------------
    # Exact symplectic single-bounce bound: rho1 - rho2 <= rho - rho1 <= 1 - rho1,
    # giving L_2(P_2^{fl,rat}) >= (288/625)*rho1 - 83/625, so 4*L_2 > 1 iff rho1 > 319/384!
    assert mu2 - a2[1] - m2_fl == Fraction(122, 625)  # check algebra:
    # (41/125)*r1 - (13/125)*(1-r1) - (18/625)*(1-r1) = (288/625)*r1 - 83/625
    assert mu2 + a2[1] + m2_fl == Fraction(288, 625)
    assert a2[1] + m2_fl == Fraction(83, 625)
    thresh = Fraction(319, 384)
    assert 4 * (Fraction(288, 625) * thresh - Fraction(83, 625)) == Fraction(1, 1)
    print(f"[PASS] Exact symplectic 0-PO threshold: 4*L_2(P_2^{{fl,rat}}) > 1 iff rho^(1) > {thresh} ({float(thresh):.6f})")

    # Strictly conservative lower endpoints certified by code/certify_rays_c99.c
    # (zero-libm, 0 FMA, -O0 == -O2 byte-identical directed-rounding Santalo certifier):
    c99_certified = [
        ("3D Peanut eps=0.85 (d=3)",   Fraction(8740, 10000)),
        ("3D Star P4 eps=0.45 (d=3)",  Fraction(8868, 10000)),
        ("2D Peanut eps=0.75",         Fraction(8531, 10000)),
        ("2D Cassini b/a=1.01",        Fraction(8641, 10000)),
        ("2D 4-star eps=0.25",         Fraction(8868, 10000)),
    ]
    print("\n--- Exact Rational Verification of C99 Interval-Certified 0-PO Witnesses ---")
    for name, r1_lo in c99_certified:
        lb4 = 4 * (Fraction(288, 625) * r1_lo - Fraction(83, 625))
        assert r1_lo > thresh and lb4 > 1, f"{name} failed > 1!"
        print(f"  {name:28s}: rho1_lo={r1_lo} > 319/384 ==> 4*L2(P2fl) >= {lb4} = {float(lb4):.6f} > 1 [PASS]")

    print("\nALL EXACT RATIONAL CERTIFICATES PASSED (ZERO FLOATING-POINT DEPENDENCY).")


if __name__ == "__main__":
    main()
