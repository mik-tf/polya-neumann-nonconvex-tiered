/*
 * Standalone C99 zero-libm directed-rounding interval Santalo ray-tracing certifier
 * for polya-neumann-nonconvex-tiered.
 *
 * Certifies rigorous lower enclosures rho^(1)_lo <= rho^(1)(Omega) in boundary
 * (Santalo) coordinates (x, v) in dOmega x S^{d-1}_+(x) with ZERO first-hit root
 * finding, then applies the exact symplectic single-bounce reduction
 *   rho^(1)(Omega) - rho^(2)(Omega) <= rho(Omega) - rho^(1)(Omega) <= 1 - rho^(1)(Omega)
 * to certify strict asymptotic Neumann and Dirichlet Polya via the zero-periodic-orbit
 * minorant P_2^{fl,rat}:
 *   4 * L_2(Omega; P_2^{fl,rat}) >= 4 * ((288/625) * rho^(1)_lo - 83/625) > 1
 *   (equivalently, rho^(1)_lo > 319/384 = 0.830729166...).
 *
 * Certified flagship non-convex exterior-nontrapping shapes:
 *   - 3D Axisymmetric Peanut eps = 0.85 (12.3:1 pinch) [genuinely new in d = 3]
 *   - 3D Axisymmetric Star P_4 eps = 0.45              [genuinely new in d = 3]
 *   - 2D Peanut eps = 0.75 (7:1 pinch)                 [cross-method illustration]
 *   - 2D Cassini Dumbbell b/a = 1.01 (10:1 pinch)      [cross-method illustration]
 *   - 2D 4-Lobe Star eps = 0.25                        [cross-method illustration]
 *
 * Build & verification commands:
 *   gcc -std=c99 -O0 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror code/certify_rays_c99.c -o cert_O0
 *   gcc -std=c99 -O2 -ffp-contract=off -mno-fma -fno-builtin -frounding-math -Wall -Wextra -Werror code/certify_rays_c99.c -o cert_O2
 *   (Zero -lm, 0 FMA instructions in objdump, byte-identical -O0 == -O2 output.)
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Set SSE2 MXCSR rounding control to FE_UPWARD (bits 14:13 = 10 -> 0x4000) without libm */
static void set_sse_round_upward(void) {
    uint32_t mxcsr = 0;
    __asm__ __volatile__("stmxcsr %0" : "=m"(mxcsr));
    mxcsr = (mxcsr & ~0x6000u) | 0x4000u;
    __asm__ __volatile__("ldmxcsr %0" : : "m"(mxcsr));
}

/* Directed-rounding IEEE-754 primitives (global FE_UPWARD + volatile barrier) */
static double ru_add(double a, double b) { volatile double va = a, vb = b, r = va + vb; return r; }
static double rd_add(double a, double b) { volatile double va = -a, vb = -b, r = va + vb; return -r; }
static double ru_sub(double a, double b) { volatile double va = a, vb = b, r = va - vb; return r; }
static double rd_sub(double a, double b) { volatile double va = -a, vb = b, r = va + vb; return -r; }
static double ru_mul(double a, double b) { volatile double va = a, vb = b, r = va * vb; return r; }
static double rd_mul(double a, double b) { volatile double va = -a, vb = b, r = va * vb; return -r; }
static double ru_div(double a, double b) { volatile double va = a, vb = b, r = va / vb; return r; }
static double rd_div(double a, double b) { volatile double va = -a, vb = b, r = va / vb; return -r; }

static double next_up_nonneg(double x) {
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    u = (x == 0.0) ? 1ULL : (u + 1ULL);
    memcpy(&x, &u, sizeof(u));
    return x;
}

static double next_dn_nonneg(double x) {
    uint64_t u;
    if (x <= 0.0) return 0.0;
    memcpy(&u, &x, sizeof(u));
    u -= 1ULL;
    memcpy(&x, &u, sizeof(u));
    return x;
}

static void sqrt_enclose_scalar(double x, double *lo_out, double *hi_out) {
    if (x <= 0.0) { *lo_out = 0.0; *hi_out = 0.0; return; }
    uint64_t u;
    memcpy(&u, &x, sizeof(u));
    uint64_t est_u = (u >> 1) + (0x3ff0000000000000ULL >> 1);
    double y;
    memcpy(&y, &est_u, sizeof(y));
    for (int i = 0; i < 6; ++i) y = ru_mul(0.5, ru_add(y, ru_div(x, y)));
    double lo = y;
    int guard = 0;
    while (ru_mul(lo, lo) > x) {
        double step = ru_div(x, lo);
        lo = (step < lo) ? rd_mul(0.5, rd_add(lo, step)) : next_dn_nonneg(lo);
        if (++guard > 32) { lo = rd_mul(lo, 1.0 - 1e-12); break; }
    }
    while (ru_mul(lo, lo) > x) lo = next_dn_nonneg(lo);

    double hi = y;
    guard = 0;
    while (rd_mul(hi, hi) < x) {
        double step = ru_div(x, hi);
        hi = (step > hi) ? ru_mul(0.5, ru_add(hi, step)) : next_up_nonneg(hi);
        if (++guard > 32) { hi = ru_mul(hi, 1.0 + 1e-12); break; }
    }
    while (rd_mul(hi, hi) < x) hi = next_up_nonneg(hi);

    if (!(ru_mul(lo, lo) <= x && rd_mul(hi, hi) >= x && lo <= hi)) {
        fprintf(stderr, "FATAL: sqrt enclosure failed!\n");
        exit(2);
    }
    *lo_out = lo; *hi_out = hi;
}

typedef struct { double lo, hi; } iv;

static iv iv_pt(double x) { iv r = { x, x }; return r; }
static iv iv_rat(long long p, long long q) {
    double dp = (double)p, dq = (double)q;
    return (q > 0) ? (iv){ rd_div(dp, dq), ru_div(dp, dq) }
                   : (iv){ rd_div(-dp, -dq), ru_div(-dp, -dq) };
}
static iv iv_add(iv a, iv b) { return (iv){ rd_add(a.lo, b.lo), ru_add(a.hi, b.hi) }; }
static iv iv_sub(iv a, iv b) { return (iv){ rd_sub(a.lo, b.hi), ru_sub(a.hi, b.lo) }; }
static iv iv_neg(iv a) { return (iv){ -a.hi, -a.lo }; }
static iv iv_mul(iv a, iv b) {
    double p1 = rd_mul(a.lo, b.lo), q1 = ru_mul(a.lo, b.lo);
    double p2 = rd_mul(a.lo, b.hi), q2 = ru_mul(a.lo, b.hi);
    double p3 = rd_mul(a.hi, b.lo), q3 = ru_mul(a.hi, b.lo);
    double p4 = rd_mul(a.hi, b.hi), q4 = ru_mul(a.hi, b.hi);
    double lo = p1; if (p2 < lo) lo = p2; if (p3 < lo) lo = p3; if (p4 < lo) lo = p4;
    double hi = q1; if (q2 > hi) hi = q2; if (q3 > hi) hi = q3; if (q4 > hi) hi = q4;
    return (iv){ lo, hi };
}
static iv iv_sqr(iv a) {
    if (a.lo >= 0.0) return (iv){ rd_mul(a.lo, a.lo), ru_mul(a.hi, a.hi) };
    if (a.hi <= 0.0) return (iv){ rd_mul(a.hi, a.hi), ru_mul(a.lo, a.lo) };
    double m = (-a.lo > a.hi) ? -a.lo : a.hi;
    return (iv){ 0.0, ru_mul(m, m) };
}
static iv iv_div(iv a, iv b) {
    if (b.lo <= 0.0 && b.hi >= 0.0) { fprintf(stderr, "FATAL: div by 0\n"); exit(2); }
    return iv_mul(a, (iv){ rd_div(1.0, b.hi), ru_div(1.0, b.lo) });
}
static iv iv_sqrt(iv a) {
    double lo1, hi1, lo2, hi2;
    sqrt_enclose_scalar((a.lo > 0.0) ? a.lo : 0.0, &lo1, &hi1);
    sqrt_enclose_scalar((a.hi > 0.0) ? a.hi : 0.0, &lo2, &hi2);
    return (iv){ lo1, hi2 };
}
static iv iv_clamp_unit(iv a) {
    if (a.lo < -1.0) a.lo = -1.0;
    if (a.hi > 1.0) a.hi = 1.0;
    return a;
}
static iv iv_unit_comp(iv a, iv rest2) {
    double s_for_lo = (a.lo >= 0.0) ? rest2.hi : rest2.lo;
    double s_for_hi = (a.hi >= 0.0) ? rest2.lo : rest2.hi;
    if (s_for_lo < 0.0) s_for_lo = 0.0;
    if (s_for_hi < 0.0) s_for_hi = 0.0;
    iv d_lo = iv_sqrt(iv_add(iv_sqr(iv_pt(a.lo)), iv_pt(s_for_lo)));
    iv d_hi = iv_sqrt(iv_add(iv_sqr(iv_pt(a.hi)), iv_pt(s_for_hi)));
    double lo = (d_lo.hi == 0.0) ? -1.0 : ((a.lo >= 0.0) ? rd_div(a.lo, d_lo.hi) : rd_div(a.lo, d_lo.lo));
    double hi = (d_hi.hi == 0.0) ?  1.0 : ((a.hi >= 0.0) ? ru_div(a.hi, d_hi.lo) : ru_div(a.hi, d_hi.hi));
    return iv_clamp_unit((iv){ lo, hi });
}

/* Self-contained Machin pi enclosure */
static iv PI_IV;
static iv iv_atan_small(iv x, int terms) {
    iv x2 = iv_sqr(x), p = x, s = iv_pt(0.0);
    for (int k = 0; k < terms; ++k) {
        iv term = iv_div(p, iv_pt((double)(2 * k + 1)));
        s = (k % 2 == 0) ? iv_add(s, term) : iv_sub(s, term);
        p = iv_mul(p, x2);
    }
    iv rem = iv_div(p, iv_pt((double)(2 * terms + 1)));
    double err = (rem.hi > -rem.lo) ? rem.hi : -rem.lo;
    return (iv){ rd_sub(s.lo, err), ru_add(s.hi, err) };
}
static void init_pi_iv(void) {
    iv a1 = iv_atan_small(iv_rat(1, 5), 16);
    iv a2 = iv_atan_small(iv_rat(1, 239), 8);
    PI_IV = iv_sub(iv_mul(iv_pt(16.0), a1), iv_mul(iv_pt(4.0), a2));
}

/* Monotone interval sin/cos on [0, pi/2] via alternating Taylor at endpoints */
static void iv_sincos_q1(iv t, iv *s_out, iv *c_out) {
    double ts[2] = { t.lo, t.hi };
    double c_lo = 1.0, c_hi = -1.0, s_lo = 1.0, s_hi = -1.0;
    for (int e = 0; e < 2; ++e) {
        iv x = iv_pt(ts[e]), x2 = iv_sqr(x);
        iv cs = iv_pt(1.0), term = iv_pt(1.0);
        for (int k = 1; k <= 10; ++k) {
            term = iv_div(iv_mul(term, x2), iv_pt((double)((2 * k - 1) * (2 * k))));
            cs = (k % 2 == 1) ? iv_sub(cs, term) : iv_add(cs, term);
        }
        double cerr = iv_div(iv_mul(term, x2), iv_pt(21.0 * 22.0)).hi;
        double cl = rd_sub(cs.lo, cerr), ch = ru_add(cs.hi, cerr);
        if (cl < 0.0) cl = 0.0;
        if (ch > 1.0) ch = 1.0;
        if (e == 0 || cl < c_lo) c_lo = cl;
        if (e == 0 || ch > c_hi) c_hi = ch;

        iv ss = x; term = x;
        for (int k = 1; k <= 10; ++k) {
            term = iv_div(iv_mul(term, x2), iv_pt((double)((2 * k) * (2 * k + 1))));
            ss = (k % 2 == 1) ? iv_sub(ss, term) : iv_add(ss, term);
        }
        double serr = iv_div(iv_mul(term, x2), iv_pt(22.0 * 23.0)).hi;
        double sl = rd_sub(ss.lo, serr), sh = ru_add(ss.hi, serr);
        if (sl < 0.0) sl = 0.0;
        if (sh > 1.0) sh = 1.0;
        if (e == 0 || sl < s_lo) s_lo = sl;
        if (e == 0 || sh > s_hi) s_hi = sh;
    }
    s_out->lo = s_lo; s_out->hi = s_hi;
    c_out->lo = c_lo; c_out->hi = c_hi;
}

/* =========================================================================
 * PART A: 3D Axisymmetric Shapes in Santalo Boundary Coordinates
 *   kind = 1: 3D Peanut eps = 17/20 = 0.85,  R(u) = 1 + eps*(2 u^2 - 1)
 *   kind = 2: 3D Star P4 eps = 9/20 = 0.45,  R(u) = 1 + eps*(35 u^4 - 30 u^2 + 3)/8
 * ========================================================================= */
typedef struct {
    const char *name;
    int kind;
    iv eps;
    double R_max;
    double r_min_inner;
} Shape3D;

static iv F3_raw(const Shape3D *sh, iv x, iv y, iv z) {
    iv x2 = iv_sqr(x), y2 = iv_sqr(y), z2 = iv_sqr(z);
    iv rho2 = iv_add(x2, y2);
    iv r2 = iv_add(rho2, z2);
    double rmin2 = rd_mul(sh->r_min_inner, sh->r_min_inner);
    if (r2.hi < rmin2) return iv_pt(-1.0);
    if (r2.lo <= 0.0) return (iv){ -2.0, 2.0 };
    iv r = iv_sqrt(r2);
    iv u = iv_unit_comp(z, rho2);
    iv u2 = iv_sqr(u);
    iv R;
    if (sh->kind == 1) {
        R = iv_add(iv_pt(1.0), iv_mul(sh->eps, iv_sub(iv_mul(iv_pt(2.0), u2), iv_pt(1.0))));
    } else {
        iv u4 = iv_sqr(u2);
        iv P4 = iv_div(iv_add(iv_sub(iv_mul(iv_pt(35.0), u4), iv_mul(iv_pt(30.0), u2)), iv_pt(3.0)), iv_pt(8.0));
        R = iv_add(iv_pt(1.0), iv_mul(sh->eps, P4));
    }
    return iv_sub(r, R);
}

static void gradF3(const Shape3D *sh, iv x, iv y, iv z, iv *gx, iv *gy, iv *gz) {
    iv x2 = iv_sqr(x), y2 = iv_sqr(y), z2 = iv_sqr(z);
    iv rho2 = iv_add(x2, y2);
    iv r2 = iv_add(rho2, z2);
    iv r = iv_sqrt(r2);
    iv xhat = iv_unit_comp(x, iv_add(y2, z2));
    iv yhat = iv_unit_comp(y, iv_add(x2, z2));
    iv u = iv_unit_comp(z, rho2);
    iv dR;
    if (sh->kind == 1) {
        dR = iv_mul(iv_mul(iv_pt(4.0), sh->eps), u);
    } else {
        iv u2 = iv_sqr(u);
        dR = iv_mul(sh->eps, iv_div(iv_sub(iv_mul(iv_pt(140.0), iv_mul(u2, u)), iv_mul(iv_pt(60.0), u)), iv_pt(8.0)));
    }
    iv dR_over_r = iv_div(dR, r);
    iv fac = iv_add(iv_pt(1.0), iv_mul(dR_over_r, u));
    iv om_u2 = iv_sub(iv_pt(1.0), iv_sqr(u));
    if (om_u2.lo < 0.0) om_u2.lo = 0.0;
    *gx = iv_mul(fac, xhat);
    *gy = iv_mul(fac, yhat);
    *gz = iv_sub(u, iv_mul(dR_over_r, om_u2));
}

static iv F3_eval(const Shape3D *sh, iv x, iv y, iv z) {
    iv direct = F3_raw(sh, x, y, z);
    if (direct.lo > 0.0 || direct.hi < 0.0) return direct;
    iv r2 = iv_add(iv_add(iv_sqr(x), iv_sqr(y)), iv_sqr(z));
    if (r2.lo <= 0.0025) return direct;
    double mx = 0.5 * (x.lo + x.hi), my = 0.5 * (y.lo + y.hi), mz = 0.5 * (z.lo + z.hi);
    iv fm = F3_raw(sh, iv_pt(mx), iv_pt(my), iv_pt(mz));
    iv gx, gy, gz;
    gradF3(sh, x, y, z, &gx, &gy, &gz);
    iv mv = iv_add(fm, iv_add(iv_add(iv_mul(gx, iv_sub(x, iv_pt(mx))),
                                     iv_mul(gy, iv_sub(y, iv_pt(my)))),
                              iv_mul(gz, iv_sub(z, iv_pt(mz)))));
    return (iv){ (direct.lo > mv.lo) ? direct.lo : mv.lo,
                 (direct.hi < mv.hi) ? direct.hi : mv.hi };
}

/* Certify that the outgoing ray { H + s * V : s > 0 } stays strictly inside Omega^c (F > 0).
 * Uses MVT near s = 0 (since F(h) = 0 identically for every h in H) + coarse-to-fine scan to exit B_{R_max}. */
static int certify_escape_3d(const Shape3D *sh, iv hx, iv hy, iv hz, iv vx, iv vy, iv vz) {
    double R2 = ru_mul(sh->R_max, sh->R_max);
    /* Step 1: MVT on (0, delta] */
    static const double deltas[7] = { 0.4, 0.25, 0.15, 0.08, 0.04, 0.02, 0.008 };
    double delta = 0.0;
    for (int k = 0; k < 7; ++k) {
        iv td = { 0.0, deltas[k] };
        iv ex = iv_add(hx, iv_mul(td, vx));
        iv ey = iv_add(hy, iv_mul(td, vy));
        iv ez = iv_add(hz, iv_mul(td, vz));
        iv er2 = iv_add(iv_add(iv_sqr(ex), iv_sqr(ey)), iv_sqr(ez));
        if (er2.lo <= 0.0025) continue;
        iv gx, gy, gz;
        gradF3(sh, ex, ey, ez, &gx, &gy, &gz);
        iv ddf = iv_add(iv_add(iv_mul(vx, gx), iv_mul(vy, gy)), iv_mul(vz, gz));
        if (ddf.lo > 0.0) { delta = deltas[k]; break; }
    }
    if (delta == 0.0) return 0;

    /* Step 2: cover [delta, L_esc] with adaptive stepping */
    double L_esc = 4.0;
    double s = delta;
    double step = 0.125;
    int guard = 0;
    while (s < L_esc) {
        double s1 = ru_add(s, step);
        if (s1 > L_esc) s1 = L_esc;
        iv si = { s, s1 };
        iv ex = iv_add(hx, iv_mul(si, vx));
        iv ey = iv_add(hy, iv_mul(si, vy));
        iv ez = iv_add(hz, iv_mul(si, vz));
        iv er2 = iv_add(iv_add(iv_sqr(ex), iv_sqr(ey)), iv_sqr(ez));
        if (er2.lo > R2) {
            iv e0x = iv_add(hx, iv_mul(iv_pt(s), vx));
            iv e0y = iv_add(hy, iv_mul(iv_pt(s), vy));
            iv e0z = iv_add(hz, iv_mul(iv_pt(s), vz));
            iv rec = iv_add(iv_add(iv_mul(e0x, vx), iv_mul(e0y, vy)), iv_mul(e0z, vz));
            if (rec.lo > 0.0) return 1; /* strictly outside B_{R_max} and receding forever! */
        }
        iv fv = F3_eval(sh, ex, ey, ez);
        if (fv.lo > 0.0) {
            s = s1;
            if (step < 0.25) step = ru_mul(step, 1.5);
        } else {
            step = rd_mul(step, 0.5);
            if (step < 0.004 || ++guard > 120) return 0;
        }
    }
    iv ex = iv_add(hx, iv_mul(iv_pt(L_esc), vx));
    iv ey = iv_add(hy, iv_mul(iv_pt(L_esc), vy));
    iv ez = iv_add(hz, iv_mul(iv_pt(L_esc), vz));
    iv er2 = iv_add(iv_add(iv_sqr(ex), iv_sqr(ey)), iv_sqr(ez));
    iv rec = iv_add(iv_add(iv_mul(ex, vx), iv_mul(ey, vy)), iv_mul(ez, vz));
    return (er2.lo > R2 && rec.lo > 0.0) ? 1 : 0;
}

static void eval_surface_3d_patch(const Shape3D *sh, iv u_iv, iv *area_w,
                                  iv *hx, iv *hz, iv *nx, iv *nz) {
    /* u = cos(theta_x) in [0, 1], sin(theta_x) = sqrt(1 - u^2) */
    iv u2 = iv_sqr(u_iv);
    iv om_u2 = iv_sub(iv_pt(1.0), u2);
    if (om_u2.lo < 0.0) om_u2.lo = 0.0;
    iv s_th = iv_sqrt(om_u2);
    iv R, dR_du;
    if (sh->kind == 1) {
        R = iv_add(iv_pt(1.0), iv_mul(sh->eps, iv_sub(iv_mul(iv_pt(2.0), u2), iv_pt(1.0))));
        dR_du = iv_mul(iv_mul(iv_pt(4.0), sh->eps), u_iv);
    } else {
        iv u4 = iv_sqr(u2);
        iv P4 = iv_div(iv_add(iv_sub(iv_mul(iv_pt(35.0), u4), iv_mul(iv_pt(30.0), u2)), iv_pt(3.0)), iv_pt(8.0));
        iv dP4 = iv_div(iv_sub(iv_mul(iv_pt(140.0), iv_mul(u2, u_iv)), iv_mul(iv_pt(60.0), u_iv)), iv_pt(8.0));
        R = iv_add(iv_pt(1.0), iv_mul(sh->eps, P4));
        dR_du = iv_mul(sh->eps, dP4);
    }
    /* Surface point in xz-plane (phi = 0): H = (R * s_th, 0, R * u) */
    *hx = iv_mul(R, s_th);
    *hz = iv_mul(R, u_iv);
    /* Surface area density in u: dA / (4*pi*du) = R * sqrt(R^2 + (1-u^2) dR_du^2) */
    iv dR_dth = iv_mul(iv_neg(s_th), dR_du);
    iv spd = iv_sqrt(iv_add(iv_sqr(R), iv_sqr(dR_dth)));
    *area_w = iv_mul(R, spd);
    /* Outward unit normal in xz-plane:
     * Tangent in increasing theta: dH/dth = (dR_dth * s_th + R * u, 0, dR_dth * u - R * s_th)
     * Outward normal = (R*s_th - dR_dth*u, 0, R*u + dR_dth*s_th) / spd
     * Check at theta=0 (u=1, s_th=0): (0, 0, R)/R = (0, 0, 1).
     * Check at theta=pi/2 (u=0, s_th=1, dR_dth=0): (R, 0, 0)/R = (1, 0, 0). Exact! */
    iv gx = iv_sub(iv_mul(R, s_th), iv_mul(dR_dth, u_iv));
    iv gz = iv_add(iv_mul(R, u_iv), iv_mul(dR_dth, s_th));
    *nx = iv_unit_comp(gx, iv_sqr(gz));
    *nz = iv_unit_comp(gz, iv_sqr(gx));
}

static iv surface_area_3d_fine(const Shape3D *sh) {
    int N = 4096;
    double du_lo = rd_div(1.0, (double)N), du_hi = ru_div(1.0, (double)N);
    double alo = 0.0, ahi = 0.0;
    for (int i = 0; i < N; ++i) {
        iv u_iv = { rd_div((double)i, (double)N), ru_div((double)(i + 1), (double)N) };
        iv aw, hx, hz, nx, nz;
        eval_surface_3d_patch(sh, u_iv, &aw, &hx, &hz, &nx, &nz);
        alo = rd_add(alo, rd_mul(aw.lo, du_lo));
        ahi = ru_add(ahi, ru_mul(aw.hi, du_hi));
    }
    return (iv){ alo, ahi };
}

static void certify_3d_shape(const Shape3D *sh, int Nu, int Nxi, int Npsi) {
    iv area_red = surface_area_3d_fine(sh); /* exact enclosure of |dOmega| / (4*pi) */
    iv half_pi = iv_mul(iv_pt(0.5), PI_IV);
    double Pmax = half_pi.lo;

    double *psi_g = (double *)malloc((size_t)(Npsi + 1) * sizeof(double));
    iv *spsi = (iv *)malloc((size_t)(Npsi + 1) * sizeof(iv));
    iv *cpsi = (iv *)malloc((size_t)(Npsi + 1) * sizeof(iv));
    for (int ip = 0; ip <= Npsi; ++ip) {
        psi_g[ip] = (ip == Npsi) ? Pmax : rd_mul(Pmax, (double)ip / (double)Npsi);
        iv_sincos_q1(iv_pt(psi_g[ip]), &spsi[ip], &cpsi[ip]);
    }

    double du_lo = rd_div(1.0, (double)Nu);
    double dxi_lo = rd_div(1.0, (double)Nxi);
    double i1_num_lo = 0.0;

    for (int iu = 0; iu < Nu; ++iu) {
        iv u_iv = { rd_div((double)iu, (double)Nu), ru_div((double)(iu + 1), (double)Nu) };
        iv aw, hx, hz, nx, nz;
        eval_surface_3d_patch(sh, u_iv, &aw, &hx, &hz, &nx, &nz);

        /* Orthonormal tangent basis at H: t1 = (-nz, 0, nx), t2 = (0, 1, 0) */
        iv t1x = iv_neg(nz), t1z = nx;
        double frac_lo = 0.0;

        for (int ix = 0; ix < Nxi; ++ix) {
            iv xi = { rd_div((double)ix, (double)Nxi), ru_div((double)(ix + 1), (double)Nxi) };
            iv rperp = iv_sqrt(xi);
            iv om_xi = iv_sub(iv_pt(1.0), xi);
            if (om_xi.lo < 0.0) om_xi.lo = 0.0;
            iv cn = iv_sqrt(om_xi); /* cos(alpha) = v . n */

            for (int ip = 0; ip < Npsi; ++ip) {
                double dpsi_lo = rd_sub(psi_g[ip + 1], psi_g[ip]);
                iv cp = { cpsi[ip + 1].lo, cpsi[ip].hi };
                iv sp = { spsi[ip].lo, spsi[ip + 1].hi };
                iv rc = iv_mul(rperp, cp);
                iv rs = iv_mul(rperp, sp);

                iv vpx = iv_add(iv_mul(cn, nx), iv_mul(rc, t1x));
                iv vpy = rs;
                iv vpz = iv_add(iv_mul(cn, nz), iv_mul(rc, t1z));
                if (!certify_escape_3d(sh, hx, iv_pt(0.0), hz, vpx, vpy, vpz)) continue;

                iv vmx = iv_sub(iv_mul(cn, nx), iv_mul(rc, t1x));
                iv vmy = iv_neg(rs);
                iv vmz = iv_sub(iv_mul(cn, nz), iv_mul(rc, t1z));
                if (!certify_escape_3d(sh, hx, iv_pt(0.0), hz, vmx, vmy, vmz)) continue;

                frac_lo = rd_add(frac_lo, rd_mul(dxi_lo, dpsi_lo));
            }
        }
        double patch_frac_lo = rd_div(rd_mul(2.0, frac_lo), PI_IV.hi);
        i1_num_lo = rd_add(i1_num_lo, rd_mul(rd_mul(aw.lo, du_lo), patch_frac_lo));
    }

    double r1_lo = rd_div(i1_num_lo, area_red.hi);
    double L2_lo = rd_sub(rd_mul(rd_div(288.0, 625.0), r1_lo), ru_div(83.0, 625.0));
    double four_L2_lo = rd_mul(4.0, L2_lo);
    long long r1_q = (long long)(rd_mul(r1_lo, 10000.0));

    double A_full_lo = rd_mul(rd_mul(4.0, PI_IV.lo), area_red.lo);
    double A_full_hi = ru_mul(ru_mul(4.0, PI_IV.hi), area_red.hi);
    printf("3D %-18s | grid=%dx%dx%d | area=[%.5f,%.5f] | rho1>=%.6f (>0.83073) | 4*L2(P2fl)>=%.6f %s | rat_r1=%lld/10000\n",
           sh->name, Nu, Nxi, Npsi, A_full_lo, A_full_hi, r1_lo,
           four_L2_lo, (four_L2_lo > 1.0 ? "[CERTIFIED > 1]" : "[FAIL]"), r1_q);
    fflush(stdout);
    free(psi_g); free(spsi); free(cpsi);
    if (!(four_L2_lo > 1.0)) {
        fprintf(stderr, "FAIL: 3D shape %s did not certify 4*L2 > 1!\n", sh->name);
        exit(1);
    }
}

/* =========================================================================
 * PART B: 2D Shapes in Santalo Boundary Coordinates
 *   kind = 1: 2D Peanut eps = 3/4 = 0.75 (7:1 pinch)
 *   kind = 2: 2D Cassini Dumbbell b/a = 101/100 = 1.01 (10:1 pinch)
 *   kind = 3: 2D 4-lobe star eps = 1/4 = 0.25
 * ========================================================================= */
typedef struct {
    const char *name;
    int kind;
    iv param;
    double R_max;
    double r_min_inner;
} Shape2D;

static iv F2_raw(const Shape2D *sh, iv x, iv y) {
    iv x2 = iv_sqr(x), y2 = iv_sqr(y);
    iv r2 = iv_add(x2, y2);
    double rmin2 = rd_mul(sh->r_min_inner, sh->r_min_inner);
    if (r2.hi < rmin2) return iv_pt(-1.0);
    if (sh->kind == 2) {
        iv b4 = iv_sqr(iv_sqr(sh->param));
        return iv_sub(iv_sub(iv_sqr(iv_add(r2, iv_pt(1.0))), iv_mul(iv_pt(4.0), x2)), b4);
    }
    if (r2.lo <= 0.0) return (iv){ -2.0, 2.0 };
    iv r = iv_sqrt(r2);
    iv c = iv_unit_comp(x, y2);
    iv c2 = iv_sqr(c);
    if (sh->kind == 1) {
        iv R = iv_add(iv_pt(1.0), iv_mul(sh->param, iv_sub(iv_mul(iv_pt(2.0), c2), iv_pt(1.0))));
        return iv_sub(r, R);
    } else {
        iv c4 = iv_sqr(c2);
        iv cos4 = iv_add(iv_sub(iv_mul(iv_pt(8.0), c4), iv_mul(iv_pt(8.0), c2)), iv_pt(1.0));
        return iv_sub(r, iv_add(iv_pt(1.0), iv_mul(sh->param, cos4)));
    }
}

static void gradF2(const Shape2D *sh, iv x, iv y, iv *gx, iv *gy) {
    iv x2 = iv_sqr(x), y2 = iv_sqr(y);
    iv r2 = iv_add(x2, y2);
    if (sh->kind == 2) {
        *gx = iv_mul(iv_mul(iv_pt(4.0), x), iv_sub(r2, iv_pt(1.0)));
        *gy = iv_mul(iv_mul(iv_pt(4.0), y), iv_add(r2, iv_pt(1.0)));
        return;
    }
    iv r = iv_sqrt(r2);
    iv c = iv_unit_comp(x, y2), s = iv_unit_comp(y, x2);
    iv dR_dth;
    if (sh->kind == 1) {
        dR_dth = iv_mul(iv_mul(iv_pt(-4.0), sh->param), iv_mul(c, s));
    } else {
        iv c2m1 = iv_sub(iv_mul(iv_pt(2.0), iv_sqr(c)), iv_pt(1.0));
        dR_dth = iv_mul(iv_mul(iv_pt(-16.0), sh->param), iv_mul(iv_mul(c, s), c2m1));
    }
    iv q = iv_div(dR_dth, r);
    *gx = iv_add(c, iv_mul(q, s));
    *gy = iv_sub(s, iv_mul(q, c));
}

static iv F2_eval(const Shape2D *sh, iv x, iv y) {
    iv direct = F2_raw(sh, x, y);
    if (direct.lo > 0.0 || direct.hi < 0.0) return direct;
    iv r2 = iv_add(iv_sqr(x), iv_sqr(y));
    if (sh->kind != 2 && r2.lo <= 0.0025) return direct;
    double mx = 0.5 * (x.lo + x.hi), my = 0.5 * (y.lo + y.hi);
    iv fm = F2_raw(sh, iv_pt(mx), iv_pt(my));
    iv gx, gy;
    gradF2(sh, x, y, &gx, &gy);
    iv mv = iv_add(fm, iv_add(iv_mul(gx, iv_sub(x, iv_pt(mx))),
                              iv_mul(gy, iv_sub(y, iv_pt(my)))));
    return (iv){ (direct.lo > mv.lo) ? direct.lo : mv.lo,
                 (direct.hi < mv.hi) ? direct.hi : mv.hi };
}

static int certify_escape_2d(const Shape2D *sh, iv hx, iv hy, iv vx, iv vy) {
    double R2 = ru_mul(sh->R_max, sh->R_max);
    static const double deltas[7] = { 0.4, 0.25, 0.15, 0.08, 0.04, 0.02, 0.008 };
    double delta = 0.0;
    for (int k = 0; k < 7; ++k) {
        iv td = { 0.0, deltas[k] };
        iv ex = iv_add(hx, iv_mul(td, vx)), ey = iv_add(hy, iv_mul(td, vy));
        iv er2 = iv_add(iv_sqr(ex), iv_sqr(ey));
        if (sh->kind != 2 && er2.lo <= 0.0025) continue;
        iv gx, gy;
        gradF2(sh, ex, ey, &gx, &gy);
        iv ddf = iv_add(iv_mul(vx, gx), iv_mul(vy, gy));
        if (ddf.lo > 0.0) { delta = deltas[k]; break; }
    }
    if (delta == 0.0) return 0;

    double L_esc = 4.0;
    double s = delta;
    double step = 0.125;
    int guard = 0;
    while (s < L_esc) {
        double s1 = ru_add(s, step);
        if (s1 > L_esc) s1 = L_esc;
        iv si = { s, s1 };
        iv ex = iv_add(hx, iv_mul(si, vx)), ey = iv_add(hy, iv_mul(si, vy));
        iv er2 = iv_add(iv_sqr(ex), iv_sqr(ey));
        if (er2.lo > R2) {
            iv e0x = iv_add(hx, iv_mul(iv_pt(s), vx)), e0y = iv_add(hy, iv_mul(iv_pt(s), vy));
            iv rec = iv_add(iv_mul(e0x, vx), iv_mul(e0y, vy));
            if (rec.lo > 0.0) return 1;
        }
        iv fv = F2_eval(sh, ex, ey);
        if (fv.lo > 0.0) {
            s = s1;
            if (step < 0.25) step = ru_mul(step, 1.5);
        } else {
            step = rd_mul(step, 0.5);
            if (step < 0.004 || ++guard > 120) return 0;
        }
    }
    iv ex = iv_add(hx, iv_mul(iv_pt(L_esc), vx)), ey = iv_add(hy, iv_mul(iv_pt(L_esc), vy));
    iv er2 = iv_add(iv_sqr(ex), iv_sqr(ey));
    iv rec = iv_add(iv_mul(ex, vx), iv_mul(ey, vy));
    return (er2.lo > R2 && rec.lo > 0.0) ? 1 : 0;
}

static iv perimeter_2d_fine(const Shape2D *sh) {
    int N = 8192;
    iv half_pi = iv_mul(iv_pt(0.5), PI_IV);
    double Tmax = half_pi.lo;
    double plo = 0.0, phi = 0.0;
    double th_prev = 0.0;
    iv s_prev, c_prev;
    iv_sincos_q1(iv_pt(0.0), &s_prev, &c_prev);
    for (int i = 0; i < N; ++i) {
        double th_next = (i == N - 1) ? Tmax : rd_mul(Tmax, (double)(i + 1) / (double)N);
        iv s_next, c_next;
        iv_sincos_q1(iv_pt(th_next), &s_next, &c_next);
        double dth_lo = rd_sub(th_next, th_prev);
        double dth_hi = ru_sub(th_next, th_prev);
        iv s1 = { s_prev.lo, s_next.hi };
        iv c1 = { c_next.lo, c_prev.hi };
        iv c2 = iv_sub(iv_mul(iv_pt(2.0), iv_sqr(c1)), iv_pt(1.0));
        iv s2 = iv_mul(iv_pt(2.0), iv_mul(s1, c1));
        iv R, dR;
        if (sh->kind == 1) {
            R = iv_add(iv_pt(1.0), iv_mul(sh->param, c2));
            dR = iv_mul(iv_mul(iv_pt(-2.0), sh->param), s2);
        } else if (sh->kind == 2) {
            iv b4 = iv_sqr(iv_sqr(sh->param));
            iv sq = iv_sqrt(iv_sub(b4, iv_sqr(s2)));
            iv r2 = iv_add(c2, sq);
            R = iv_sqrt(r2);
            iv dr2 = iv_sub(iv_mul(iv_pt(-2.0), s2), iv_div(iv_mul(iv_pt(2.0), iv_mul(s2, c2)), sq));
            dR = iv_div(dr2, iv_mul(iv_pt(2.0), R));
        } else {
            iv c4 = iv_sub(iv_mul(iv_pt(2.0), iv_sqr(c2)), iv_pt(1.0));
            iv s4 = iv_mul(iv_pt(2.0), iv_mul(s2, c2));
            R = iv_add(iv_pt(1.0), iv_mul(sh->param, c4));
            dR = iv_mul(iv_mul(iv_pt(-4.0), sh->param), s4);
        }
        iv spd = iv_sqrt(iv_add(iv_sqr(R), iv_sqr(dR)));
        plo = rd_add(plo, rd_mul(spd.lo, dth_lo));
        phi = ru_add(phi, ru_mul(spd.hi, dth_hi));
        th_prev = th_next; s_prev = s_next; c_prev = c_next;
    }
    phi = ru_add(phi, ru_mul(ru_sub(half_pi.hi, half_pi.lo), ru_mul(2.0, sh->R_max)));
    return (iv){ plo, phi };
}

static void certify_2d_shape(const Shape2D *sh, int Nth, int Nu) {
    iv perim_q = perimeter_2d_fine(sh); /* exact 1/4-perimeter enclosure */
    iv half_pi = iv_mul(iv_pt(0.5), PI_IV);
    double Tmax = half_pi.lo;

    double *th_g = (double *)malloc((size_t)(Nth + 1) * sizeof(double));
    iv *sth = (iv *)malloc((size_t)(Nth + 1) * sizeof(iv));
    iv *cth = (iv *)malloc((size_t)(Nth + 1) * sizeof(iv));
    for (int it = 0; it <= Nth; ++it) {
        th_g[it] = (it == Nth) ? Tmax : rd_mul(Tmax, (double)it / (double)Nth);
        iv_sincos_q1(iv_pt(th_g[it]), &sth[it], &cth[it]);
    }

    double du_lo = rd_div(1.0, (double)Nu);
    double i1_num_lo = 0.0;

    for (int it = 0; it < Nth; ++it) {
        double dth_lo = rd_sub(th_g[it + 1], th_g[it]);
        iv s1 = { sth[it].lo, sth[it + 1].hi };
        iv c1 = { cth[it + 1].lo, cth[it].hi };
        iv c2 = iv_sub(iv_mul(iv_pt(2.0), iv_sqr(c1)), iv_pt(1.0));
        iv s2 = iv_mul(iv_pt(2.0), iv_mul(s1, c1));
        iv R, dR;
        if (sh->kind == 1) {
            R = iv_add(iv_pt(1.0), iv_mul(sh->param, c2));
            dR = iv_mul(iv_mul(iv_pt(-2.0), sh->param), s2);
        } else if (sh->kind == 2) {
            iv b4 = iv_sqr(iv_sqr(sh->param));
            iv sq = iv_sqrt(iv_sub(b4, iv_sqr(s2)));
            iv r2 = iv_add(c2, sq);
            R = iv_sqrt(r2);
            iv dr2 = iv_sub(iv_mul(iv_pt(-2.0), s2), iv_div(iv_mul(iv_pt(2.0), iv_mul(s2, c2)), sq));
            dR = iv_div(dr2, iv_mul(iv_pt(2.0), R));
        } else {
            iv c4 = iv_sub(iv_mul(iv_pt(2.0), iv_sqr(c2)), iv_pt(1.0));
            iv s4 = iv_mul(iv_pt(2.0), iv_mul(s2, c2));
            R = iv_add(iv_pt(1.0), iv_mul(sh->param, c4));
            dR = iv_mul(iv_mul(iv_pt(-4.0), sh->param), s4);
        }
        iv spd = iv_sqrt(iv_add(iv_sqr(R), iv_sqr(dR)));
        double ds_lo = rd_mul(spd.lo, dth_lo);

        iv hx = iv_mul(R, c1), hy = iv_mul(R, s1);
        iv gx = iv_add(iv_mul(dR, s1), iv_mul(R, c1));
        iv gy = iv_sub(iv_mul(R, s1), iv_mul(dR, c1));
        iv nx = iv_unit_comp(gx, iv_sqr(gy));
        iv ny = iv_unit_comp(gy, iv_sqr(gx));
        iv tx = iv_neg(ny), ty = nx;

        double frac_lo = 0.0;
        for (int iu = 0; iu < Nu; ++iu) {
            iv u = { rd_div((double)iu, (double)Nu), ru_div((double)(iu + 1), (double)Nu) };
            iv om_u2 = iv_sub(iv_pt(1.0), iv_sqr(u));
            if (om_u2.lo < 0.0) om_u2.lo = 0.0;
            iv cn = iv_sqrt(om_u2);

            iv vpx = iv_add(iv_mul(cn, nx), iv_mul(u, tx));
            iv vpy = iv_add(iv_mul(cn, ny), iv_mul(u, ty));
            if (!certify_escape_2d(sh, hx, hy, vpx, vpy)) continue;

            iv vmx = iv_sub(iv_mul(cn, nx), iv_mul(u, tx));
            iv vmy = iv_sub(iv_mul(cn, ny), iv_mul(u, ty));
            if (!certify_escape_2d(sh, hx, hy, vmx, vmy)) continue;

            frac_lo = rd_add(frac_lo, du_lo);
        }
        i1_num_lo = rd_add(i1_num_lo, rd_mul(ds_lo, frac_lo));
    }

    double r1_lo = rd_div(i1_num_lo, perim_q.hi);
    double L2_lo = rd_sub(rd_mul(rd_div(288.0, 625.0), r1_lo), ru_div(83.0, 625.0));
    double four_L2_lo = rd_mul(4.0, L2_lo);
    long long r1_q = (long long)(rd_mul(r1_lo, 10000.0));

    printf("2D %-18s | grid=%dx%d | perim=[%.5f,%.5f] | rho1>=%.6f (>0.83073) | 4*L2(P2fl)>=%.6f %s | rat_r1=%lld/10000\n",
           sh->name, Nth, Nu, rd_mul(4.0, perim_q.lo), ru_mul(4.0, perim_q.hi), r1_lo,
           four_L2_lo, (four_L2_lo > 1.0 ? "[CERTIFIED > 1]" : "[FAIL]"), r1_q);
    fflush(stdout);
    free(th_g); free(sth); free(cth);
    if (!(four_L2_lo > 1.0)) {
        fprintf(stderr, "FAIL: 2D shape %s did not certify 4*L2 > 1!\n", sh->name);
        exit(1);
    }
}

int main(void) {
    set_sse_round_upward();
    if (!(ru_add(1.0, 1e-18) > 1.0 && rd_add(1.0, 1e-18) == 1.0
          && ru_sub(1.0, 1e-18) == 1.0 && rd_sub(1.0, 1e-18) < 1.0)) {
        fprintf(stderr, "FATAL: SSE2 FE_UPWARD rounding verification failed!\n");
        return 2;
    }
    init_pi_iv();

    printf("=========================================================================================================================================\n");
    printf("Standalone C99 Zero-Libm Directed-Rounding Santalo Interval Certifier (0-PO P_2^{fl,rat} + Symplectic Bound rho1 > 319/384)\n");
    printf("=========================================================================================================================================\n");
    printf("Machin pi enclosure: [%.15f, %.15f]\n", PI_IV.lo, PI_IV.hi);
    printf("-----------------------------------------------------------------------------------------------------------------------------------------\n");

    /* Part A: Genuinely new d = 3 deeply non-convex exterior-nontrapping shapes */
    Shape3D s3_peanut = { "Peanut eps=0.85", 1, iv_rat(17, 20), 1.875, 0.140625 };
    Shape3D s3_star4  = { "Star P4 eps=0.45", 2, iv_rat(9, 20), 1.5,   0.75 };
    certify_3d_shape(&s3_peanut, 256, 32, 32);
    certify_3d_shape(&s3_star4,  256, 48, 48);

    printf("-----------------------------------------------------------------------------------------------------------------------------------------\n");

    /* Part B: 2D deeply non-convex cross-method illustrations (subsumed in 2D by Tang-Wang 2612.14211) */
    Shape2D s2_peanut  = { "Peanut eps=0.75",  1, iv_rat(3, 4),    1.875, 0.234375 };
    Shape2D s2_cassini = { "Cassini b/a=1.01", 2, iv_rat(101, 100), 1.5,  0.125 };
    Shape2D s2_star4   = { "4-star eps=0.25",  3, iv_rat(1, 4),    1.375, 0.71875 };
    certify_2d_shape(&s2_peanut,  512, 128);
    certify_2d_shape(&s2_cassini, 2048, 128);
    certify_2d_shape(&s2_star4,   512, 128);

    printf("=========================================================================================================================================\n");
    printf("ALL 5 NON-CONVEX INTERVAL CERTIFICATES PASSED (4 * L_2(P_2^{fl,rat}) > 1, ZERO PERIODIC-ORBIT THEOREMS, ZERO LIBM).\n");
    return 0;
}
