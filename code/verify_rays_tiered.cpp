// Corroborating Numerical Evidence: Shadow-Adapted 2D and 3D Ray Tracing
// for Multi-Step Single-Bounce Ratios rho, rho^(1), rho^(2), rho^(3), rho^(4)
// and Tiered-Harmonic Unitarity Bounds.
//
// HONEST SCOPE DISTINCTION:
//   This C++ floating-point midpoint/Monte Carlo program provides CORROBORATING
//   NUMERICAL EVIDENCE ONLY (not rigorous enclosures). Rigorous directed-rounding,
//   zero-libm, zero-FMA, -O0 == -O2 byte-identical interval certificates are
//   produced separately by code/certify_rays_c99.c.
//   For 3D Monte Carlo shapes, explicit standard errors (+- SE) are reported
//   alongside sample counts N_samples. For 2D shapes, symmetry fold factors
//   are printed explicitly.

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>

static constexpr double PI = 3.141592653589793238462643383279502884;

// Certified rational minorant constants (matching Lean 4 PolyaNeumannNonconvex):
static constexpr double MU_P2FL = 41.0 / 125.0;
static constexpr double R2_P2FL = 13.0 / 125.0;
static constexpr double M_P2FL  = 18.0 / 625.0;

static constexpr double MU_P3P  = 17.0 / 50.0;
static constexpr double R2_P3P  = 33.0 / 320.0;    // certified rational UB on sqrt(17)/40
static constexpr double R3_P3P  = 197.0 / 4000.0;  // certified rational UB on sqrt(97)/200

static constexpr double MU_V3   = 3.0 / 8.0;
static constexpr double R2_V3   = 149.0 / 1000.0;  // certified rational UB
static constexpr double R3_V3   = 13.0 / 200.0;    // certified rational UB
static constexpr double M_V3    = 9.0 / 100.0;     // certified Fejer-Riesz SOS floor

struct Shape2D {
    std::string name;
    int kind; // 1=peanut, 2=star4, 3=star5, 4=cassini
    double param; // eps or b/a
    double R_bound;

    // Implicit defining function F(x, y) < 0 inside, F(x, y) > 0 outside
    double F(double x, double y) const {
        if (kind == 4) {
            // Cassini oval: ((x-1)^2 + y^2)((x+1)^2 + y^2) - b^4 = (r^2 + 1)^2 - 4 x^2 - b^4
            double r2 = x * x + y * y;
            double b4 = param * param * param * param;
            return (r2 + 1.0) * (r2 + 1.0) - 4.0 * x * x - b4;
        }
        double r = std::hypot(x, y);
        if (r < 1e-14) return -1.0;
        double th = std::atan2(y, x);
        double R;
        if (kind == 1) R = 1.0 + param * std::cos(2.0 * th);
        else if (kind == 2) R = 1.0 + param * std::cos(4.0 * th);
        else R = 1.0 + param * std::cos(5.0 * th);
        return r - R;
    }

    void gradF(double x, double y, double& gx, double& gy) const {
        if (kind == 4) {
            double r2 = x * x + y * y;
            gx = 4.0 * x * (r2 - 1.0);
            gy = 4.0 * y * (r2 + 1.0);
            return;
        }
        double r = std::hypot(x, y);
        double th = std::atan2(y, x);
        double dR = 0.0;
        if (kind == 1) dR = -2.0 * param * std::sin(2.0 * th);
        else if (kind == 2) dR = -4.0 * param * std::sin(4.0 * th);
        else dR = -5.0 * param * std::sin(5.0 * th);
        // grad(r - R(th)) = (x/r, y/r) - dR * (-y/r^2, x/r^2)
        gx = x / r + dR * y / (r * r);
        gy = y / r - dR * x / (r * r);
    }

    // Perimeter via high-order periodic trapezoidal rule
    double perimeter() const {
        int N = 4096;
        double dt = 2.0 * PI / N;
        double perim = 0.0;
        for (int i = 0; i < N; ++i) {
            double th = i * dt;
            if (kind == 4) {
                // Polar equation of Cassini oval: r^2 = cos(2 th) + sqrt(b^4 - sin^2(2 th))
                double c2 = std::cos(2.0 * th), s2 = std::sin(2.0 * th);
                double b4 = param * param * param * param;
                double sq = std::sqrt(b4 - s2 * s2);
                double r2 = c2 + sq;
                double r = std::sqrt(r2);
                double dr2 = -2.0 * s2 - (2.0 * s2 * c2) / sq;
                double dr = dr2 / (2.0 * r);
                perim += std::hypot(r, dr) * dt;
            } else {
                double R, dR;
                if (kind == 1) { R = 1.0 + param * std::cos(2.0 * th); dR = -2.0 * param * std::sin(2.0 * th); }
                else if (kind == 2) { R = 1.0 + param * std::cos(4.0 * th); dR = -4.0 * param * std::sin(4.0 * th); }
                else { R = 1.0 + param * std::cos(5.0 * th); dR = -5.0 * param * std::sin(5.0 * th); }
                perim += std::hypot(R, dR) * dt;
            }
        }
        return perim;
    }

    // Find first entry t_hit along ray p(t) = (px, py) + t*(wx, wy) for t in [-L, L]
    bool first_hit(double px, double py, double wx, double wy, double& t_hit) const {
        double L = R_bound + 0.2;
        int ns = 240;
        double dt = 2.0 * L / ns;
        double t0 = -L;
        double f0 = F(px + t0 * wx, py + t0 * wy);
        for (int i = 1; i <= ns; ++i) {
            double t1 = -L + i * dt;
            double f1 = F(px + t1 * wx, py + t1 * wy);
            if (f0 > 0.0 && f1 <= 0.0) {
                double a = t0, b = t1;
                for (int it = 0; it < 50; ++it) {
                    double m = 0.5 * (a + b);
                    if (F(px + m * wx, py + m * wy) > 0.0) a = m;
                    else b = m;
                }
                t_hit = 0.5 * (a + b);
                return true;
            }
            t0 = t1; f0 = f1;
        }
        return false;
    }

    // Check if forward ray from x0 + eps*w escapes to infinity without re-hitting Omega
    bool forward_escapes(double x0, double y0, double wx, double wy) const {
        double L = 2.0 * R_bound + 0.5;
        int ns = 220;
        double eps = 1e-6;
        double dt = (L - eps) / ns;
        for (int i = 0; i <= ns; ++i) {
            double t = eps + i * dt;
            if (F(x0 + t * wx, y0 + t * wy) <= 0.0) return false;
        }
        return true;
    }

    // Apply single-bounce exterior billiard step kappa(w, eta) -> (w_out, eta_out)
    // Returns false if ray misses, is glancing, or reflected ray hits obstacle again!
    bool step_kappa(double wx, double wy, double eta, double& wx_out, double& wy_out, double& eta_out) const {
        // Base point perpendicular to w: p = eta * (-wy, wx)
        double px = -eta * wy;
        double py = eta * wx;
        double thit;
        if (!first_hit(px, py, wx, wy, thit)) return false;
        double hx = px + thit * wx;
        double hy = py + thit * wy;
        double gx, gy;
        gradF(hx, hy, gx, gy);
        double gn = std::hypot(gx, gy);
        double nx = gx / gn, ny = gy / gn;
        double wdotn = wx * nx + wy * ny;
        if (wdotn >= -1e-9) return false; // glancing
        wx_out = wx - 2.0 * wdotn * nx;
        wy_out = wy - 2.0 * wdotn * ny;
        if (!forward_escapes(hx, hy, wx_out, wy_out)) return false;
        // Impact parameter of reflected line: eta_out = hx * (-wy_out) + hy * wx_out
        eta_out = -hx * wy_out + hy * wx_out;
        return true;
    }
};

static void run_2d(const Shape2D& sh, int N_ang_sector, int N_eta, int fold_sym = 1) {
    double perim = sh.perimeter();
    double dth = (2.0 * PI / fold_sym) / N_ang_sector;
    double deta = 2.0 * sh.R_bound / N_eta;
    double area_cell = dth * deta * fold_sym;
    double norm = 2.0 * perim; // omega_1 * |dOmega| = 2 * perimeter

    double c_hit = 0.0, c1 = 0.0, c2 = 0.0, c3 = 0.0, c4 = 0.0;
    for (int ia = 0; ia < N_ang_sector; ++ia) {
        double th = (ia + 0.5) * dth;
        double wx0 = std::cos(th), wy0 = std::sin(th);
        for (int ie = 0; ie < N_eta; ++ie) {
            double eta0 = -sh.R_bound + (ie + 0.5) * deta;
            double px = -eta0 * wy0, py = eta0 * wx0;
            double thit;
            if (!sh.first_hit(px, py, wx0, wy0, thit)) continue;
            c_hit += area_cell;
            double wx = wx0, wy = wy0, eta = eta0;
            double wx1, wy1, eta1;
            if (!sh.step_kappa(wx, wy, eta, wx1, wy1, eta1)) continue;
            c1 += area_cell;
            double wx2, wy2, eta2;
            if (!sh.step_kappa(wx1, wy1, eta1, wx2, wy2, eta2)) continue;
            c2 += area_cell;
            double wx3, wy3, eta3;
            if (!sh.step_kappa(wx2, wy2, eta2, wx3, wy3, eta3)) continue;
            c3 += area_cell;
            double wx4, wy4, eta4;
            if (!sh.step_kappa(wx3, wy3, eta3, wx4, wy4, eta4)) continue;
            c4 += area_cell;
        }
    }
    double rho = c_hit / norm;
    double r1 = c1 / norm, r2 = c2 / norm, r3 = c3 / norm, r4 = c4 / norm;
    double lb_p2fl = 4.0 * (MU_P2FL * r1 - R2_P2FL * (r1 - r2) - M_P2FL * (rho - r1));
    double lb_p3p  = 4.0 * (MU_P3P  * r1 - R2_P3P  * (r1 - r2) - R3_P3P * (r1 - r3));
    double lb_v3   = 4.0 * (MU_V3   * r1 - R2_V3   * (r1 - r2) - R3_V3  * (r1 - r3) - M_V3 * (rho - r1));
    std::printf("%-22s %7.4f %7.4f %7.4f %7.4f %7.4f | %8.4f %8.4f %8.4f  (grid %dx%d x %d-fold)\n",
                sh.name.c_str(), rho, r1, r2, r3, r4,
                lb_p2fl, lb_p3p, lb_v3, N_ang_sector, N_eta, fold_sym);
}

// 3D Axisymmetric shapes: r(theta) = 1 + eps * f(cos theta)
struct Shape3D {
    std::string name;
    int kind; // 1=3D peanut (1 + eps*cos(2*th)), 2=3D star P4 (1 + eps*P4(cos th))
    double eps;
    double R_bound;

    double R_of_u(double u) const {
        // u = cos(theta) = z / r
        if (kind == 1) return 1.0 + eps * (2.0 * u * u - 1.0);
        // P_4(u) = (35 u^4 - 30 u^2 + 3) / 8
        double u2 = u * u;
        return 1.0 + eps * (35.0 * u2 * u2 - 30.0 * u2 + 3.0) / 8.0;
    }

    double dR_du(double u) const {
        if (kind == 1) return 4.0 * eps * u;
        return eps * (140.0 * u * u * u - 60.0 * u) / 8.0;
    }

    double F(double x, double y, double z) const {
        double r = std::sqrt(x * x + y * y + z * z);
        if (r < 1e-14) return -1.0;
        return r - R_of_u(z / r);
    }

    void gradF(double x, double y, double z, double& gx, double& gy, double& gz) const {
        double r = std::sqrt(x * x + y * y + z * z);
        double u = z / r;
        double dR = dR_du(u);
        // grad(u) = (-x z / r^3, -y z / r^3, (x^2 + y^2) / r^3)
        double r3 = r * r * r;
        gx = x / r - dR * (-x * z / r3);
        gy = y / r - dR * (-y * z / r3);
        gz = z / r - dR * ((x * x + y * y) / r3);
    }

    // Surface area via Gauss-Legendre / midpoint integral in theta
    double surface_area() const {
        int N = 4096;
        double dt = PI / N;
        double area = 0.0;
        for (int i = 0; i < N; ++i) {
            double th = (i + 0.5) * dt;
            double ct = std::cos(th), st = std::sin(th);
            double R = R_of_u(ct);
            double dR_dth = -st * dR_du(ct);
            area += 2.0 * PI * R * st * std::hypot(R, dR_dth) * dt;
        }
        return area;
    }

    bool first_hit(double px, double py, double pz, double wx, double wy, double wz, double& thit) const {
        double L = R_bound + 0.2;
        int ns = 180;
        double dt = 2.0 * L / ns;
        double t0 = -L;
        double f0 = F(px + t0 * wx, py + t0 * wy, pz + t0 * wz);
        for (int i = 1; i <= ns; ++i) {
            double t1 = -L + i * dt;
            double f1 = F(px + t1 * wx, py + t1 * wy, pz + t1 * wz);
            if (f0 > 0.0 && f1 <= 0.0) {
                double a = t0, b = t1;
                for (int it = 0; it < 48; ++it) {
                    double m = 0.5 * (a + b);
                    if (F(px + m * wx, py + m * wy, pz + m * wz) > 0.0) a = m;
                    else b = m;
                }
                thit = 0.5 * (a + b);
                return true;
            }
            t0 = t1; f0 = f1;
        }
        return false;
    }

    bool forward_escapes(double x0, double y0, double z0, double wx, double wy, double wz) const {
        double L = 2.0 * R_bound + 0.5;
        int ns = 180;
        double eps0 = 1e-6;
        double dt = (L - eps0) / ns;
        for (int i = 0; i <= ns; ++i) {
            double t = eps0 + i * dt;
            if (F(x0 + t * wx, y0 + t * wy, z0 + t * wz) <= 0.0) return false;
        }
        return true;
    }

    bool step_kappa(double px, double py, double pz, double wx, double wy, double wz,
                    double& px_out, double& py_out, double& pz_out,
                    double& wx_out, double& wy_out, double& wz_out) const {
        double thit;
        if (!first_hit(px, py, pz, wx, wy, wz, thit)) return false;
        double hx = px + thit * wx, hy = py + thit * wy, hz = pz + thit * wz;
        double gx, gy, gz;
        gradF(hx, hy, hz, gx, gy, gz);
        double gn = std::sqrt(gx * gx + gy * gy + gz * gz);
        double nx = gx / gn, ny = gy / gn, nz = gz / gn;
        double wdotn = wx * nx + wy * ny + wz * nz;
        if (wdotn >= -1e-9) return false;
        wx_out = wx - 2.0 * wdotn * nx;
        wy_out = wy - 2.0 * wdotn * ny;
        wz_out = wz - 2.0 * wdotn * nz;
        if (!forward_escapes(hx, hy, hz, wx_out, wy_out, wz_out)) return false;
        double dot = hx * wx_out + hy * wy_out + hz * wz_out;
        px_out = hx - dot * wx_out;
        py_out = hy - dot * wy_out;
        pz_out = hz - dot * wz_out;
        return true;
    }
};

static void run_3d(const Shape3D& sh, int N_samples) {
    double area = sh.surface_area();
    // Phase-space volume of box (omega in S^2, p in disk of radius R_bound in omega^perp):
    // 4*pi * (pi * R_bound^2). Denominator in rho = Vol / (omega_2 * |dOmega|) = Vol / (pi * area).
    // Ratio of box measure to denominator = 4 * pi * R_bound^2 / area.
    double scale = 4.0 * PI * sh.R_bound * sh.R_bound / area;
    std::mt19937_64 rng(20261220ULL + sh.kind * 1000ULL);
    std::uniform_real_distribution<double> U(0.0, 1.0);

    long long c_hit = 0, c1 = 0, c2 = 0, c3 = 0, c4 = 0;
    double sum_p2 = 0.0, sum_p2_sq = 0.0;
    double sum_p3 = 0.0, sum_p3_sq = 0.0;
    double sum_v3 = 0.0, sum_v3_sq = 0.0;
    for (int s = 0; s < N_samples; ++s) {
        // Uniform omega on S^2
        double z = 2.0 * U(rng) - 1.0;
        double phi = 2.0 * PI * U(rng);
        double rho_xy = std::sqrt(std::max(0.0, 1.0 - z * z));
        double wx = rho_xy * std::cos(phi), wy = rho_xy * std::sin(phi), wz = z;
        // Orthonormal basis (e1, e2) in omega^perp
        double ax = (std::fabs(wz) < 0.9) ? 0.0 : 1.0;
        double ay = 0.0;
        double az = (std::fabs(wz) < 0.9) ? 1.0 : 0.0;
        double e1x = ay * wz - az * wy;
        double e1y = az * wx - ax * wz;
        double e1z = ax * wy - ay * wx;
        double e1n = std::sqrt(e1x * e1x + e1y * e1y + e1z * e1z);
        e1x /= e1n; e1y /= e1n; e1z /= e1n;
        double e2x = wy * e1z - wz * e1y;
        double e2y = wz * e1x - wx * e1z;
        double e2z = wx * e1y - wy * e1x;
        double rr = sh.R_bound * std::sqrt(U(rng));
        double psi = 2.0 * PI * U(rng);
        double u1 = rr * std::cos(psi), u2 = rr * std::sin(psi);
        double px = u1 * e1x + u2 * e2x;
        double py = u1 * e1y + u2 * e2y;
        double pz = u1 * e1z + u2 * e2z;

        int i_hit = 0, i1 = 0, i2 = 0, i3 = 0, i4 = 0;
        double thit;
        if (sh.first_hit(px, py, pz, wx, wy, wz, thit)) {
            i_hit = 1; c_hit++;
            double px1, py1, pz1, wx1, wy1, wz1;
            if (sh.step_kappa(px, py, pz, wx, wy, wz, px1, py1, pz1, wx1, wy1, wz1)) {
                i1 = 1; c1++;
                double px2, py2, pz2, wx2, wy2, wz2;
                if (sh.step_kappa(px1, py1, pz1, wx1, wy1, wz1, px2, py2, pz2, wx2, wy2, wz2)) {
                    i2 = 1; c2++;
                    double px3, py3, pz3, wx3, wy3, wz3;
                    if (sh.step_kappa(px2, py2, pz2, wx2, wy2, wz2, px3, py3, pz3, wx3, wy3, wz3)) {
                        i3 = 1; c3++;
                        double px4, py4, pz4, wx4, wy4, wz4;
                        if (sh.step_kappa(px3, py3, pz3, wx3, wy3, wz3, px4, py4, pz4, wx4, wy4, wz4)) {
                            i4 = 1; c4++;
                        }
                    }
                }
            }
        }
        (void)i4;
        double vp2 = 4.0 * scale * (MU_P2FL * i1 - R2_P2FL * (i1 - i2) - M_P2FL * (i_hit - i1));
        double vp3 = 4.0 * scale * (MU_P3P  * i1 - R2_P3P  * (i1 - i2) - R3_P3P * (i1 - i3));
        double vv3 = 4.0 * scale * (MU_V3   * i1 - R2_V3   * (i1 - i2) - R3_V3  * (i1 - i3) - M_V3 * (i_hit - i1));
        sum_p2 += vp2; sum_p2_sq += vp2 * vp2;
        sum_p3 += vp3; sum_p3_sq += vp3 * vp3;
        sum_v3 += vv3; sum_v3_sq += vv3 * vv3;
    }
    double rho = scale * c_hit / N_samples;
    double r1 = scale * c1 / N_samples;
    double r2 = scale * c2 / N_samples;
    double r3 = scale * c3 / N_samples;
    double r4 = scale * c4 / N_samples;
    double lb_p2fl = sum_p2 / N_samples;
    double lb_p3p  = sum_p3 / N_samples;
    double lb_v3   = sum_v3 / N_samples;
    double se_p2 = std::sqrt(std::max(0.0, sum_p2_sq / N_samples - lb_p2fl * lb_p2fl) / N_samples);
    double se_p3 = std::sqrt(std::max(0.0, sum_p3_sq / N_samples - lb_p3p  * lb_p3p ) / N_samples);
    double se_v3 = std::sqrt(std::max(0.0, sum_v3_sq / N_samples - lb_v3   * lb_v3  ) / N_samples);
    std::printf("%-22s %7.4f %7.4f %7.4f %7.4f %7.4f | %8.4f %8.4f %8.4f  (MC N=%d, SE=%.4f/%.4f/%.4f)\n",
                sh.name.c_str(), rho, r1, r2, r3, r4,
                lb_p2fl, lb_p3p, lb_v3, N_samples, se_p2, se_p3, se_v3);
}

int main() {
    std::printf("========================================================================================================================================\n");
    std::printf("Corroborating Numerical Evidence (Non-Certified Float Midpoint/MC): 2D & 3D Shadow-Adapted Tiered-Harmonic Estimates\n");
    std::printf("  Note: Rigorous interval certificates (zero-libm C99, -O0==-O2, 0 FMA) are computed separately by code/certify_rays_c99.c.\n");
    std::printf("========================================================================================================================================\n");
    std::printf("%-22s %7s %7s %7s %7s %7s | %8s %8s %8s  %s\n",
                "Shape", "rho", "rho^(1)", "rho^(2)", "rho^(3)", "rho^(4)", "P2fl(0PO)", "P3+rat", "Vaaler3", "Discretization / MC SE");
    std::printf("----------------------------------------------------------------------------------------------------------------------------------------\n");

    run_2d({"2D Peanut 0.65",       1, 0.65, 1.70}, 200, 520, 2);
    run_2d({"2D Peanut 0.75",       1, 0.75, 1.80}, 200, 520, 2);
    run_2d({"2D Peanut 0.85",       1, 0.85, 1.90}, 200, 520, 2);
    run_2d({"2D Cassini b/a=1.01",  4, 1.01, 1.50}, 200, 520, 2);
    run_2d({"2D 4-star 0.25",       2, 0.25, 1.30}, 150, 520, 4);
    run_2d({"2D 4-star 0.30",       2, 0.30, 1.35}, 150, 520, 4);
    run_2d({"2D 5-star 0.25",       3, 0.25, 1.30}, 320, 1040, 5);

    std::printf("----------------------------------------------------------------------------------------------------------------------------------------\n");
    run_3d({"3D Peanut 0.85",       1, 0.85, 1.90}, 120000);
    run_3d({"3D Star P4 0.45",      2, 0.45, 1.50}, 120000);
    std::printf("========================================================================================================================================\n");
    std::printf("All numbers above are corroborating float estimates (not interval proofs; see certify_rays_c99.txt for rigorous enclosures).\n");
    return 0;
}
