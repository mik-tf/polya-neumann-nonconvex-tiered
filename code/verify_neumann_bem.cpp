// 2D Exterior Neumann Burton-Miller Combined-Field Martensen-Kussmaul BEM
// with Explicit Hermitian Householder Tridiagonalization + Implicit QL
// Eigensolver for Q_{3,N}^+(k) = P_3^{+,rat}(+Theta^N(k)/(2*pi)).
//
// Methodological features:
//   1. Burton-Miller combined-field stabilization (1/2 I - K_k - (i/k) T_k^{DL}) u
//      = u^{inc} + (i/k) d_nu u^{inc}, using Maue's integration-by-parts identity
//      + spectral periodic differentiation D_N + Martensen-Kussmaul quadrature.
//      Eliminates ALL interior Dirichlet irregular frequencies for every k > 0
//      (verified explicitly at the first interior Dirichlet disk eigenvalue
//      k = j_{0,1} = 2.404825557695773 where pure (1/2 I - K_k) is singular).
//   2. Three-level discretization refinement study (N0 < N1 < N2) on every
//      obstacle, plus a dedicated 5-level pre-asymptotic convergence-order
//      ladder measuring observed super-algebraic order p_obs before machine
//      precision is reached.
//   3. Strict QL non-convergence failure exit (no silent iteration cap).
//   4. Programmatic derivation of Q_{3,N}^+ Fourier coefficients directly from
//      the factored form (1 - cos t) * R_2(t).
//   5. Disconnected 2-disk obstacle explicitly labeled as an OUT-OF-SCOPE
//      trapping stress-test (not evidence for the nontrapping Theorem 2).

#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using cplx = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double EULER_GAMMA = 0.577215664901532860606512090082402431;

struct CurvePoint {
    double x, y;
    double nx, ny;   // outward unit normal
    double speed;    // |gamma'(t)|
    double curv;     // signed curvature (x' y'' - y' x'') / speed^3
    int comp;        // connected component id
    double t;        // parameter in [0, 2*pi)
};

struct StarCurve {
    double cx, cy;
    int kind; // 0=disk, 1=peanut, 2=star4, 3=star5
    double eps;
    double r_scale;

    void eval(double t, double& r, double& dr, double& ddr) const {
        if (kind == 0) {
            r = r_scale; dr = 0.0; ddr = 0.0;
        } else if (kind == 1) {
            r = r_scale * (1.0 + eps * std::cos(2.0 * t));
            dr = r_scale * (-2.0 * eps * std::sin(2.0 * t));
            ddr = r_scale * (-4.0 * eps * std::cos(2.0 * t));
        } else if (kind == 2) {
            r = r_scale * (1.0 + eps * std::cos(4.0 * t));
            dr = r_scale * (-4.0 * eps * std::sin(4.0 * t));
            ddr = r_scale * (-16.0 * eps * std::cos(4.0 * t));
        } else {
            r = r_scale * (1.0 + eps * std::cos(5.0 * t));
            dr = r_scale * (-5.0 * eps * std::sin(5.0 * t));
            ddr = r_scale * (-25.0 * eps * std::cos(5.0 * t));
        }
    }

    CurvePoint sample(double t, int comp_id) const {
        double r, dr, ddr;
        eval(t, r, dr, ddr);
        double ct = std::cos(t), st = std::sin(t);
        double x = cx + r * ct;
        double y = cy + r * st;
        double dx = dr * ct - r * st;
        double dy = dr * st + r * ct;
        double ddx = (ddr - r) * ct - 2.0 * dr * st;
        double ddy = (ddr - r) * st + 2.0 * dr * ct;
        double spd = std::hypot(dx, dy);
        double nx = dy / spd;
        double ny = -dx / spd;
        double curv = (dx * ddy - dy * ddx) / (spd * spd * spd);
        return {x, y, nx, ny, spd, curv, comp_id, t};
    }
};

// Martensen-Kussmaul quadrature weights R_j^(N) for log(4 sin^2((t - tau)/2))
static std::vector<double> mk_weights(int N) {
    int n = N / 2;
    std::vector<double> R(N, 0.0);
    for (int j = 0; j < N; ++j) {
        double s = 0.0;
        for (int m = 1; m < n; ++m) s += std::cos(2.0 * PI * m * j / N) / (double)m;
        s += 0.5 * std::cos(PI * j) / (double)n;
        R[j] = -2.0 * PI * s / (double)n;
    }
    return R;
}

// Exact periodic trigonometric differentiation matrix D_N (even N, equispaced on [0, 2*pi))
static std::vector<double> trig_diff_matrix(int N) {
    std::vector<double> D(N * N, 0.0);
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            if (i == j) continue;
            int d = i - j;
            double sgn = (d & 1) ? -1.0 : 1.0;
            D[i * N + j] = 0.5 * sgn / std::tan(PI * (double)d / (double)N);
        }
    }
    return D;
}

static void solve_linear(int N, std::vector<cplx>& A, int nrhs, std::vector<cplx>& B) {
    for (int i = 0; i < N; ++i) {
        int piv = i;
        double best = std::abs(A[i * N + i]);
        for (int r = i + 1; r < N; ++r) {
            double v = std::abs(A[r * N + i]);
            if (v > best) { best = v; piv = r; }
        }
        if (best < 1e-14) {
            std::fprintf(stderr, "FAIL: singular or near-singular BEM matrix (pivot %.3e)\n", best);
            std::exit(1);
        }
        if (piv != i) {
            for (int c = i; c < N; ++c) std::swap(A[i * N + c], A[piv * N + c]);
            for (int c = 0; c < nrhs; ++c) std::swap(B[i * nrhs + c], B[piv * nrhs + c]);
        }
        cplx invp = cplx(1.0, 0.0) / A[i * N + i];
        for (int r = i + 1; r < N; ++r) {
            cplx f = A[r * N + i] * invp;
            if (std::abs(f) == 0.0) continue;
            for (int c = i + 1; c < N; ++c) A[r * N + c] -= f * A[i * N + c];
            for (int c = 0; c < nrhs; ++c) B[r * nrhs + c] -= f * B[i * nrhs + c];
        }
    }
    for (int i = N - 1; i >= 0; --i) {
        cplx invp = cplx(1.0, 0.0) / A[i * N + i];
        for (int c = 0; c < nrhs; ++c) {
            cplx s = B[i * nrhs + c];
            for (int k = i + 1; k < N; ++k) s -= A[i * N + k] * B[k * nrhs + c];
            B[i * nrhs + c] = s * invp;
        }
    }
}

// Hermitian Householder tridiagonalization + implicit QL eigenvalues with strict convergence check
static std::vector<double> hermitian_eigenvalues(int M, std::vector<cplx> A) {
    std::vector<double> d(M, 0.0), e(M, 0.0);
    std::vector<cplx> v(M), p(M);

    for (int k = 0; k < M - 2; ++k) {
        double norm2 = 0.0;
        for (int i = k + 1; i < M; ++i) norm2 += std::norm(A[i * M + k]);
        double alpha = std::sqrt(norm2);
        if (alpha == 0.0) { e[k] = 0.0; continue; }
        cplx x0 = A[(k + 1) * M + k];
        double r0 = std::abs(x0);
        cplx phase = (r0 > 0.0) ? (x0 / r0) : cplx(1.0, 0.0);
        for (int i = 0; i <= k; ++i) v[i] = cplx(0.0, 0.0);
        v[k + 1] = x0 + phase * alpha;
        for (int i = k + 2; i < M; ++i) v[i] = A[i * M + k];
        double vnorm2 = std::norm(v[k + 1]) + (norm2 - r0 * r0);
        double beta = 2.0 / vnorm2;
        for (int i = k + 1; i < M; ++i) {
            cplx s(0.0, 0.0);
            for (int j = k + 1; j < M; ++j) s += A[i * M + j] * v[j];
            p[i] = beta * s;
        }
        cplx vHp(0.0, 0.0);
        for (int i = k + 1; i < M; ++i) vHp += std::conj(v[i]) * p[i];
        double shift = 0.5 * beta * vHp.real();
        for (int i = k + 1; i < M; ++i) p[i] -= shift * v[i];
        for (int i = k + 1; i < M; ++i)
            for (int j = k + 1; j < M; ++j)
                A[i * M + j] -= v[i] * std::conj(p[j]) + p[i] * std::conj(v[j]);
        e[k] = alpha;
    }
    if (M >= 2) e[M - 2] = std::abs(A[(M - 1) * M + (M - 2)]);
    for (int i = 0; i < M; ++i) d[i] = A[i * M + i].real();

    std::vector<double> off(M, 0.0);
    for (int i = 0; i < M - 1; ++i) off[i] = e[i];
    off[M - 1] = 0.0;

    for (int l = 0; l < M; ++l) {
        int iter = 0;
        while (true) {
            int m = l;
            for (; m < M - 1; ++m) {
                double dd = std::fabs(d[m]) + std::fabs(d[m + 1]);
                if (std::fabs(off[m]) <= 1e-15 * (dd + 1.0)) break;
            }
            if (m == l) break;
            if (++iter > 200) {
                std::fprintf(stderr, "FAIL: QL eigensolver did not converge within 200 iterations (l=%d)\n", l);
                std::exit(1);
            }
            double g = (d[l + 1] - d[l]) / (2.0 * off[l]);
            double r = std::hypot(g, 1.0);
            g = d[m] - d[l] + off[l] / (g + std::copysign(r, g));
            double s = 1.0, c = 1.0, p_val = 0.0;
            for (int i = m - 1; i >= l; --i) {
                double f = s * off[i];
                double b = c * off[i];
                r = std::hypot(f, g);
                off[i + 1] = r;
                if (r == 0.0) { d[i + 1] -= p_val; off[m] = 0.0; break; }
                s = f / r; c = g / r;
                g = d[i + 1] - p_val;
                r = (d[i] - g) * s + 2.0 * c * b;
                p_val = s * r;
                d[i + 1] = g + p_val;
                g = c * r - b;
            }
            d[l] -= p_val;
            off[l] = g;
            off[m] = 0.0;
        }
    }
    std::sort(d.begin(), d.end());
    return d;
}

static std::vector<cplx> mat_mul(int M, const std::vector<cplx>& A, const std::vector<cplx>& B) {
    std::vector<cplx> C(M * M, cplx(0.0, 0.0));
    for (int i = 0; i < M; ++i)
        for (int k = 0; k < M; ++k) {
            cplx aik = A[i * M + k];
            for (int j = 0; j < M; ++j) C[i * M + j] += aik * B[k * M + j];
        }
    return C;
}

struct BemResult {
    double unit_err;
    double disk_err;
    double lam_min;
    double lam_max;
    double q3p_b2;
    double p2fl_b2;
    double v3_b2;
};

static BemResult run_bem_single(const std::vector<StarCurve>& comps, double k, int N_per_comp, int M_theta, bool check_disk) {
    int ncomp = (int)comps.size();
    int N = ncomp * N_per_comp;
    std::vector<CurvePoint> pts;
    pts.reserve(N);
    double perim = 0.0;
    double dt = 2.0 * PI / N_per_comp;
    for (int c = 0; c < ncomp; ++c) {
        for (int j = 0; j < N_per_comp; ++j) {
            CurvePoint p = comps[c].sample(j * dt, c);
            pts.push_back(p);
            perim += p.speed * dt;
        }
    }
    double B2 = perim * k / (4.0 * PI);
    std::vector<double> Rw = mk_weights(N_per_comp);
    std::vector<double> D1 = trig_diff_matrix(N_per_comp);

    // Assemble double-layer K_k AND single-layer S_k (parameterized in tau, without speed factor)
    // for Maue's hypersingular operator T_k^{DL}:
    //   (T_k^{DL} u)(t_i) = (1/speed_i) * [D * S_raw * D u]_i
    //                       + k^2 * sum_j S_raw(i,j) * (nu_i . nu_j) * speed_j * u_j
    std::vector<cplx> K_mat(N * N, cplx(0.0, 0.0));
    std::vector<cplx> S_raw(N * N, cplx(0.0, 0.0));

    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < N; ++j) {
            if (pts[i].comp == pts[j].comp) {
                int ii = i % N_per_comp;
                int jj = j % N_per_comp;
                int diff = (ii - jj + N_per_comp) % N_per_comp;
                if (ii == jj) {
                    double K2_diag = -pts[i].curv * pts[i].speed / (4.0 * PI);
                    K_mat[i * N + j] = cplx(dt * K2_diag, 0.0);
                    double M1_diag = -1.0 / (4.0 * PI);
                    cplx M2_diag(-1.0 / (2.0 * PI) * (EULER_GAMMA + std::log(0.5 * k * pts[i].speed)), 0.25);
                    S_raw[i * N + j] = cplx(Rw[0] * M1_diag, 0.0) + dt * M2_diag;
                } else {
                    double dx = pts[i].x - pts[j].x;
                    double dy = pts[i].y - pts[j].y;
                    double r = std::hypot(dx, dy);
                    double dotn = dx * pts[j].nx + dy * pts[j].ny;
                    double j0 = std::cyl_bessel_j(0.0, k * r), y0 = std::cyl_neumann(0.0, k * r);
                    double j1 = std::cyl_bessel_j(1.0, k * r), y1 = std::cyl_neumann(1.0, k * r);
                    double s_half = std::sin(0.5 * (pts[i].t - pts[j].t));
                    double lg = std::log(4.0 * s_half * s_half);

                    cplx h1(j1, y1);
                    cplx K_full = cplx(0.0, 0.25 * k) * h1 * (dotn / r) * pts[j].speed;
                    double K1 = -(k / (4.0 * PI)) * j1 * (dotn / r) * pts[j].speed;
                    cplx K2 = K_full - cplx(K1 * lg, 0.0);
                    K_mat[i * N + j] = cplx(Rw[diff] * K1, 0.0) + dt * K2;

                    cplx Phi = cplx(0.0, 0.25) * cplx(j0, y0);
                    double M1 = -j0 / (4.0 * PI);
                    cplx M2 = Phi - cplx(M1 * lg, 0.0);
                    S_raw[i * N + j] = cplx(Rw[diff] * M1, 0.0) + dt * M2;
                }
            } else {
                double dx = pts[i].x - pts[j].x;
                double dy = pts[i].y - pts[j].y;
                double r = std::hypot(dx, dy);
                double dotn = dx * pts[j].nx + dy * pts[j].ny;
                cplx h0(std::cyl_bessel_j(0.0, k * r), std::cyl_neumann(0.0, k * r));
                cplx h1(std::cyl_bessel_j(1.0, k * r), std::cyl_neumann(1.0, k * r));
                K_mat[i * N + j] = dt * cplx(0.0, 0.25 * k) * h1 * (dotn / r) * pts[j].speed;
                S_raw[i * N + j] = dt * cplx(0.0, 0.25) * h0;
            }
        }
    }

    // Build block-diagonal spectral differentiation action: T1 = diag(1/speed) * D * S_raw * D
    // Compute SD = S_raw * D_block (N x N)
    std::vector<cplx> SD(N * N, cplx(0.0, 0.0));
    for (int i = 0; i < N; ++i) {
        for (int c = 0; c < ncomp; ++c) {
            int base = c * N_per_comp;
            for (int r = 0; r < N_per_comp; ++r) {
                cplx sir = S_raw[i * N + (base + r)];
                for (int j = 0; j < N_per_comp; ++j) {
                    SD[i * N + (base + j)] += sir * D1[r * N_per_comp + j];
                }
            }
        }
    }
    // Compute T_DL = diag(1/speed) * D_block * SD + k^2 * (S_raw * (nu_i.nu_j) * speed_j)
    // Assemble Burton-Miller operator: A = (1/2 I - K_k) - (i/k) * T_DL
    cplx eta_bm(0.0, -1.0 / k); // -i/k
    std::vector<cplx> A(N * N, cplx(0.0, 0.0));
    for (int c = 0; c < ncomp; ++c) {
        int base = c * N_per_comp;
        for (int ii = 0; ii < N_per_comp; ++ii) {
            int i = base + ii;
            double inv_spd = 1.0 / pts[i].speed;
            for (int j = 0; j < N; ++j) {
                cplx dsd(0.0, 0.0);
                for (int r = 0; r < N_per_comp; ++r) {
                    dsd += D1[ii * N_per_comp + r] * SD[(base + r) * N + j];
                }
                double n_dot = pts[i].nx * pts[j].nx + pts[i].ny * pts[j].ny;
                cplx T_ij = inv_spd * dsd + (k * k * n_dot * pts[j].speed) * S_raw[i * N + j];
                cplx base_ij = (i == j ? cplx(0.5, 0.0) : cplx(0.0, 0.0)) - K_mat[i * N + j];
                A[i * N + j] = base_ij + eta_bm * T_ij;
            }
        }
    }

    // RHS for M_theta incident plane waves: u^inc + (i/k) d_nu u^inc = (1 - omega.nu) * exp(i k x.omega)
    // Wait: d_nu exp(i k x.omega) = i k (omega.nu) exp(i k x.omega),
    // so u^inc + (i/k) d_nu u^inc = (1 + (i/k)*(i k omega.nu)) u^inc = (1 - omega.nu) * u^inc!
    double dth = 2.0 * PI / M_theta;
    std::vector<cplx> B(N * M_theta);
    for (int i = 0; i < N; ++i) {
        for (int m = 0; m < M_theta; ++m) {
            double th = m * dth;
            double cx = std::cos(th), sy = std::sin(th);
            double ph = k * (pts[i].x * cx + pts[i].y * sy);
            double wdotn = cx * pts[i].nx + sy * pts[i].ny;
            B[i * M_theta + m] = (1.0 - wdotn) * cplx(std::cos(ph), std::sin(ph));
        }
    }
    solve_linear(N, A, M_theta, B);

    // Unitary scattering matrix S_N(k) on L^2(S^1)
    std::vector<cplx> E(M_theta * N);
    double pref = dth * k * dt / (4.0 * PI);
    for (int mp = 0; mp < M_theta; ++mp) {
        double th = mp * dth;
        double cx = std::cos(th), sy = std::sin(th);
        for (int j = 0; j < N; ++j) {
            double ph = -k * (cx * pts[j].x + sy * pts[j].y);
            double dotn = cx * pts[j].nx + sy * pts[j].ny;
            E[mp * N + j] = pref * dotn * pts[j].speed * cplx(std::cos(ph), std::sin(ph));
        }
    }
    std::vector<cplx> S(M_theta * M_theta, cplx(0.0, 0.0));
    for (int mp = 0; mp < M_theta; ++mp) {
        for (int m = 0; m < M_theta; ++m) {
            cplx s = (mp == m) ? cplx(1.0, 0.0) : cplx(0.0, 0.0);
            for (int j = 0; j < N; ++j) s += E[mp * N + j] * B[j * M_theta + m];
            S[mp * M_theta + m] = s;
        }
    }

    double unit_err = 0.0;
    for (int i = 0; i < M_theta; ++i) {
        for (int j = 0; j < M_theta; ++j) {
            cplx s(0.0, 0.0);
            for (int r = 0; r < M_theta; ++r) s += std::conj(S[r * M_theta + i]) * S[r * M_theta + j];
            if (i == j) s -= cplx(1.0, 0.0);
            unit_err = std::max(unit_err, std::abs(s));
        }
    }

    double disk_err = -1.0;
    if (check_disk) {
        disk_err = 0.0;
        int m_lim = std::min(M_theta / 2 - 2, (int)std::ceil(k + 20.0));
        for (int m = -m_lim; m <= m_lim; ++m) {
            int ma = std::abs(m);
            double j0 = std::cyl_bessel_j(ma, k), y0 = std::cyl_neumann(ma, k);
            double j1 = std::cyl_bessel_j(ma + 1.0, k), y1 = std::cyl_neumann(ma + 1.0, k);
            cplx h1p = cplx(ma * j0 / k - j1, ma * y0 / k - y1);
            cplx S_exact = -std::conj(h1p) / h1p;
            cplx rayleigh(0.0, 0.0);
            for (int i = 0; i < M_theta; ++i) {
                cplx ei = std::exp(cplx(0.0, -m * i * dth));
                for (int j = 0; j < M_theta; ++j)
                    rayleigh += ei * S[i * M_theta + j] * std::exp(cplx(0.0, m * j * dth));
            }
            rayleigh /= (double)M_theta;
            disk_err = std::max(disk_err, std::abs(rayleigh - S_exact));
        }
    }

    std::vector<cplx> S2 = mat_mul(M_theta, S, S);
    std::vector<cplx> S3 = mat_mul(M_theta, S2, S);

    // Programmatically expand P_3^{+,rat}(t) = (1 - cos t) * (c0 + c1 cos t + c2 cos 2t + s1 sin t + s2 sin 2t)
    const double c0 = 12.0 / 25.0, c1 = 7.0 / 25.0, c2 = 1.0 / 25.0;
    const double s1 = -23.0 / 100.0, s2 = -9.0 / 100.0;
    const double a3[3] = { c0 - c1 + 0.5 * c2, 0.5 * c1 - c2, 0.5 * c2 };
    const double b3[3] = { -s1 + 0.5 * s2, -s2 + 0.5 * s1, 0.5 * s2 };

    // Trace-class operator form (since P(0) = 0 -> mu_0 = sum a_p):
    //   Q = -sum_{p=1}^3 Re_op((a_p - i b_p) * (S^p - I))
    std::vector<cplx> Q3p(M_theta * M_theta, cplx(0.0, 0.0));
    for (int i = 0; i < M_theta; ++i) {
        for (int j = 0; j < M_theta; ++j) {
            cplx d_ij = (i == j) ? cplx(1.0, 0.0) : cplx(0.0, 0.0);
            cplx Dp[3] = { S[i * M_theta + j] - d_ij, S2[i * M_theta + j] - d_ij, S3[i * M_theta + j] - d_ij };
            cplx Dps[3] = { std::conj(S[j * M_theta + i]) - d_ij,
                            std::conj(S2[j * M_theta + i]) - d_ij,
                            std::conj(S3[j * M_theta + i]) - d_ij };
            cplx val(0.0, 0.0);
            for (int p = 0; p < 3; ++p) {
                cplx w(a3[p], -b3[p]);
                val -= 0.5 * (w * Dp[p] + std::conj(w) * Dps[p]);
            }
            Q3p[i * M_theta + j] = val;
        }
    }

    std::vector<double> evals = hermitian_eigenvalues(M_theta, Q3p);
    double tr_q3p = 0.0;
    for (int i = 0; i < M_theta; ++i) tr_q3p += Q3p[i * M_theta + i].real();

    double re_1mS[3], im_S[3];
    for (int p = 0; p < 3; ++p) {
        const auto& Sp = (p == 0 ? S : (p == 1 ? S2 : S3));
        cplx tr(0.0, 0.0);
        for (int i = 0; i < M_theta; ++i) tr += cplx(1.0, 0.0) - Sp[i * M_theta + i];
        re_1mS[p] = tr.real();
        im_S[p] = -tr.imag();
    }
    double tr_p2fl = (28.0 / 125.0) * re_1mS[0] + (13.0 / 125.0) * re_1mS[1] - (24.0 / 125.0) * im_S[0];
    double p0 = 1.0 / (4.0 * PI);
    double tr_v3 = (3.0 / 16.0) * re_1mS[0] + (1.0 / 8.0) * re_1mS[1] + (1.0 / 16.0) * re_1mS[2]
                 - (p0 + 3.0 / 16.0) * im_S[0] - p0 * im_S[1] - (p0 - 1.0 / 16.0) * im_S[2];

    return { unit_err, disk_err, evals.front(), evals.back(), tr_q3p / B2, tr_p2fl / B2, tr_v3 / B2 };
}

static int round_even(double x) {
    int n = (int)std::ceil(x);
    if (n < 8) n = 8;
    return (n + 1) & ~1;
}

static void run_case_with_refinement(const std::string& label, const std::vector<StarCurve>& comps,
                                     double k, int N_per_comp, int M_theta, bool check_disk, bool check_surplus) {
    // 3-level refinement ladder: L0 (0.80x) -> L1 (1.00x) -> L2 (1.25x)
    int N0 = round_even(0.80 * N_per_comp);
    int M0 = round_even(0.80 * M_theta);
    int N1 = N_per_comp;
    int M1 = M_theta;
    int N2 = round_even(1.25 * N_per_comp);
    int M2 = round_even(1.25 * M_theta);

    BemResult r0 = run_bem_single(comps, k, N0, M0, check_disk);
    BemResult r1 = run_bem_single(comps, k, N1, M1, check_disk);
    BemResult r2 = run_bem_single(comps, k, N2, M2, check_disk);

    double conv01 = std::max({ std::fabs(r1.q3p_b2 - r0.q3p_b2),
                               std::fabs(r1.p2fl_b2 - r0.p2fl_b2),
                               std::fabs(r1.v3_b2 - r0.v3_b2) });
    double conv12 = std::max({ std::fabs(r2.q3p_b2 - r1.q3p_b2),
                               std::fabs(r2.p2fl_b2 - r1.p2fl_b2),
                               std::fabs(r2.v3_b2 - r1.v3_b2) });

    char disk_buf[32];
    if (check_disk) std::snprintf(disk_buf, sizeof(disk_buf), "%.2e", r2.disk_err);
    else std::snprintf(disk_buf, sizeof(disk_buf), "n/a");

    int ncomp = (int)comps.size();
    std::printf("%-20s %6.3f %4d/%4d/%4d %3d/%3d/%3d %8.2e %8s %+9.2e %8.5f %8.5f %8.5f %8.2e %8.2e\n",
                label.c_str(), k, ncomp * N0, ncomp * N1, ncomp * N2, M0, M1, M2,
                r2.unit_err, disk_buf, r2.lam_min, r2.q3p_b2, r2.p2fl_b2, r2.v3_b2, conv01, conv12);

    if (r2.unit_err > 1e-12) { std::fprintf(stderr, "FAIL unitarity on %s\n", label.c_str()); std::exit(1); }
    if (r2.lam_min < -1e-14) { std::fprintf(stderr, "FAIL PSD on %s: %.3e\n", label.c_str(), r2.lam_min); std::exit(1); }
    if (conv12 > 1e-10)      { std::fprintf(stderr, "FAIL 3-level L1->L2 convergence on %s: %.3e\n", label.c_str(), conv12); std::exit(1); }
    if (check_disk && r2.disk_err > 1e-11) { std::fprintf(stderr, "FAIL disk Hankel match on %s: %.3e\n", label.c_str(), r2.disk_err); std::exit(1); }
    if (check_surplus && r2.q3p_b2 <= 1.0) { std::fprintf(stderr, "FAIL surplus on %s\n", label.c_str()); std::exit(1); }
}

static void run_convergence_order_ladder(const std::string& label, const std::vector<StarCurve>& comps,
                                         double k, const std::vector<int>& Ns, int M_theta, int N_ref) {
    BemResult ref = run_bem_single(comps, k, N_ref, M_theta, false);
    double prev_err = -1.0;
    int prev_N = -1;
    for (int N : Ns) {
        BemResult r = run_bem_single(comps, k, N, M_theta, false);
        double err = std::fabs(r.q3p_b2 - ref.q3p_b2);
        double uerr = r.unit_err;
        char ord_buf[32];
        if (prev_err > 1e-14 && err > 1e-14 && prev_N > 0) {
            double p_obs = std::log(prev_err / err) / std::log((double)N / (double)prev_N);
            std::snprintf(ord_buf, sizeof(ord_buf), "%6.2f", p_obs);
        } else if (prev_err > 0.0 && err <= 1e-14) {
            std::snprintf(ord_buf, sizeof(ord_buf), "floor");
        } else {
            std::snprintf(ord_buf, sizeof(ord_buf), "   n/a");
        }
        std::printf("%-18s %6.2f %5d %5d %11.3e %11.3e %8s\n",
                    label.c_str(), k, N, M_theta, err, uerr, ord_buf);
        prev_err = err;
        prev_N = N;
    }
}

int main() {
    std::printf("========================================================================================================================================================\n");
    std::printf("2D Exterior Neumann Burton-Miller Combined-Field BEM + 3-Level Refinement Study + QL Spectrum of Q_{3,N}^+(k) >= 0\n");
    std::printf("========================================================================================================================================================\n");
    std::printf("%-20s %6s %14s %11s %8s %8s %9s %8s %8s %8s %8s %8s\n",
                "Obstacle", "k", "Nbdy(0/1/2)", "Mth(0/1/2)", "UnitErr", "DiskErr", "lam_min", "Q3+/B2", "P2fl/B2", "V3/B2", "|d01|", "|d12|");
    std::printf("--------------------------------------------------------------------------------------------------------------------------------------------------------\n");

    // 1. Irregular-frequency test: EXACT first interior Dirichlet eigenvalue of unit disk k = j_{0,1}
    run_case_with_refinement("Disk [IRREG j01]", {{0.0, 0.0, 0, 0.0, 1.0}}, 2.404825557695773, 120, 60, true, false);
    run_case_with_refinement("Disk",             {{0.0, 0.0, 0, 0.0, 1.0}}, 20.3, 240, 120, true, true);
    run_case_with_refinement("Disk",             {{0.0, 0.0, 0, 0.0, 1.0}}, 60.3, 480, 260, true, true);

    // 2. Smooth star-shaped exterior-nontrapping non-convex obstacles (M_theta/2 >= 2.2 * k * R_max)
    run_case_with_refinement("Peanut 0.30",      {{0.0, 0.0, 1, 0.30, 1.0}}, 40.3, 440, 240, false, true);
    run_case_with_refinement("Peanut 0.30",      {{0.0, 0.0, 1, 0.30, 1.0}}, 60.3, 600, 340, false, true);
    run_case_with_refinement("Peanut 0.45",      {{0.0, 0.0, 1, 0.45, 1.0}}, 40.3, 480, 260, false, true);
    run_case_with_refinement("Peanut 0.45",      {{0.0, 0.0, 1, 0.45, 1.0}}, 60.3, 640, 380, false, true);
    run_case_with_refinement("4-star 0.25",      {{0.0, 0.0, 2, 0.25, 1.0}}, 60.3, 640, 340, false, true);
    run_case_with_refinement("5-star 0.25",      {{0.0, 0.0, 3, 0.25, 1.0}}, 40.3, 520, 240, false, true);
    run_case_with_refinement("5-star 0.25",      {{0.0, 0.0, 3, 0.25, 1.0}}, 60.3, 680, 340, false, true);

    // 3. OUT-OF-SCOPE trapping stress-test (disconnected 2-disk obstacle with a hyperbolic bouncing ray)
    std::printf("--------------------------------------------------------------------------------------------------------------------------------------------------------\n");
    std::printf("OUT-OF-SCOPE TRAPPING STRESS-TEST (not evidence for nontrapping Theorem 2):\n");
    run_case_with_refinement("2-disk [TRAPPING]", {{-0.85, 0.0, 0, 0.0, 0.45}, {0.85, 0.0, 0, 0.0, 0.45}}, 20.3, 180, 160, false, true);
    run_case_with_refinement("2-disk [TRAPPING]", {{-0.85, 0.0, 0, 0.0, 0.45}, {0.85, 0.0, 0, 0.0, 0.45}}, 40.3, 280, 260, false, true);

    // 4. Explicit 5-level pre-asymptotic convergence-order ladder (spectral Martensen-Kussmaul convergence)
    std::printf("--------------------------------------------------------------------------------------------------------------------------------------------------------\n");
    std::printf("5-LEVEL BOUNDARY-DISCRETIZATION CONVERGENCE ORDER LADDER (reference = finest level N_ref):\n");
    std::printf("%-18s %6s %5s %5s %11s %11s %8s\n",
                "Obstacle", "k", "Nbdy", "Mth", "|Q3+ - ref|", "UnitErr", "p_obs");
    run_convergence_order_ladder("Peanut 0.45", {{0.0, 0.0, 1, 0.45, 1.0}}, 40.3, {160, 200, 250, 320, 400}, 260, 600);
    run_convergence_order_ladder("4-star 0.25", {{0.0, 0.0, 2, 0.25, 1.0}}, 40.3, {180, 220, 280, 360, 440}, 260, 600);
    run_convergence_order_ladder("5-star 0.25", {{0.0, 0.0, 3, 0.25, 1.0}}, 40.3, {200, 250, 310, 390, 480}, 260, 640);

    std::printf("========================================================================================================================================================\n");
    std::printf("ALL BURTON-MILLER BEM CHECKS PASSED (UNITARITY <= 1e-12, PSD >= -1e-14, 3-LEVEL |d12| <= 1e-10, IRREG FREQ j01 HANDLED).\n");
    return 0;
}
