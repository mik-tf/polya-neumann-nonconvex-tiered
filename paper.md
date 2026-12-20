---
title: "Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants"
description: "Unconditional asymptotic Neumann Pólya bounds in all dimensions d >= 2 for smooth large-shadow non-convex exterior-nontrapping domains with single-bounce ratio rho^(1) > 319/384, smooth weakly convex domains, and non-circular small-hole multiply-connected smooth domains, backed by zero-libm ISO C99 interval certificates and a standalone Lean 4 algebraic formalization."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Asymptotic Neumann Pólya via mirror duality"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** For a bounded open $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with Neumann counting function $N_N(\Omega, k^2) := \#\{j \ge 0 : \mu_j(\Omega) \le k^2\}$, Ivrii's open periodic-billiard conjecture [Ivr80, SV97] gives $N_N = W_d + B_d + o(k^{d-1})$. Without periodic-billiard hypotheses, we prove asymptotic surpluses $N_N \ge W_d + c(\Omega) B_d + o(k^{d-1})$ with explicit $c(\Omega) > 0$ (non-effective $k \ge K_0(\Omega)$) across two open regimes, noting that simply connected planar domains ($d = 2$) are settled for all eigenvalues by Tang and Wang [TW26b] ([TW26a] for Dirichlet). First, for smooth large-shadow non-convex exterior-nontrapping domains in all $d \ge 2$ (new in $d \ge 3$), mirror $\delta'$-interaction duality (Theorem 1), higher-order reflected Ralston beams (Theorem 2), the degree-2 minorant $P_2^{\mathrm{fl,rat}}$ (exact floor $\ge -18/625$), and the exact symplectic reduction $\rho^{(1)} - \rho^{(2)} \le \rho - \rho^{(1)} \le 1 - \rho^{(1)}$ prove with zero periodic-orbit theorems that $\rho^{(1)}(\Omega) > 319/384 \approx 0.83073$ implies $c(\Omega) \ge 4((288/625)\rho^{(1)} - 83/625) - 1 > 0$. This yields an analytic hull-contact criterion $\alpha_{\mathrm{conv}}(\Omega) > 319/384$ and zero-libm ISO C99 interval certificates (zero FMA, byte-identical unoptimized/optimized builds) for 3D peanut $\varepsilon = 0.85$ ($12.3:1$ pinch, $4L_2 \ge 1.0798$) and 3D star $P_4$ $\varepsilon = 0.45$ ($4L_2 \ge 1.1035$). Second, on smooth weakly convex domains in $d \ge 2$, exact conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ transfers [Vor94, GK12] to give $c_d = 39/125, 1/3$ (zero periodic orbits), $9/25$ ($P_3^{+,\mathrm{rat}} \ge 0$), $1/2$ ($d \ge 2$), and $3/5$ ($d = 2$). Variational Neumann bracketing then proves strict asymptotic Neumann Pólya for non-circular multiply-connected smooth domains $\Omega_{\mathrm{out}} \setminus \bigcup_i \overline{H_i}$ whenever $\sum_i |\partial H_i| < c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$ (all $d \ge 2$). The finite rational and ordered-field algebraic core is machine-checked in standalone Lean 4 (74 theorems, kernel check passed), with all analytic PDE, microlocal, calculus, and billiard steps proved here as explicit hypotheses.

**Keywords.** Pólya's conjecture; Neumann Laplacian; Weyl asymptotics; non-convex domains; multiply-connected domains; exterior scattering; Lean 4.

*Version 1.0.1, 2026-12-20. DOI: [doi:10.5281/zenodo.25454864](https://doi.org/10.5281/zenodo.25454864). This work is licensed under CC BY 4.0.*

# Introduction and Scope {#sec.intro}

Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with smooth ($C^\infty$) boundary $\partial\Omega$, interior volume $|\Omega| := \mathrm{Vol}_d(\Omega)$, and $(d - 1)$-dimensional Hausdorff boundary measure $|\partial\Omega| := \mathcal{H}^{d-1}(\partial\Omega)$. Denote the eigenvalues of the Neumann Laplacian $-\Delta_\Omega^N$ on $L^2(\Omega)$ (counted with multiplicity, including the zero eigenvalue $\mu_0 = 0$) by
$$0 = \mu_0(\Omega) \le \mu_1(\Omega) \le \mu_2(\Omega) \le \cdots \to +\infty, \qquad N_N(\Omega, \lambda) := \#\{j \ge 0 : \mu_j(\Omega) \le \lambda\},$$
so that for a connected domain $\Omega$, $N_N(\Omega, \lambda) = 1$ for $0 \le \lambda < \mu_1(\Omega)$. Let $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ denote the volume of the unit ball $\mathbb{B}^n \subset \mathbb{R}^n$, and define the Weyl volume and boundary terms
$$W_d(\Omega, k^2) := \frac{\omega_d\,|\Omega|}{(2\pi)^d}\,k^d, \qquad B_d(\Omega, k^2) := \frac{\omega_{d-1}\,|\partial\Omega|}{4(2\pi)^{d-1}}\,k^{d-1}.$$
Pólya's conjecture [Pol54] for the Neumann Laplacian asserts that $N_N(\Omega, k^2) \ge W_d(\Omega, k^2)$ for every $k > 0$. Whenever the periodic billiard trajectories in $\Omega$ form a set of Liouville measure zero, the Ivrii-Safarov-Vassiliev two-term Weyl theorem [Ivr80, SV97] gives
$$N_N(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1}),$$
establishing a full boundary surplus coefficient $c = 1$. However, Ivrii's periodic-billiard measure-zero hypothesis remains open for general smooth convex domains in $\mathbb{R}^2$ (periods $p \ge 5$) and in $\mathbb{R}^d$ for $d \ge 3$ (periods $p \ge 4$), and is completely open for general smooth non-convex domains. The objective of this paper is to trade conditional $c = 1$ for an explicit unconditional asymptotic boundary surplus $c(\Omega) > 0$ via exterior Neumann scattering and tiered-harmonic minorants.

## Prior Literature and Scope Boundaries {#sec.prior-art}

No earlier proof or formalization establishes asymptotic Neumann Pólya bounds via mirror $\delta'$-interaction duality and tiered-harmonic minorants for higher-dimensional large-shadow non-convex exterior-nontrapping domains or general non-circular small-hole multiply-connected domains. Recent results in the Pólya literature situate the exact scope of our theorems:

1. **Simply connected planar domains are resolved for all eigenvalues:** Q. Tang and Z. Wang prove strict all-frequency Dirichlet Pólya for all simply connected bounded planar domains [TW26a] and strict all-frequency Neumann Pólya $|\Omega|\mu_j(\Omega) < 4\pi j$ for all simply connected bounded planar Lipschitz domains [TW26b]. Accordingly, none of the two-dimensional simply connected examples in Section 6 (2D peanuts, Cassini oval, 4-star, 5-star) are claimed as new Pólya theorems for either Neumann or Dirichlet eigenvalues; they serve strictly to illustrate the exterior-scattering tier formulas in low dimension and to validate the 2D boundary-element implementation.
2. **Separable balls, annuli, and spherical shells:** N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher prove all-eigenvalue Pólya bounds for balls and sectors [FLPS23] and higher-dimensional Neumann balls [FLPS26], while G. Dai and Y. Sun [DS26] treat concentric planar Neumann annuli and Y. Li [Li26] treats concentric Neumann spherical shells. R. L. Frank and S. Larson [FL24] obtain semiclassical Riesz-mean inequalities ($\gamma < 1$) on convex domains. None of these methods covers non-separable $d \ge 3$ non-convex exterior-nontrapping domains or general non-circular multiply-connected smooth domains.
3. **Unrefereed convex-body Neumann preprints:** P. Wu and Q. Peng [WP26d] post an unrefereed Zenodo preprint claiming an asymptotic $+B_d/2$ Neumann boundary surplus on bounded open convex bodies in all $d \ge 2$ via an interior commutator method. Our convex-domain constant $c_d = \frac{1}{2}$ in Theorem 4(3) (using Vaaler's $P_3^{\mathrm{V}}$ and Vorobets [Vor94]) matches that $+B_d/2$ coefficient by an independent exterior-scattering mechanism, and our main theorems extend to smooth non-convex exterior-nontrapping domains in all $d \ge 3$ and to non-circular multiply-connected domains in all $d \ge 2$ where [WP26d] does not apply.
4. **Companion Dirichlet exterior-scattering papers:** Earlier companion work established asymptotic Dirichlet Pólya bounds without Ivrii for strictly convex bodies in all $d \ge 2$ [Per26e] and for smooth weakly convex and large-shadow non-convex exterior-nontrapping domains in all $d \ge 2$ [Per26f] (the latter providing the Dirichlet inside-outside duality imported in Corollary 1). The degree-2 single-tier bounds of [Per26f] required $\rho^{(2)} > \frac{100}{119}$ or $\rho^{(2)} > \frac{27}{34}$. Here we establish the mirror Neumann duality in full (Theorem 1), develop higher-order reflected Ralston Gaussian beams and the tiered-harmonic unitarity mechanism (Theorems 2 and 3), derive the exact symplectic single-bounce reduction $\rho^{(1)} > \frac{319}{384}$ with zero periodic-orbit theorems (Lemma 5), and prove the multiply-connected bracketing theorem (Theorem 5).

Four explicit scope boundaries govern every statement below. First, all spectral inequalities proved in this paper are asymptotic ($k \ge K_0(\Omega)$, non-effective) with remainder $o(k^{d-1})$; no all-$k$ inequality and no effective formula for $K_0(\Omega)$ are claimed. Second, on general non-convex exterior-nontrapping domains, every unconditional theorem in this paper stays at degree $N = 2$ (requiring zero periodic-orbit theorems); degree $N = 3$ bounds on general non-convex domains ($P_3^{+,\mathrm{rat}}$ and Vaaler $P_3^{\mathrm{V}}$) are stated conditional on the hypothesis $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$, since [Vor94] and [GK12] apply to interior billiards and transfer unconditionally only on smooth convex domains via the global conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$. Third, rigorous directed-rounding interval certificates (implemented in the ISO C 1999 standard, hereafter ISO C99, in Section 6.4) are kept strictly separate from non-certified corroborating floating-point and Monte Carlo estimates (Section 6.5). Fourth, the disconnected two-disk boundary-element run in Section 6.3 is a trapping configuration outside Theorem 2 and is labeled separately as an out-of-scope numerical stress test.

# Mirror Neumann Inside-Outside Duality {#sec.thm1}

Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded open $C^\infty$ domain with connected exterior $\Omega^c := \mathbb{R}^d \setminus \overline{\Omega}$ and outward unit normal $\nu$ on $\partial\Omega$ (pointing from $\Omega$ into $\Omega^c$). Throughout this paper we use the $L^2$ inner product $\langle u, v \rangle_{L^2} := \int \overline{u}\, v$, antilinear in the first slot and linear in the second. Denote by $H_0 := -\Delta$ the free Laplacian on $L^2(\mathbb{R}^d)$ with domain $H^2(\mathbb{R}^d)$ and quadratic form $q_0(u) = \int_{\mathbb{R}^d} |\nabla u|^2\,dx$ on $H^1(\mathbb{R}^d)$, and by $H^N := H_{\mathrm{int}}^N \oplus H_{\mathrm{ext}}^N$ the decoupled Neumann Laplacian on $L^2(\Omega) \oplus L^2(\Omega^c)$ with quadratic form $q^N(u) = \int_\Omega |\nabla u|^2\,dx + \int_{\Omega^c} |\nabla u|^2\,dx$ on $\mathcal{D} := H^1(\Omega) \oplus H^1(\Omega^c)$. Because $H^1(\mathbb{R}^d) = \{u \in \mathcal{D} : u_+ = u_- \text{ on } \partial\Omega\} \subset \mathcal{D}$, the decoupled Neumann operator satisfies the reverse quadratic-form inequality relative to Dirichlet:
$$H_{\mathrm{int}}^N \oplus H_{\mathrm{ext}}^N \;\le\; H_0 \;\le\; H_{\mathrm{int}}^D \oplus H_{\mathrm{ext}}^D.$$

For any Hilbert space $\mathcal{H}$ and $p \in [1, \infty)$, let $\mathfrak{S}_p(\mathcal{H})$ denote the Schatten-von Neumann ideal of compact operators with $p$-summable singular values (so $\mathfrak{S}_1$ is the trace class and $\mathfrak{S}_2$ is the Hilbert-Schmidt class). Let $S_N(k) : L^2(S^{d-1}) \to L^2(S^{d-1})$ be the unitary exterior Neumann scattering matrix at wavenumber $k > 0$, satisfying $S_N(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ with eigenvalues $e^{i\theta_j^N(k)}$ ($\theta_j^N(k) \in \mathbb{R}$). Write $s_{\mathrm{ext}}^N(\Omega, k^2) := \xi(k^2; H_{\mathrm{ext}}^N, H_0)$ for the exterior Neumann spectral shift function normalized to vanish for $\lambda < 0$, satisfying the Birman-Krein identity $\det S_N(k) = e^{-2\pi i s_{\mathrm{ext}}^N(\Omega, k^2)}$.

```{=latex}
\begin{theorem}[Mirror Neumann Inside-Outside Duality and Exterior Phase Asymptotics]\label{thm:1}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ domain with connected exterior $\Omega^c$. Then:*

*1. (Exact Mirror Duality.) For every $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^N)$,*
$$N_N(\Omega, k^2) \;=\; s_{\mathrm{ext}}^N(\Omega, k^2) \;+\; \sum_{j=1}^\infty \left\{\frac{+\theta_j^N(k)}{2\pi}\right\},$$
*where $\{y\} := y - \lfloor y \rfloor \in [0, 1)$, the series converges absolutely, and $N_N(\Omega, k^2) = \#\{\mu_n(\Omega) \le k^2\}$ includes the zero eigenvalue $\mu_0 = 0$ with its exact multiplicity $b_0(\Omega)$ (the number of connected components of $\Omega$).*

*2. (All-$k$ Minorant Inequality.) Let $P : \mathbb{R} \to \mathbb{R}$ be any $1$-periodic trigonometric polynomial with $P(0) = 0$ and $P(x) \le \{x\}$ on $[0, 1)$, and set $Q_N(k) := P(+\Theta^N(k)/(2\pi)) \in \mathfrak{S}_1(L^2(S^{d-1}))$ where $S_N(k) = e^{i\Theta^N(k)}$. Then for every $k > 0$ (including $k^2 \in \sigma(H_{\mathrm{int}}^N)$),*
$$N_N(\Omega, k^2) \;\ge\; s_{\mathrm{ext}}^N(\Omega, k^2) \;+\; \mathrm{Tr}\big(Q_N(k)\big).$$

*3. (Two-Term Exterior Neumann Scattering-Phase Asymptotic; Literature Import with Reconciled Sign.) If in addition $\Omega$ is exterior-nontrapping, then as $k \to \infty$,*
$$s_{\mathrm{ext}}^N(\Omega, k^2) \;=\; W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1}).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
-->

*Proof of Theorem 1.* We prove Parts (1) and (2) directly via a $\delta'$-interaction monotone quadratic-form homotopy in Steps 1.1-1.5, and reconcile the sign conventions of the classical literature for Part (3) in Step 1.6 (Table 1).

## Step 1.1: The $\delta'$-Interaction Quadratic-Form Family {#sec.step11}

For $\beta \in (0, \infty)$, define the jump-penalization ($\delta'$-interaction) quadratic form on $\mathcal{D} = H^1(\Omega) \oplus H^1(\Omega^c)$ by
$$q_\beta(u) := \int_\Omega |\nabla u_-|^2\,dx + \int_{\Omega^c} |\nabla u_+|^2\,dx + \beta \int_{\partial\Omega} |u_+ - u_-|^2\,d\sigma,$$
where $u_\pm := \gamma_\pm u \in H^{1/2}(\partial\Omega)$ are the exterior and interior traces on $\partial\Omega$. By the Sobolev trace theorem on smooth $\partial\Omega$, $\|u_+ - u_-\|_{L^2(\partial\Omega)}^2 \le C\|u\|_{\mathcal{D}}^2$, so $q_\beta$ is densely defined, symmetric, non-negative, and closed on $\mathcal{D}$ for every $\beta > 0$. By Kato's first representation theorem [Kat95, Theorem VI.2.1], $q_\beta$ defines a unique self-adjoint operator $H_\beta \ge 0$ on $L^2(\mathbb{R}^d)$, so $\sigma(H_\beta) \subset [0, \infty)$ has no negative eigenvalues.

Integrating by parts and applying elliptic transmission regularity on smooth $\partial\Omega$ [BLL13, Theorem 3.16; BEL14], every $u = (u_-, u_+) \in \mathrm{dom}(H_\beta)$ obeys $u_- \in H^2(\Omega)$, $u_+ \in H^2(\Omega^c)$, $H_\beta u = (-\Delta u_-, -\Delta u_+)$, and the $\delta'$-transmission condition $\partial_\nu u_- = \partial_\nu u_+ = \beta(u_+ - u_-)$ on $\partial\Omega$. For $0 < \beta_1 < \beta_2 < \infty$, $q^N \le q_{\beta_1} \le q_{\beta_2} \le q_0$, so Simon's monotone form convergence theorems [Sim78, Theorems 3.1 and 4.1] yield strong resolvent convergence $H_\beta \to H_0$ as $\beta \uparrow +\infty$ and $H_\beta \to H^N$ as $\beta \downarrow 0^+$.

## Step 1.2: Krein Resolvent and Trace-Class Continuity {#sec.step12}

For $z \in \mathbb{C} \setminus [0, \infty)$, let $R_0(z) := (H_0 - z)^{-1}$ have Green's kernel $G_z(x - y)$, let $\tau_1 u := \partial_\nu u|_{\partial\Omega}$, and set $\gamma_1(z) := \tau_1 R_0(z)$ mapping $L^2(\mathbb{R}^d)$ into $H^{1/2}(\partial\Omega)$. Its adjoint is the double-layer potential $\mathrm{DL}_z := \gamma_1(\bar z)^*$ from $H^{-1/2}(\partial\Omega)$ to $L^2(\mathbb{R}^d)$, solving $(-\Delta - z)w = 0$ in $\Omega \cup \Omega^c$ with $[\partial_\nu w] = 0$ and $[w] = w_+ - w_- = \phi$ on $\partial\Omega$. Define the hypersingular operator $T(z) := -\tau_1 \mathrm{DL}_z$ from $H^{1/2}(\partial\Omega)$ to $H^{-1/2}(\partial\Omega)$. At $z = -1$, Green's identity on $\Omega \cup \Omega^c$ gives
$$\langle T(-1)\phi, \phi \rangle_{\partial\Omega} = \int_{\Omega \cup \Omega^c} (|\nabla w|^2 + |w|^2)\,dx \ge c_0 \|\phi\|_{H^{1/2}(\partial\Omega)}^2,$$
so $T(-1)$ is strictly positive, symmetric, and boundedly invertible from $H^{1/2}(\partial\Omega)$ to $H^{-1/2}(\partial\Omega)$ (an elliptic pseudodifferential operator of order $+1$ on the compact $C^\infty$ manifold $\partial\Omega$). Solving $\partial_\nu(R_0(z)f + \mathrm{DL}_z\phi) = \beta \phi$ yields the Krein resolvent formula
$$D_\beta(z) := (H_\beta - z)^{-1} - (H_0 - z)^{-1} \;=\; \gamma_1(\bar z)^* \big(\beta I + T(z)\big)^{-1} \gamma_1(z) \qquad (\beta \in [0, \infty)),$$
whose $\beta = 0$ limit is $(H^N - z)^{-1} - (H_0 - z)^{-1} = \gamma_1(\bar z)^* T(z)^{-1} \gamma_1(z)$.

We prove that for every integer $m > (d - 1)/2$,
$$(H_\beta + 1)^{-m} - (H_0 + 1)^{-m} \;\in\; \mathfrak{S}_1(L^2(\mathbb{R}^d)) \qquad (\forall\,\beta \in [0, \infty)),$$
is Lipschitz continuous in $\mathfrak{S}_1$-norm on $[0, \infty)$ and converges to $0$ in $\mathfrak{S}_1$-norm as $\beta \to +\infty$. Let $\Lambda := (1 - \Delta_{\partial\Omega})^{1/2}$ on $L^2(\partial\Omega)$, so $H^s(\partial\Omega) = \mathrm{dom}(\Lambda^s)$ with equivalent norm $\|\Lambda^s \phi\|_{L^2(\partial\Omega)}$. By Weyl's law on the compact $(d - 1)$-manifold $\partial\Omega$, $\Lambda^{-s} \in \mathfrak{S}_p(L^2(\partial\Omega))$ for every $p > (d - 1)/s$. Factor $D_\beta := D_\beta(-1)$ as
$$\begin{aligned}
D_\beta &= A^* \Lambda^{-1} B_\beta \Lambda^{-1} A, \\
A &:= \Lambda^{1/2} \gamma_1(-1) : L^2(\mathbb{R}^d) \to L^2(\partial\Omega), \\
B_\beta &:= \Lambda^{1/2} (\beta I + T(-1))^{-1} \Lambda^{1/2}.
\end{aligned}$$
Because $\gamma_1(-1)$ maps $L^2(\mathbb{R}^d)$ boundedly into $H^{1/2}(\partial\Omega)$, $A$ is bounded. Because $T(-1) \ge c_0 \Lambda$ in the form sense, $\beta I + T(-1) \ge c_0 \Lambda$ uniformly for $\beta \ge 0$, whence $B_\beta$ is self-adjoint on $L^2(\partial\Omega)$ with $\|B_\beta\| \le c_0^{-1}$ uniformly for $\beta \in [0, \infty)$. The resolvent identity gives
$$B_{\beta_1} - B_{\beta_2} = (\beta_2 - \beta_1) B_{\beta_1} \Lambda^{-1} B_{\beta_2}, \qquad \|B_{\beta_1} - B_{\beta_2}\| \le c_0^{-2} |\beta_2 - \beta_1|,$$
and $B_\beta \to 0$ strongly on $L^2(\partial\Omega)$ as $\beta \to +\infty$. Indeed, on the dense subspace $L^2(\partial\Omega) \subset H^{-1/2}(\partial\Omega)$ we have
$$\langle (\beta I + T(-1))^{-1} f, f \rangle \;\le\; \beta^{-1}\|f\|_{L^2(\partial\Omega)}^2,$$
which combines with the uniform bound $\|B_\beta\| \le c_0^{-1}$ to give strong convergence to $0$.

For any integer $a \ge 0$, Sobolev trace theory shows that $\gamma_1(-1) R_0(-1)^a$ maps $L^2(\mathbb{R}^d)$ boundedly into $H^{2a + 1/2}(\partial\Omega)$, whence
$$R_0(-1)^a A^* \Lambda^{-1} = \big(\Lambda^{2a + 1/2} \gamma_1(-1) R_0(-1)^a\big)^* \Lambda^{-(2a + 1)} \in \mathfrak{S}_p$$
for every $p > (d - 1)/(2a + 1)$, and symmetrically $\Lambda^{-1} A R_0(-1)^b \in \mathfrak{S}_q$ for every $q > (d - 1)/(2b + 1)$. Expanding the $m$-th power difference into $2^m - 1$ words with $r \ge 1$ factors of $D_\beta$ and $m - r$ factors of $R_0 := R_0(-1)$,
$$(R_0 + D_\beta)^m - R_0^m \;=\; \sum_{r=1}^m \sum_{a_0 + \cdots + a_r = m - r} R_0^{a_0} D_\beta R_0^{a_1} D_\beta \cdots D_\beta R_0^{a_r},$$
and substituting $D_\beta = A^* \Lambda^{-1} B_\beta \Lambda^{-1} A$ groups each word as
$$R_0^{a_0} A^* \Lambda^{-1} \cdot B_\beta \cdot \Big(\Lambda^{-1} A R_0^{a_1} A^* \Lambda^{-1}\Big) \cdot B_\beta \cdots B_\beta \cdot \Lambda^{-1} A R_0^{a_r}.$$
Each interior factor $\Lambda^{-1} A R_0^{a_j} A^* \Lambda^{-1}$ lies in $\mathfrak{S}_{q_j}$ for $q_j > (d - 1)/(2a_j + 2)$. By Schatten-Hölder, the word lies in $\mathfrak{S}_s$ for every $s$ satisfying
$$\frac{1}{s} \;<\; \frac{2a_0 + 1}{d - 1} + \sum_{j=1}^{r-1} \frac{2a_j + 2}{d - 1} + \frac{2a_r + 1}{d - 1} \;=\; \frac{2(a_0 + \cdots + a_r) + 2r}{d - 1} \;=\; \frac{2m}{d - 1}.$$
Whenever $m > (d - 1)/2$, $\frac{2m}{d-1} > 1$ allows $s = 1$, proving $(H_\beta + 1)^{-m} - (H_0 + 1)^{-m} \in \mathfrak{S}_1(L^2(\mathbb{R}^d))$ with $\mathfrak{S}_1$-Lipschitz continuity on $[0, \infty)$. Because $B_\beta \to 0$ strongly with $\|B_\beta\| \le c_0^{-1}$ and the remaining factors multiply into $\mathfrak{S}_1$, $\|(H_\beta + 1)^{-m} - (H_0 + 1)^{-m}\|_{\mathfrak{S}_1} \to 0$ as $\beta \to +\infty$ [Yaf92, Lemma 6.1.3].

## Step 1.3: Far-Field Flux and $\beta$-Monotonicity {#sec.step13}

Define the normalized spectral restriction $F_0(k) : L^2_{\mathrm{comp}}(\mathbb{R}^d) \to L^2(S^{d-1})$ by
$$(F_0(k) f)(\omega) := \sqrt{\frac{k^{d-2}}{2}}\,(2\pi)^{-d/2} \int_{\mathbb{R}^d} e^{-ik x \cdot \omega} f(x)\,dx.$$
By Plancherel's theorem and polar coordinates $\xi = \rho\omega$,
$$\langle \mathrm{Im} R_0(k^2 + i0) f, f \rangle = \pi \int_{|\xi|=k} |\hat f(\xi)|^2 \frac{dS(\xi)}{2k} = \pi \|F_0(k) f\|_{L^2(S^{d-1})}^2,$$
so $\mathrm{Im} R_0(k^2 + i0) = \pi F_0(k)^* F_0(k)$.

Recall the outgoing free Green's function
$$G_{k^2+i0}(x - y) = \frac{i}{4}\left(\frac{k}{2\pi |x - y|}\right)^{(d-2)/2} H_{(d-2)/2}^{(1)}(k|x - y|).$$
Combining this with the Hankel asymptotic $H_\nu^{(1)}(z) = \sqrt{\frac{2}{\pi z}} e^{i(z - \nu\pi/2 - \pi/4)}(1 + O(z^{-1}))$ as $z \to +\infty$ and expanding $|r\hat x - y| = r - \hat x \cdot y + O(r^{-1})$ for $x = r\hat x$ gives
$$u(r\hat x) = \frac{e^{i(kr - \pi(d-1)/4)}}{\sqrt{4\pi k}\,r^{(d-1)/2}}\, a_u(\hat x) + O(r^{-(d+1)/2}), \qquad a_u(\hat x) := 2\pi i (F_0(k) f)(\hat x),$$
for every compactly supported $f$ (or boundary distribution such as $w = \mathrm{DL}_{k^2+i0}\phi$), with the exact outgoing flux identity
$$k \lim_{R \to \infty} \int_{\partial B_R} |u|^2\,dS = \frac{1}{4\pi} \int_{S^{d-1}} |a_u(\hat x)|^2\,d\hat x = \pi \|F_0(k) f\|_{L^2(S^{d-1})}^2.$$

Set $L_1(k) := \tau_1 F_0(k)^* : L^2(S^{d-1}) \to H^{1/2}(\partial\Omega)$ (normal derivative of the normalized Herglotz wave). For $\phi \in C^\infty(\partial\Omega)$, the outgoing double-layer potential $w = \mathrm{DL}_{k^2+i0}\phi$ has far-field amplitude $a_w(\hat x) = 2\pi i (L_1(k)^*\phi)(\hat x)$. Applying Green's second identity to $w$ and $\bar w$ on $\Omega$ (outward normal $+\nu$) and on $B_R \setminus \overline{\Omega}$ (outward normal $-\nu$ on $\partial\Omega$, $+\hat x$ on $\partial B_R$) together with $[\partial_\nu w] = 0$, $w_+ - w_- = \phi$, and Sommerfeld's radiation condition $\partial_r w - ik w = O(r^{-(d+1)/2})$ yields
$$\begin{aligned}
\mathrm{Im}\langle T(k^2 + i0)\phi, \phi \rangle_{\partial\Omega} &= -\lim_{R\to\infty} \mathrm{Im}\int_{\partial B_R} (\partial_r w)\bar w\,dS \\
&= -k \lim_{R\to\infty} \int_{\partial B_R} |w|^2\,dS = -\pi \|L_1(k)^*\phi\|_{L^2(S^{d-1})}^2.
\end{aligned}$$
Hence $\mathrm{Im} T(k^2 + i0) = -\pi L_1(k) L_1(k)^* \le 0$ with exact constant $-\pi$ in every $d \ge 2$. By stationary scattering theory [Yaf92, Section 5.5; BMN17; BGN18], the scattering matrix of $(H_\beta, H_0)$ at wavenumber $k > 0$ is
$$S_\beta(k) \;=\; I \;+\; 2\pi i\, L_1(k)^* \big(\beta I + T(k^2 + i0)\big)^{-1} L_1(k) \qquad (\beta \in [0, \infty)).$$
Writing $\beta I + T(k^2 + i0) = A_\beta - i B$ with $A_\beta = A_\beta^*$ and $B = \pi L_1(k) L_1(k)^*$, the identity $2\pi L_1 L_1^* = i((A_\beta - iB) - (A_\beta + iB))$ gives exact unitarity $S_\beta(k)^* S_\beta(k) = I$ and the $\beta$-variational formula
$$-i\, S_\beta(k)^* \frac{\partial S_\beta(k)}{\partial \beta} \;=\; -2\pi\, L_1(k)^* \big(\beta I + T(k^2 + i0)^*\big)^{-1} \big(\beta I + T(k^2 + i0)\big)^{-1} L_1(k) \;\le\; 0.$$
Thus, as $\beta$ decreases from $+\infty$ (where $S_\infty(k) = I$) to $0^+$ (where $S_{0^+}(k) = S_N(k)$), every eigenphase $\theta_j(\beta)$ of $S_\beta(k)$ satisfies $\theta_j'(\beta) \le 0$ and moves monotonically counter-clockwise (increasing from $0$).

## Step 1.4: Exclusion of Crossings at $1$ and $\mathfrak{S}_1$-Convergence {#sec.step14}

Fix $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^N)$. Because $T(k^2 + i0) - T(-1)$ is compact on $H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$ and $\beta I + T(-1)$ is invertible for every $\beta \ge 0$, Fredholm's alternative reduces invertibility of $\beta I + T(k^2 + i0)$ to triviality of its kernel. If $(\beta I + T(k^2 + i0))\psi = 0$, taking the imaginary part of $\langle (\beta I + T(k^2 + i0))\psi, \psi \rangle = 0$ gives $-\pi \|L_1(k)^*\psi\|^2 = 0$, so the far-field amplitude of $w = \mathrm{DL}_{k^2+i0}\psi$ vanishes. By Rellich's uniqueness lemma [CK19, Lemma 2.12] and unique continuation on the connected exterior $\Omega^c$, $w \equiv 0$ in $\Omega^c$, hence $w_+ = 0$ and $\partial_\nu w_- = \partial_\nu w_+ = 0$ on $\partial\Omega$. Because $k^2 \notin \sigma(H_{\mathrm{int}}^N)$, $w_- \equiv 0$ in $\Omega$, forcing $\psi = w_+ - w_- = 0$.

Similarly, if $S_\beta(k)g = g$ for some $g \in L^2(S^{d-1})$ and $\beta \in [0, \infty)$, setting $\psi := (\beta I + T(k^2 + i0))^{-1} L_1(k) g$ gives $L_1(k)^*\psi = 0$, hence $\langle (\beta I + T(k^2 + i0))\psi, \psi \rangle = \langle g, L_1(k)^*\psi \rangle = 0$; the same argument yields $\psi = 0$ and $L_1(k)g = 0$. Thus the real-analytic Herglotz wave $u_g = F_0(k)^* g$ solves $(-\Delta - k^2)u_g = 0$ in $\Omega$ with $\partial_\nu u_g|_{\partial\Omega} = 0$. Since $k^2 \notin \sigma(H_{\mathrm{int}}^N)$, $u_g \equiv 0$ in $\Omega$ and hence on $\mathbb{R}^d$ by analytic continuation, forcing $g = 0$. Therefore $1 \notin \sigma_p(S_\beta(k))$ for every $\beta \in [0, \infty)$.

To justify $\mathfrak{S}_1$-norm convergence both as $\beta \to +\infty$ and as $\beta \downarrow 0^+$, observe that $L_1(k) : L^2(S^{d-1}) \to L^2(\partial\Omega)$ is an integral operator with smooth kernel
$$K_{L_1(k)}(y, \omega) \;=\; i k\,(\nu(y) \cdot \omega)\,\sqrt{\frac{k^{d-2}}{2}}\,(2\pi)^{-d/2}\,e^{ik y \cdot \omega} \;\in\; C^\infty(\partial\Omega \times S^{d-1}).$$
Because $\partial\Omega \times S^{d-1}$ is compact and $K_{L_1(k)}$ is $C^\infty$ (depending smoothly on $k > 0$), $L_1(k)$ is Hilbert-Schmidt (in fact, in $\mathfrak{S}_p$ for every $p > 0$) with $k \mapsto L_1(k)$ continuous in $\mathfrak{S}_2(L^2(S^{d-1}), L^2(\partial\Omega))$ on $(0, \infty)$. Now regard $A_\beta(k) := (\beta I + T(k^2 + i0))^{-1}$ as a bounded operator on $L^2(\partial\Omega)$ via the continuous embeddings $H^{1/2}(\partial\Omega) \hookrightarrow L^2(\partial\Omega) \hookrightarrow H^{-1/2}(\partial\Omega)$.

1. *Limit $\beta \to +\infty$ in $\mathfrak{S}_1$:* Write $A_\beta(k) = (\beta I + T(-1))^{-1}(I + (T(k^2 + i0) - T(-1))(\beta I + T(-1))^{-1})^{-1}$. Since $(\beta I + T(-1))^{-1} = \Lambda^{-1/2} B_\beta \Lambda^{-1/2}$ is self-adjoint and compact on $L^2(\partial\Omega)$ and converges strongly to $0$ on $H^{-1/2} \to H^{1/2}$ with uniform operator bound $O(1)$, and $T(k^2 + i0) - T(-1)$ is compact on $H^{1/2} \to H^{-1/2}$, the second factor is uniformly bounded for large $\beta$ (uniformly on compact intervals $I \subset (0, \infty) \setminus \sqrt{\sigma(H_{\mathrm{int}}^N)}$), so $A_\beta(k)$ is uniformly bounded on $L^2(\partial\Omega)$ and converges strongly to $0$ as $\beta \to +\infty$. Because $L_1(k) \in \mathfrak{S}_2$ is compact, strong convergence of the uniformly bounded family $A_\beta(k) \to 0$ implies $\|A_\beta(k) L_1(k)\|_{\mathfrak{S}_2} \to 0$ [Yaf92, Lemma 6.1.3], and hence
$$\|S_\beta(k) - I\|_{\mathfrak{S}_1} \;=\; 2\pi \|L_1(k)^* A_\beta(k) L_1(k)\|_{\mathfrak{S}_1} \;\le\; 2\pi \|L_1(k)^*\|_{\mathfrak{S}_2}\,\|A_\beta(k) L_1(k)\|_{\mathfrak{S}_2} \;\to\; 0$$
uniformly for $k \in I$ as $\beta \to +\infty$.

2. *Uniform continuity as $\beta \downarrow 0^+$ on compact sets:* Fix any compact interval $I \subset (0, \infty) \setminus \sqrt{\sigma(H_{\mathrm{int}}^N)}$ and $\beta_0 > 0$. The map $(\beta, k) \mapsto \beta I + T(k^2 + i0) \in \mathcal{B}(H^{1/2}(\partial\Omega), H^{-1/2}(\partial\Omega))$ is norm-continuous and everywhere invertible on the compact rectangle $[0, \beta_0] \times I$ by the Fredholm argument above. By continuity of inversion in Banach spaces and compactness of $[0, \beta_0] \times I$, $(\beta, k) \mapsto A_\beta(k)$ is uniformly norm-continuous and uniformly bounded on $[0, \beta_0] \times I$ in $\mathcal{B}(L^2(\partial\Omega))$. Multiplying on both sides by the $\mathfrak{S}_2$-continuous family $L_1(k)$ gives
$$\begin{aligned}
\|S_\beta(k) - S_N(k)\|_{\mathfrak{S}_1} &\;\le\; 2\pi \|L_1(k)\|_{\mathfrak{S}_2}^2\,\|A_\beta(k) - A_0(k)\|_{\mathcal{B}(L^2(\partial\Omega))} \;\to\; 0
\end{aligned}$$
uniformly for $k \in I$ as $\beta \downarrow 0^+$.

Because $S_\beta(k) - I \to 0$ in $\mathfrak{S}_1$ as $\beta \to +\infty$ and $1 \notin \sigma_p(S_\beta(k))$ for all $\beta \in [0, \infty)$, every nontrivial eigenvalue $e^{i\theta_j(\beta)}$ starts in an arbitrarily small sector around $1$ for large $\beta$, increases strictly counter-clockwise as $\beta \downarrow 0^+$, and never reaches $2\pi$. Hence at $\beta = 0$ every terminal eigenphase satisfies $\tilde\theta_j^N(k) \in (0, 2\pi)$ and $\tilde\theta_j^N(k)/(2\pi) = \{+\theta_j^N(k)/(2\pi)\}$.

## Step 1.5: Birman-Krein Identification and the Zero Mode {#sec.step15}

For every $\beta > 0$, $H_\beta \ge 0$ has zero negative spectrum, so $\xi(\lambda; H_\beta, H_0) = 0$ for $\lambda < 0$ and $\xi(\lambda; H_\beta, H_0) \le 0$ for all $\lambda \in \mathbb{R}$. By Birman-Krein [BK62, Yaf92], $\det S_\beta(k) = e^{-2\pi i \xi(k^2; H_\beta, H_0)} = \exp(+i\sum_j \theta_j(\beta))$, and $\mathfrak{S}_1$-continuity from $\beta = +\infty$ gives
$$-\xi(k^2; H_\beta, H_0) = \frac{1}{2\pi} \sum_{j=1}^\infty \theta_j(\beta) \qquad (\forall\,\beta > 0,\; k^2 \notin \sigma(H_{\mathrm{int}}^N)).$$
Applying the Birman-Krein invariance principle to $\varphi(t) = -(t + 1)^{-m}$ ($m > (d - 1)/2$), the $\mathfrak{S}_1$-convergence $(H_\beta + 1)^{-m} - (H_0 + 1)^{-m} \to (H^N + 1)^{-m} - (H_0 + 1)^{-m}$ of Step 1.2 implies $\xi(\cdot; H_\beta, H_0) \to \xi(\cdot; H^N, H_0)$ in $L^1_{\mathrm{loc}}(\mathbb{R})$. On any compact interval $I \subset (0, \infty) \setminus \sigma(H_{\mathrm{int}}^N)$, Step 1.4 gives uniform $\mathfrak{S}_1$-convergence $S_\beta(\sqrt{\lambda}) \to S_N(\sqrt{\lambda})$ as $\beta \downarrow 0^+$ with $1 \notin \sigma_p(S_\beta(\sqrt{\lambda}))$ on $[0, \beta_0] \times I$, so $\frac{1}{2\pi}\sum_j \theta_j(\beta; \sqrt{\lambda})$ converges uniformly on $I$ to $\sum_j \{+\theta_j^N(\sqrt{\lambda})/(2\pi)\}$. Comparing with the smooth spectral shift function $\xi(\lambda; H^N, H_0)$ on $I$ yields $-\xi(k^2; H^N, H_0) = \sum_{j=1}^\infty \{+\theta_j^N(k)/(2\pi)\}$.

For any $f \in C_c^\infty(\mathbb{R})$, $H^N = H_{\mathrm{int}}^N \oplus H_{\mathrm{ext}}^N$ and Krein's trace formula give
$$\int_{\mathbb{R}} f'(\lambda)\,\xi(\lambda; H^N, H_0)\,d\lambda = \sum_{\mu_n \in \sigma(H_{\mathrm{int}}^N)} f(\mu_n) + \mathrm{Tr}\big(f(H_{\mathrm{ext}}^N) - f(H_0)\big).$$
For every $\mu_n \ge 0$ (including $\mu_0 = 0$ with exact multiplicity $b_0(\Omega)$), $f(\mu_n) = -\int_{\mathbb{R}} f'(\lambda)\mathbf{1}_{[\mu_n,\infty)}(\lambda)\,d\lambda$, so the interior sum equals $-\int_{\mathbb{R}} f'(\lambda) N_N(\Omega, \lambda)\,d\lambda$. Meanwhile $H_{\mathrm{ext}}^N$ on the connected unbounded exterior $\Omega^c$ has no zero eigenvalue (any $u \in H^1(\Omega^c)$ with $\nabla u = 0$ is constant and hence $0$ because $|\Omega^c| = \infty$), so $s_{\mathrm{ext}}^N(\Omega, \lambda) = \xi(\lambda; H_{\mathrm{ext}}^N, H_0)$ vanishes on $(-\infty, 0)$ and $\mathrm{Tr}(f(H_{\mathrm{ext}}^N) - f(H_0)) = \int_{\mathbb{R}} f'(\lambda) s_{\mathrm{ext}}^N(\Omega, \lambda)\,d\lambda$. Comparing for all $f \in C_c^\infty(\mathbb{R})$ with normalization $\xi = 0$ on $(-\infty, 0)$ gives $\xi(\lambda; H^N, H_0) = s_{\mathrm{ext}}^N(\Omega, \lambda) - N_N(\Omega, \lambda)$ outside $\sigma(H_{\mathrm{int}}^N)$, proving Part (1).

**Remark 1 (Low-Energy $k \to 0^+$ Channel Cancellation on the Unit Disk $\mathbb{B}^2$).** Although Step 1.4 works at fixed $k > 0$ and never passes through $k \to 0^+$, checking the low-energy limit on $\mathbb{B}^2$ clarifies how opposite-sign channel departures reconcile $\mu_0 = 0$. On $\mathbb{B}^2$, $S_m^N(k) = -H_m^{(2)\prime}(k)/H_m^{(1)\prime}(k)$. As $k \to 0^+$, the $m = 0$ mode (multiplicity $1$) satisfies $\theta_0^N(k)/(2\pi) = -\frac{k^2}{4} + O(k^4\log k)$, contributing $+\frac{k^2}{4}$ to $s_{\mathrm{ext}}^N$ and $1 - \frac{k^2}{4}$ to $\{+\theta_0^N/(2\pi)\}$, whereas the $m = \pm 1$ dipole modes (multiplicity $2$) satisfy $\theta_{\pm 1}^N(k)/(2\pi) = +\frac{k^2}{4} + O(k^4)$, contributing $-\frac{k^2}{2}$ to $s_{\mathrm{ext}}^N$ and $+\frac{k^2}{2}$ to $\sum \{+\theta_m^N/(2\pi)\}$, while $|m| \ge 2$ contributes $O(k^{2|m|})$. Summing yields $s_{\mathrm{ext}}^N(\mathbb{B}^2, k^2) = -\frac{k^2}{4} + O(k^4\log k)$ (matching the dipole polarizability sign in [McG13, SW20]) and $\sum_m \{+\theta_m^N/(2\pi)\} = 1 + \frac{k^2}{4} + O(k^4\log k)$, whose sum is identically $1 = N_N(\mathbb{B}^2, k^2)$ for $0 < k < j'_{1,1}$.

Part (2) of Theorem 1 follows by diagonalizing $S_N(k)$ in an orthonormal eigenbasis for $k^2 \notin \sigma(H_{\mathrm{int}}^N)$ and taking $k_n \downarrow k_0$ at any $k_0^2 \in \sigma(H_{\mathrm{int}}^N)$ using right-continuity of $N_N(\Omega, \lambda)$, smoothness of $s_{\mathrm{ext}}^N$, and $\mathfrak{S}_1$-continuity of $Q_N(k)$.

## Step 1.6: Sign-Convention Reconciliation for Part (3) {#sec.step16}

Because scattering-phase sign conventions vary across the literature, Table 1 reconciles each reference to our spectral shift convention $s_{\mathrm{ext}}^N(\Omega, k^2) := \xi(k^2; H_{\mathrm{ext}}^N, H_0)$ with $\det S_N(k) = e^{-2\pi i s_{\mathrm{ext}}^N}$.

| Reference | Scope | Authors' Phase Definition | Sign vs $s_{\mathrm{ext}}^N$ | Two-Term Expansion |
|---------------|---------------------|---------------------------|--------------------|-------------------------------|
| [PP82, Mel88] | $d \ge 3$ odd, nontrapping | $\frac{1}{2\pi i}\log\det S(k)$ | $-s_{\mathrm{ext}}^N$ | $-W_d + B_d + O(k^{d-2})$ |
| [Rob92, Rob94] | All $d \ge 2$, nontrapping | $\xi(\lambda; H_{\mathrm{ext}}, H_0)$ | $+s_{\mathrm{ext}}^N$ | $+W_d - B_d + O(k^{d-2})$ |
| [Chr98] | All $d \ge 2$, nontrapping | $\frac{1}{2\pi i}\log\det S(k)$ | $-s_{\mathrm{ext}}^N + O(1)$ | $-W_d + B_d + O(k^{d-2})$ |
| [McG13, SW20] | $d = 2$, even $d$, low $k$ | $\xi(\lambda; H_{\mathrm{ext}}, H_0)$ | $+s_{\mathrm{ext}}^N$ | $-\frac{k^2}{4} + \cdots$ on $\mathbb{B}^2$ |
| [GMWZ24] | All $d \ge 2$ | $-\frac{1}{2\pi i}\log\det S(k)$ | $+s_{\mathrm{ext}}^N$ | $+W_d - B_d + o(k^{d-1})$ |

: Reconciliation of exterior Neumann scattering-phase sign conventions across the literature relative to $s_{\mathrm{ext}}^N(\Omega, k^2) = \xi(k^2; H_{\mathrm{ext}}^N, H_0)$.

In every dimension $d \ge 2$ (odd and even, noting that any $O(1)$ low-energy normalization constant in even $d$ is $o(k^{d-1})$), smooth exterior-nontrapping domains satisfy $s_{\mathrm{ext}}^N(\Omega, k^2) = W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1})$. As an independent sign check, standard small-time heat-kernel asymptotics on $\Omega^c$ give $\mathrm{Tr}(e^{-t H_{\mathrm{ext}}^N} - e^{-t H_0}) = -\frac{|\Omega|}{(4\pi t)^{d/2}} + \frac{|\partial\Omega|}{4(4\pi t)^{(d-1)/2}} + O(t^{1-d/2})$, which matches Krein's heat trace formula $-t\int_0^\infty e^{-t\lambda} s_{\mathrm{ext}}^N(\Omega, \lambda)\,d\lambda$ for $s_{\mathrm{ext}}^N = W_d - B_d + o(k^{d-1})$ in both signs. This completes the proof of Theorem 1.

# Exterior Non-Trapping and Reflected Beams {#sec.thm2}

Identify $T^* S^{d-1}$ with $\{(\omega, \eta) \in S^{d-1} \times \mathbb{R}^d : \omega \cdot \eta = 0\}$ equipped with canonical Liouville measure $dz := d\omega\, d\eta$. Each $z = (\omega, \eta)$ parametrizes the directed straight line $L(z) := \{\eta + t\omega : t \in \mathbb{R}\}$. Let $\mathcal{I} := \{z \in T^* S^{d-1} : L(z) \cap \Omega \neq \emptyset\}$ be the interacting region, and let $\mathcal{I}_1 \subset \mathcal{I}$ be the open subset of strictly transverse single-bounce rays: $L(z)$ meets $\partial\Omega$ transversely at its first entry point $y_-(z) = \eta + t_-(z)\omega$ with $\omega \cdot \nu(y_-(z)) < 0$, and the reflected outgoing open half-ray $\gamma_{\mathrm{ref}}(t) = y_-(z) + t\omega'$ ($t > 0$, where $\omega' := \omega - 2(\omega \cdot \nu(y_-(z)))\nu(y_-(z))$) lies strictly inside $\Omega^c$. Define the smooth symplectic exterior scattering map $\kappa : \mathcal{I}_1 \to T^* S^{d-1}$ by $\kappa(\omega, \eta) := (\omega', \pi_{(\omega')^\perp}(y_-(z)))$, where $\pi_{v^\perp}(x) := x - (x \cdot v)v$; $\kappa$ preserves $dz$.

For each integer $p \ge 1$, set
$$\mathcal{I}_p := \bigcap_{j=0}^{p-1} \kappa^{-j}(\mathcal{I}_1), \qquad \mathcal{P}'_m := \{z \in \mathcal{I}_m : \kappa^m(z) = z\}, \qquad \mathcal{G}_p := \mathcal{I}_p \setminus \bigcup_{m=1}^{p} \mathcal{P}'_m,$$
$$\rho(\Omega) := \frac{\mathrm{Vol}_{2d-2}(\mathcal{I})}{\omega_{d-1}|\partial\Omega|}, \qquad \rho^{(p)}(\Omega) := \frac{\mathrm{Vol}_{2d-2}(\mathcal{I}_p)}{\omega_{d-1}|\partial\Omega|}.$$
By Cauchy's surface-area formula, $0 \le \rho^{(p)}(\Omega) \le \cdots \le \rho^{(1)}(\Omega) \le \rho(\Omega) \le 1$, with equality $\rho^{(p)}(\Omega) = \rho(\Omega) = 1$ for every smooth convex domain, and $(\frac{k}{2\pi})^{d-1}\omega_{d-1}|\partial\Omega| = 4 B_d(\Omega, k^2)$. Recall that $\Omega$ is called exterior-nontrapping (in the Melrose-Sjöstrand sense [MS78, MS82]) if for every $R > 0$ there exists $T(R) < \infty$ such that no Melrose-Sjöstrand generalized broken bicharacteristic in $\overline{\Omega^c}$ remains inside $B_R \cap \overline{\Omega^c}$ for a time interval longer than $T(R)$.

```{=latex}
\begin{lemma}[Escape-Function Criterion for Exterior Non-Trapping]\label{lem:20}
```

*Following [MRS77], let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded open $C^\infty$ domain that is star-shaped about the origin in the sense that $x \cdot \nu(x) \ge 0$ for all $x \in \partial\Omega$. Then $\Omega$ is uniformly exterior-nontrapping: every Melrose-Sjöstrand generalized broken bicharacteristic $(x(t), \xi(t))$ ($|\xi(t)| = 1$) in $\overline{\Omega^c}$ escapes any ball $B_R \supset \overline{\Omega}$ in time $\le 2R$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-20
label: PROVED
-->

*Proof of Lemma 1.* Set $E(t) := x(t) \cdot \xi(t)$ along a unit-speed generalized broken bicharacteristic in $\overline{\Omega^c}$. Along any free segment in $\Omega^c$, $\dot E(t) = |\xi|^2 = 1$. At a transverse reflection at $x \in \partial\Omega$ with incoming direction $\xi_-$ ($\xi_- \cdot \nu(x) < 0$) and outgoing direction $\xi_+ = \xi_- - 2(\xi_- \cdot \nu(x))\nu(x)$, the jump is $\Delta E = 2|\xi_- \cdot \nu(x)|(x \cdot \nu(x)) \ge 0$. Along any exterior gliding segment on $\partial\Omega$, the normal acceleration points into $\Omega^c$ with $\dot\xi(t) = \alpha(t)\nu(x(t))$, $\alpha(t) \ge 0$ (even along flat tangential boundary pieces where $x \cdot \nu = 0$, the unit tangential velocity $|\xi| = 1$ keeps $\dot E(t) = 1 + \alpha(t)(x(t) \cdot \nu(x(t))) \ge 1$). Since $|E(t)| \le R$ inside $B_R$, the trajectory exits $B_R$ in time at most $2R$. $\square$

Every smooth polar surface $r(\omega) > 0$ ($\omega \in S^{d-1}$, including all 2D and 3D peanuts and stars in Section 6) satisfies $x \cdot \nu(x) = r / \sqrt{1 + |\nabla_{S^{d-1}}\log r|^2} > 0$, and every 2D Cassini oval $F(x, y) := (x^2 + y^2)^2 - 2(x^2 - y^2) + 1 - b^4 = 0$ ($b > 1$) satisfies $x \cdot \nabla F = 2(r^4 + b^4 - 1) > 0$. Thus every single-component non-convex domain studied in Section 6 is strictly star-shaped ($x \cdot \nu > 0$) and hence exterior-nontrapping by Lemma 1.

```{=latex}
\begin{theorem}[Neumann Cutoff Resolvent, Coherent States, Reflected Beams, and Periodic Sets]\label{thm:2}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$.*

*1. (Coherent-State Frame, [GRI19].) There exists $k_0(\Omega) \ge 16$ such that for every $k \ge k_0(\Omega)$, there is a smooth family of unit vectors $\{\phi_z\}_{z \in T^* S^{d-1}} \subset L^2(S^{d-1})$ ($\|\phi_z\|_{L^2} = 1$) resolving the identity:*
$$\begin{aligned}
\mathrm{Tr}(A) &= c_k \int_{T^* S^{d-1}} \langle \phi_z, A \phi_z \rangle\, dz \qquad (\forall\, A \in \mathfrak{S}_1(L^2(S^{d-1}))), \\
c_k &= \left(\frac{k}{2\pi}\right)^{d-1}\big(1 + O(k^{-1})\big),
\end{aligned}$$
*with off-diagonal rapid decay $|\langle \phi_z, \phi_{z'} \rangle| \le C_M (1 + k^{1/2}\mathrm{dist}(z, z'))^{-M}$ for all $M \ge 1$.*

*2. (Neumann Exterior-Nontrapping Cutoff Resolvent Bound.) For every $\chi \in C_c^\infty(\mathbb{R}^d)$, there exist $C = C(\Omega, \chi) > 0$ and $k_1 = k_1(\Omega) \ge k_0(\Omega)$ such that for all $k \ge k_1$,*
$$\|\chi R_{\mathrm{ext}}^N(k^2 + i0) \chi\|_{L^2(\Omega^c) \to L^2(\Omega^c)} \le C k^{-1}, \qquad \|\chi R_{\mathrm{ext}}^N(k^2 + i0) \chi\|_{L^2(\Omega^c) \to H^1(\Omega^c)} \le C.$$

*3. (Deep-Exterior Rapid Decay.) Fix $\varepsilon_0 > 0$ and set $G_{\varepsilon_0} := \{z \in T^* S^{d-1} : \mathrm{dist}(z, \partial\mathcal{I}) < \varepsilon_0\}$. For every $M \ge 1$, there exists $C_{M, \varepsilon_0}(\Omega) > 0$ such that for all $z \in (T^* S^{d-1} \setminus \mathcal{I}) \setminus G_{\varepsilon_0}$ and all $k \ge k_1(\Omega)$,*
$$\|(S_N(k) - I)\phi_z\|_{L^2(S^{d-1})} \le C_{M, \varepsilon_0}\, k^{-M} (1 + |\eta|)^{-M}.$$

*4. (Higher-Order Reflected Ralston Gaussian Beams and $p$-Bounce Off-Diagonal Decay.) Fix any integer $p \ge 1$ and any compact subset $K \subset \mathcal{G}_p$. Then there exist $k_0(K) \ge k_1(\Omega)$ and $C_K > 0$ such that for all $k \ge k_0(K)$, all $z \in K$, and all $1 \le m \le p$, there exists a squeezed complex-phase Gaussian beam $\psi_z^{(m)} \in L^2(S^{d-1})$ centered at $\kappa^m(z)$ with positive-definite imaginary Hessian $\mathrm{Im} M_m(z) \ge c_K I > 0$ such that*
$$S_N(k)^m \phi_z = \psi_z^{(m)} + O_K(k^{-2}) \quad \text{in } L^2(S^{d-1}), \qquad |\langle \phi_z, S_N(k)^m \phi_z \rangle| \le C_K k^{-2}.$$

*5. (Measure Zero of Periodic Sets Respecting Convexity Boundaries.)*
*(a) For every bounded $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ (convex or non-convex), $\mathcal{P}'_1 = \emptyset$ and $\mathrm{Vol}_{2d-2}(\mathcal{P}'_2) = 0$ elementarily in all $d \ge 2$.*
*(b) If $\Omega \subset \mathbb{R}^d$ is a bounded $C^\infty$ convex domain (flat faces allowed), then $\Psi(\omega, \eta) := (y_-(\omega, \eta), \omega)$ is a measure-preserving diffeomorphism from the full-measure non-glancing subset $\mathcal{I}^\circ \subset \mathcal{I}$ onto the inward billiard phase space $\mathcal{B}_{\mathrm{in}} := \{(y, v) \in \partial\Omega \times S^{d-1} : v \cdot \nu(y) < 0\}$ satisfying $\Psi \circ \kappa = \beta^{-1} \circ \Psi$, where $\beta$ is the interior billiard map. Consequently, $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$ in all $d \ge 2$ by [Vor94] and $\mathrm{Vol}_2(\mathcal{P}'_4) = 0$ in $d = 2$ by [GK12].*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: PROVED
-->

*Proof of Theorem 2.* Part (1) is the coherent-state frame of Gell-Redman and Ingremeau [GRI19], with $k_0(\Omega) \ge 16$ determined by the geometry of $\partial\Omega$. Part (2) follows from Melrose-Sjöstrand propagation of singularities for the Neumann boundary value problem [MS78, MS82] combined with Vainberg's high-frequency nontrapping resolvent estimate [Vai75] (see also [LSW21]); the $L^2 \to H^1$ bound follows from the $L^2 \to L^2$ bound $C k^{-1}$ via $\|\nabla(\chi u)\|_{L^2}^2 = \mathrm{Re}\langle (-\Delta - k^2)(\chi u), \chi u \rangle + k^2\|\chi u\|_{L^2}^2$.

For Part (3), let $z \in (T^* S^{d-1} \setminus \mathcal{I}) \setminus G_{\varepsilon_0}$. Because $L(z)$ misses $\overline{\Omega}$ by distance $\ge c\varepsilon_0 > 0$, non-stationary phase in $v_z^{\mathrm{inc}} = F_0(k)^*\phi_z$ gives $g_z := -\partial_\nu v_z^{\mathrm{inc}}|_{\partial\Omega}$ with $\|g_z\|_{H^s(\partial\Omega)} \le C_{M,s,\varepsilon_0} k^{-M}(1 + |\eta|)^{-M}$ for all $M, s \ge 0$. Lifting $g_z$ via a continuous right inverse of $\tau_1$ to $w_z \in C_c^\infty(\overline{\Omega^c})$ supported in $\{\chi_0 = 1\}$ with $\|w_z\|_{H^2(\Omega^c)} \le C\|g_z\|_{H^{1/2}(\partial\Omega)}$, we have $v_z^{\mathrm{sc}} = w_z - R_{\mathrm{ext}}^N(k^2 + i0)((-\Delta - k^2)w_z)$, so Part (2) yields $\|\chi_0 v_z^{\mathrm{sc}}\|_{H^1(\Omega^c)} \le C'_{M,\varepsilon_0} k^{-M}(1 + |\eta|)^{-M}$. Extracting the far-field pattern using the bound $\|F_0(k)\chi_0\|_{L^2 \to L^2(S^{d-1})} \le C k^{-1/2}$ proved below establishes Part (3).

For Part (4), fix compact $K' \subset \mathcal{I}_1$ and $N := 4$. By compactness of $K' \subset \mathcal{I}_1$, there exist $c_{K'}, d_{K'} > 0$ such that for all $z = (\omega, \eta) \in K'$, $\omega \cdot \nu(y_-(z)) \le -c_{K'} < 0$ and the reflected ray $\gamma_{\mathrm{ref}}(t) = y_-(z) + t\omega'$ ($t > 0$) stays at distance $\ge d_{K'}\min(t, 1)$ from $\overline{\Omega}$. Fix $B_{R_0} \supset \overline{\Omega}$ and $\chi_1 \in C_c^\infty(\mathbb{R}^d)$ with $\chi_1 \equiv 1$ on $B_{R_0}$.

1. *Reflected complex phase:* Near $y_-(z)$, the incoming Herglotz wave $v_z^{\mathrm{inc}} = F_0(k)^*\phi_z$ is a Ralston Gaussian beam [Ral82] along $\gamma_{\mathrm{in}}(t) = y_-(z) + t\omega$ with complex phase $\psi_{\mathrm{in}}$ ($\nabla\psi_{\mathrm{in}}(y_-(z)) = \omega$, $\mathrm{Im} D^2\psi_{\mathrm{in}}(y_-(z))|_{\omega^\perp} = I > 0$) and amplitude $\sum_{j=0}^N k^{-j} a_j^{\mathrm{in}}$. Along $\gamma_{\mathrm{ref}}(t)$, construct the order-$(2N + 2)$ complex-phase jet $\psi_{\mathrm{ref}}$ solving $|\nabla\psi_{\mathrm{ref}}|^2 - 1 = O(|x - \gamma_{\mathrm{ref}}(t)|^{2N+3})$ with $\psi_{\mathrm{ref}}|_{\partial\Omega} = \psi_{\mathrm{in}}|_{\partial\Omega}$ to tangential order $2N + 2$ and $\partial_\nu \psi_{\mathrm{ref}}(y_-(z)) = \omega' \cdot \nu(y_-(z)) \ge c_{K'} > 0$. At second order, $\mathrm{Im} M_{\mathrm{ref}}(0)|_{(\omega')^\perp} \ge c_1(K') I > 0$, and the free-space Riccati ODE $\dot M_{\mathrm{ref}} + M_{\mathrm{ref}}^2 = 0$ has exact global solution $M_{\mathrm{ref}}(t) = M_{\mathrm{ref}}(0)(I + t M_{\mathrm{ref}}(0))^{-1}$ with $\mathrm{Im} M_{\mathrm{ref}}(t) > 0$ for all $t \ge 0$ (zero caustics and zero Maslov phase jump at non-glancing reflection). Higher jets solve linear ODEs along $\gamma_{\mathrm{ref}}$ on $[0, 2R_0]$.

2. *Higher-order transport and boundary residual:* Set
$$v_z^{\mathrm{ref},N}(x) := \chi_{\mathrm{tube}}(x)\, e^{ik\psi_{\mathrm{ref}}(x)} \sum_{j=0}^N k^{-j} a_j^{\mathrm{ref}}(x),$$
where $\chi_{\mathrm{tube}} = 1$ for $|x - \gamma_{\mathrm{ref}}(t)| \le \delta_{K'}$ and $0$ outside $2\delta_{K'}$. Solving the recursive transport ODEs
$$(2\nabla\psi_{\mathrm{ref}} \cdot \nabla + \Delta\psi_{\mathrm{ref}}) a_j^{\mathrm{ref}} = i\Delta a_{j-1}^{\mathrm{ref}} + O(|x - \gamma_{\mathrm{ref}}|^{2(N-j)+1})$$
with initial boundary jets canceling $\partial_\nu(v_z^{\mathrm{inc}} + v_z^{\mathrm{ref},N})|_{\partial\Omega}$ power-by-power forces $a_0^{\mathrm{ref}}(y_-(z)) = +a_0^{\mathrm{in}}(y_-(z))$ at leading order (deriving the exact $+1$ Neumann reflection sign, opposite to Dirichlet's $-1$). Gaussian localization $|x - \gamma_{\mathrm{ref}}|^m e^{-ck|x - \gamma_{\mathrm{ref}}|^2} \le C_m k^{-m/2}$ yields
$$\|(-\Delta - k^2) v_z^{\mathrm{ref},N}\|_{L^2(B_{2R_0})} \le C_{K'} k^{-N}, \qquad \|\partial_\nu(v_z^{\mathrm{inc}} + v_z^{\mathrm{ref},N})\|_{H^{1/2}(\partial\Omega)} \le C_{K'} k^{1/2 - N}.$$

3. *Global outgoing parametrix and $O(k^{-2})$ far-field error:* Define $v_z^{\mathrm{para}} := \chi_1 v_z^{\mathrm{ref},N} - R_0(k^2 + i0)([-\Delta, \chi_1] v_z^{\mathrm{ref},N})$. Then $(-\Delta - k^2)v_z^{\mathrm{para}} = \chi_1(-\Delta - k^2)v_z^{\mathrm{ref},N} =: f_z^{\mathrm{int}}$ with $\|f_z^{\mathrm{int}}\|_{L^2} \le C_{K'} k^{-N}$. On $\mathrm{supp}(\nabla\chi_1) \subset \Omega^c \setminus B_{R_0}$, the phase gradient $\nabla_y(|x - y| + \psi_{\mathrm{ref}}(y)) = \frac{y-x}{|y-x|} + \omega' + O(\delta_{K'})$ has length $\ge \sqrt{2}$ for $x \in \partial\Omega$ since $(y - x) \cdot \omega' > 0$, so $R_0(k^2 + i0)([-\Delta, \chi_1] v_z^{\mathrm{ref},N})$ has $O_{K'}(k^{-\infty})$ normal derivative on $\partial\Omega$. Thus $r_z := -\partial_\nu(v_z^{\mathrm{inc}} + v_z^{\mathrm{para}})|_{\partial\Omega}$ satisfies $\|r_z\|_{H^{1/2}(\partial\Omega)} \le C_{K'} k^{1/2 - N}$. Lifting $r_z$ to $w_z \in C_c^\infty(\overline{\Omega^c} \cap B_{R_0})$ and applying Part (2) to $e_z := v_z^{\mathrm{sc}} - v_z^{\mathrm{para}} = w_z - R_{\mathrm{ext}}^N(k^2 + i0)(f_z^{\mathrm{int}} + (-\Delta - k^2)w_z)$ yields $\|\chi_0 e_z\|_{H^1(\Omega^c)} \le C_{K'} k^{5/2 - N}$. Extracting the far-field pattern via $(1 - \chi_2)e_z = R_0(k^2 + i0)([\Delta, \chi_2]e_z - (1 - \chi_2)f_z^{\mathrm{int}})$ and using $\|F_0(k)\chi_0\|_{L^2 \to L^2(S^{d-1})} \le C k^{-1/2}$ (from $\pi\|F_0(k)\chi_0 u\|^2 = \langle \mathrm{Im} R_0(k^2 + i0)\chi_0 u, \chi_0 u \rangle \le C k^{-1}\|\chi_0 u\|^2$) gives
$$\begin{aligned}
\|\mathrm{FF}(e_z)\|_{L^2(S^{d-1})} &\;\le\; C k^{-1/2}\big(\|\chi_0 e_z\|_{H^1(\Omega^c)} + \|f_z^{\mathrm{int}}\|_{L^2(\Omega^c)}\big) \\
&\;\le\; C_{K'} k^{2 - N} \;=\; O_{K'}(k^{-2}) \qquad (N = 4).
\end{aligned}$$

4. *Squeezed Gaussian beam on $S^{d-1}$, iteration, and non-stationary overlap:* By stationary phase along $\gamma_{\mathrm{ref}}$, the far-field pattern of $v_z^{\mathrm{para}}$ is a squeezed Gaussian beam $\psi_z^{(1)} \in L^2(S^{d-1})$ centered at $\kappa(z)$ with $\mathrm{Im} M_1(z) \ge c_2(K') I > 0$ and $S_N(k)\phi_z = \psi_z^{(1)} + O_{K'}(k^{-2})$. Iterating $m$ times ($1 \le m \le p$) over the compact set $K' := \bigcup_{j=0}^{p-1} \kappa^j(K) \subset \mathcal{I}_1$ with unitarity $\|S_N(k)\| = 1$ yields $S_N(k)^m \phi_z = \psi_z^{(m)} + O_K(k^{-2})$ with $\psi_z^{(m)}$ centered at $z_m := \kappa^m(z) = (\omega_m, \eta_m)$ and $\mathrm{Im} M_m(z) \ge c_K I > 0$. Because $K \subset \mathcal{G}_p$ is compact and disjoint from $\mathcal{P}'_m$, $\delta_K := \min_{1 \le m \le p} \inf_{z \in K} \mathrm{dist}(z, z_m) > 0$. In local geodesic coordinates $u$ on $S^{d-1}$, the overlap integral takes the Gaussian-beam form
$$\langle \phi_z, \psi_z^{(m)} \rangle \;=\; \left(\frac{k}{\pi}\right)^{(d-1)/2} \int_{S^{d-1}} a_{z,m}(u, k)\,\exp\!\Big(i k\,\Phi_{z,m}(u)\Big)\,du,$$
whose complex phase $\Phi_{z,m}(u) := \psi_{\mathrm{beam}}^{(m)}(u) - \overline{\psi_{\mathrm{beam}}^{(0)}(u)}$ satisfies $\mathrm{Im} D^2\Phi_{z,m} = \mathrm{Im}(M_0(z) + M_m(z)) \ge (1 + c_K) I > 0$ uniformly on the overlap chart, so $\mathrm{Im}\Phi_{z,m}(u) \ge \frac{1}{2}|u - \omega|^2 + \frac{c_K}{2}|u - \omega_m|^2$. When $|\omega - \omega_m| \ge \frac{1}{2}\delta_K$, the triangle inequality gives $\mathrm{Im}\Phi_{z,m}(u) \ge c''_K \delta_K^2$ everywhere; when $|\omega - \omega_m| < \frac{1}{2}\delta_K$, the impact parameters satisfy $|\eta - \eta_m| \ge \frac{1}{2}\delta_K$, so at any point where $|u - \omega| + |u - \omega_m|$ is small the real phase gradient $\nabla_u \mathrm{Re}\Phi_{z,m}(u) = (\eta_m - \eta) + O(|u - \omega| + |u - \omega_m|)$ stays bounded below by $c'''_K \delta_K$. Combining both regimes yields $|\nabla_u \mathrm{Re}\Phi_{z,m}| + \mathrm{Im}\Phi_{z,m} \ge c'_K \delta_K^2 > 0$ everywhere on $S^{d-1}$. Integration by parts (non-stationary phase for complex phases with strictly positive imaginary Hessian) gives $|\langle \phi_z, \psi_z^{(m)} \rangle| = O_K(k^{-\infty})$ uniformly on $K$, whence $|\langle \phi_z, S_N(k)^m \phi_z \rangle| \le C_K k^{-2}$.

For Part (5)(a), $\omega \cdot \nu(y_-(z)) < 0$ forces $\omega' \neq \omega$ ($\mathcal{P}'_1 = \emptyset$), and $\kappa^2(z) = z$ forces normal incidence $\omega = -\nu(y_-(z))$, a $(d - 1)$-dimensional submanifold of the $(2d - 2)$-dimensional manifold $T^* S^{d-1}$ ($d - 1 < 2d - 2$ for all $d \ge 2$), so $\mathrm{Vol}_{2d-2}(\mathcal{P}'_2) = 0$. For Part (5)(b), on a smooth convex domain $\Omega$, $\Psi(\omega, \eta) = (y_-(\omega, \eta), \omega)$ is a global diffeomorphism from $\mathcal{I}^\circ$ onto $\mathcal{B}_{\mathrm{in}}$ with Jacobian $|\omega \cdot \nu(y)|$ (Santaló's formula [San76]). Given $(y, v) \in \mathcal{B}_{\mathrm{in}}$ and $z = \Psi^{-1}(y, v)$, exterior reflection sends $v$ to $v_{\mathrm{arr}} := v - 2(v \cdot \nu(y))\nu(y)$. Because $\Omega$ is convex and $v_{\mathrm{arr}} \cdot \nu(y) > 0$, the directed line $L(\kappa(z)) = \{y + t v_{\mathrm{arr}}\}$ first enters $\Omega$ at the backward interior hit $y_- = y - \ell' v_{\mathrm{arr}}$, so $\Psi(\kappa(\Psi^{-1}(y, v))) = (y_-, v_{\mathrm{arr}}) = \beta^{-1}(y, v)$. Thus $\mathcal{P}'_m \cap \mathcal{I}^\circ = \Psi^{-1}(\mathrm{Fix}(\beta^m))$, and [Vor94] ($m = 3$, all $d \ge 2$) together with [GK12] ($m = 4$, $d = 2$) completes the proof. $\square$

**Remark 2 (Why Degree $N \ge 3$ Is Kept Conditional on General Non-Convex Domains).** For non-convex $\Omega$, a fixed point of $\kappa^3$ defines a virtual specular triangle whose chords may exit $\Omega$. Extending [Vor94] or [GK12] from interior billiards to exterior virtual specular polygons requires a dedicated germ-transversality analysis. Accordingly, every unconditional non-convex theorem in this paper stays at degree $N = 2$ (zero periodic-orbit theorems), and degree $N = 3$ non-convex upgrades are stated explicitly conditional on the hypothesis that $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$.

# Minorants, Tiered Bounds, and Main Theorems {#sec.thm3}

We first construct and certify three explicit trigonometric minorants of the sawtooth $\{x\}$ on $[0, 1)$, then combine them with Theorems 1 and 2 via a tiered-harmonic unitarity bound and an exact symplectic single-bounce shadow reduction.

## Certified Rational Minorants and Floors {#sec.minorants}

The first minorant trades a small fraction of Vaaler's degree-3 mean ($\frac{17}{50} = 0.34$ vs $\frac{3}{8} = 0.375$) to obtain strict global non-negativity $P_3^{+,\mathrm{rat}}(x) \ge 0$ everywhere.

```{=latex}
\begin{lemma}[Pure Non-Negative Degree-3 Rational Minorant $P_3^{+,\mathrm{rat}}$]\label{lem:31}
```

*Define the $1$-periodic degree-$3$ trigonometric polynomial ($t := 2\pi x$)*
$$P_3^{+,\mathrm{rat}}(x) := \big(1 - \cos t\big)\!\left(\frac{12}{25} + \frac{7}{25}\cos t + \frac{1}{25}\cos 2t - \frac{23}{100}\sin t - \frac{9}{100}\sin 2t\right).$$
*Then:*

*1. (Fourier Expansion and Harmonic Bounds.) $P_3^{+,\mathrm{rat}}(x) = \frac{17}{50} - \big(\frac{11}{50}\cos t + \frac{37}{200}\sin t + \frac{1}{10}\cos 2t - \frac{1}{40}\sin 2t + \frac{1}{50}\cos 3t - \frac{9}{200}\sin 3t\big)$, with mean $\bar P_3^{+,\mathrm{rat}} = \frac{17}{50} > \frac{1}{3}$, double zero $P_3^{+,\mathrm{rat}}(0) = (P_3^{+,\mathrm{rat}})'(0) = 0$, and harmonic amplitudes $r_2 = \frac{\sqrt{17}}{40} < \frac{33}{320}$, $r_3 = \frac{\sqrt{97}}{200} < \frac{197}{4000}$, and $c_1 := \frac{17}{50} - \frac{33}{320} - \frac{197}{4000} = \frac{1501}{8000} > 0$.*

*2. (Global Non-Negativity.) The second factor satisfies $R_2(t) \ge \frac{1}{100} > 0$ for all $t \in \mathbb{R}$, hence $P_3^{+,\mathrm{rat}}(x) \ge 0$ everywhere.*

*3. (Sawtooth Minorant.) For all $x \in [0, 1)$, $P_3^{+,\mathrm{rat}}(x) \le x$, with strict inequality on $(0, 1)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-31
label: PROVED
-->

*Proof of Lemma 2.* Part (1) is an exact product-to-sum identity. For Part (2), Cauchy-Schwarz yields $(28\cos t - 23\sin t)^2 \le 1313 < 37^2$ and $(4\cos 2t - 9\sin 2t)^2 \le 97 < 10^2$, so $100 R_2(t) \ge 48 - 37 - 10 = 1$. For Part (3), let $g_3(t) := \frac{t}{2\pi} - P_3^{+,\mathrm{rat}}(t/(2\pi))$ on $[0, 2\pi]$. Then $g_3(0) = 0$, $g_3(2\pi) = 1$, $g_3'(0) = \frac{1}{2\pi} > 0$, $g_3'(t)$ has at most $6$ zeros on $[0, 2\pi)$ (since $e^{3it}g_3'(t)$ is a degree-$6$ polynomial in $e^{it}$), and $|g_3'''(t)| \le r_1 + 8 r_2 + 27 r_3 < \frac{9779}{4000} < \frac{5}{2} =: M_3$. On the three disjoint anchor intervals $[t_j - \delta_j, t_j + \delta_j] \subset (0, 2\pi)$ with $(t_1, \delta_1, \kappa_1) = (\frac{21}{25}, \frac{1}{50}, \frac{19}{100})$, $(t_2, \delta_2, \kappa_2) = (\frac{68}{25}, \frac{1}{20}, \frac{9}{100})$, and $(t_3, \delta_3, \kappa_3) = (\frac{17}{4}, \frac{1}{20}, \frac{7}{20})$, exact rational alternating-Taylor enclosures (independently checked by the exact-rational verifier in Section 6.1 and in Lean 4) verify $g_3''(t_j) - M_3\delta_j \ge \kappa_j > 0$, $|g_3'(t_j)| < \kappa_j \delta_j$, and $g_3(t_j) - g_3'(t_j)^2/(2\kappa_j) > 0$ ($\ge 7.636 \times 10^{-5}$, $\ge 4.112 \times 10^{-3}$, and $\ge 3.978 \times 10^{-3}$). Thus $g_3'$ changes sign across each of the three intervals, accounting for all $6$ zeros of $g_3'$ on $[0, 2\pi)$ by the intermediate value theorem; every local minimum lies inside one of the three anchor intervals, where $g_3(t) \ge g_3(t_j) - g_3'(t_j)^2/(2\kappa_j) > 0$ by Taylor's theorem. $\square$

For zero-periodic-orbit theorems ($N = 2$), a degree-2 three-term rational minorant minimizes the penalty on both the multi-bounce complement and the second-tier harmonic.

```{=latex}
\begin{lemma}[Three-Term Degree-2 Small-Floor Witness $P_2^{\mathrm{fl,rat}}$]\label{lem:32}
```

*Define the three-term degree-$2$ rational minorant ($t := 2\pi x$, $b_2 = 0$)*
$$P_2^{\mathrm{fl,rat}}(x) := \frac{28}{125}(1 - \cos t) + \frac{13}{125}(1 - \cos 2t) - \frac{24}{125}\sin t.$$
*Then: (1) $\bar P_2^{\mathrm{fl,rat}} = \frac{41}{125} = 0.328$, $P_2^{\mathrm{fl,rat}}(0) = 0$, $r_2 = \frac{13}{125} = 0.104$, and $c_1 = \frac{28}{125} > -\frac{18}{625}$; (2) for all $c = \cos t$, $s = \sin t$ with $c^2 + s^2 = 1$,*
$$P_2^{\mathrm{fl,rat}}(x) + \frac{18}{625} \;=\; \frac{8}{25}\left(s - \frac{3}{10}\right)^2 + \frac{14}{125}(1 - c)^2 \;\ge\; 0,$$
*so $P_2^{\mathrm{fl,rat}}$ has global floor bounded below by $-\frac{18}{625} = -0.0288$ (numerical minimum $\approx -0.028570$); and (3) $P_2^{\mathrm{fl,rat}}(x) \le x$ for all $x \in [0, 1)$, strictly on $(0, 1)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-32
label: PROVED
-->

*Proof of Lemma 3.* Parts (1) and (2) are exact identities on $c^2 + s^2 = 1$. Part (3) follows by the same anchor-interval argument on $g_2(t) := \frac{t}{2\pi} - P_2^{\mathrm{fl,rat}}(t/(2\pi))$ (at most $4$ zeros of $g_2'$ on $[0, 2\pi)$), using $|g_2'''(t)| < \frac{141}{125} < \frac{6}{5}$ and the two anchor intervals $(s_1, \delta_1, \kappa_1) = (\frac{37}{20}, \frac{1}{20}, \frac{4}{25})$ and $(s_2, \delta_2, \kappa_2) = (4, \frac{1}{20}, \frac{29}{100})$, where $g_2 \ge 1.062 \times 10^{-3}$ and $g_2 \ge 1.753 \times 10^{-3}$. $\square$

We also record Vaaler's extremal degree-$N$ minorant $P_N^{\mathrm{V}}(x) := \frac{1}{2} + B_N^*(x)$ [Vaa85, Theorem 18], where $B_N^*(x) \le \{x\} - \frac{1}{2}$ has $B_N^*(0) = -\frac{1}{2}$ and mean $-\frac{1}{2(N+1)}$, together with an explicit degree-$3$ sum-of-squares floor.

```{=latex}
\begin{lemma}[Vaaler $P_N^{\mathrm{V}}$ Normalization and Degree-3 Sum-of-Squares Floor]\label{lem:33}
```

*For every integer $N \ge 1$, Vaaler's shifted extremal minorant $P_N^{\mathrm{V}}(x) := \sum_{p=1}^N \frac{1}{N+1}(1 - \frac{p}{N+1})(1 - \cos 2\pi p x) - \sum_{p=1}^N \frac{1}{\pi p}\hat J(\frac{p}{N+1})\sin 2\pi p x$ (with $\hat J(u) := \pi u(1 - u)\cot(\pi u) + u$) satisfies $P_N^{\mathrm{V}}(0) = 0$, $P_N^{\mathrm{V}}(x) \le \{x\}$ on $[0, 1)$, and mean $\bar P_N^{\mathrm{V}} = \frac{N}{2(N+1)}$. For $N = 3$ ($t := 2\pi x$),*
$$\begin{aligned}
P_3^{\mathrm{V}}(x) &= \frac{3}{16}(1 - \cos t) + \frac{1}{8}(1 - \cos 2t) + \frac{1}{16}(1 - \cos 3t) \\
&\quad - \left(\frac{1}{4\pi} + \frac{3}{16}\right)\sin t - \frac{1}{4\pi}\sin 2t - \left(\frac{1}{4\pi} - \frac{1}{16}\right)\sin 3t
\end{aligned}$$
*has mean $\frac{3}{8}$, harmonic amplitudes $r_2^{\mathrm{V}} < \frac{149}{1000}$ and $r_3^{\mathrm{V}} < \frac{13}{200}$, and global lower floor bounded below by $-\frac{9}{100}$. For $N = 4$, $\bar P_4^{\mathrm{V}} = \frac{2}{5}$ and $4\bar P_4^{\mathrm{V}} - 1 = \frac{3}{5}$. For every $\lambda \in [0, 1]$, the Pareto convex combination $P_3^{(\lambda)} := (1 - \lambda)P_3^{+,\mathrm{rat}} + \lambda P_3^{\mathrm{V}}$ satisfies $-\frac{9}{100}\lambda \le P_3^{(\lambda)}(x) \le \{x\}$ with mean $\frac{17}{50} + \frac{7}{200}\lambda$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-33
label: PROVED
-->

*Proof of Lemma 4.* Setting $p_0 := \frac{199}{2500}$ ($|\frac{1}{4\pi} - p_0| < \frac{3}{10^5}$) and $q_r(e^{it}) := \frac{29}{500} + (\frac{39}{250} + \frac{9}{500}i)e^{it} + (\frac{163}{500} + \frac{13}{100}i)e^{2it} + (-\frac{67}{125} + \frac{73}{500}i)e^{3it}$, exact expansion gives $P_3^{\mathrm{V,rat}}(t) + \frac{9}{100} - |q_r(e^{it})|^2 \ge \frac{71}{50000} > \frac{9}{100000} \ge 3|\frac{1}{4\pi} - p_0|$, proving $P_3^{\mathrm{V}}(x) \ge -\frac{9}{100}$ for all $x \in \mathbb{R}$. $\square$

Figure 1 compares the three minorants $P_2^{\mathrm{fl,rat}}$, $P_3^{+,\mathrm{rat}}$, and $P_3^{\mathrm{V}}$ against the sawtooth $\{x\}$ and displays the certified positive gaps $g_3(t)$ and $g_2(t)$ at all five Taylor anchor points.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_minorants_and_gaps.pdf}
\caption{Degree-2 and degree-3 trigonometric minorants of the sawtooth $\{x\}$ and their certified positive gaps. (a) Comparison of Vaaler $P_3^{\mathrm{V}}$ (dashed crimson, mean $3/8$, negative trough shaded coral $> -9/100$), pure non-negative $P_3^{+,\mathrm{rat}}$ (solid teal, mean $17/50$, $\ge 0$ everywhere), and zero-periodic-orbit $P_2^{\mathrm{fl,rat}}$ (dash-dotted amber, mean $41/125$, exact two-square floor $\ge -18/625$) against $\{x\}$ (navy). (b) Strictly positive gaps $g_3(t) = t/(2\pi) - P_3^{+,\mathrm{rat}}(t/(2\pi))$ (teal) and $g_2(t) = t/(2\pi) - P_2^{\mathrm{fl,rat}}(t/(2\pi))$ (amber) on $[0, 2\pi]$, marking the three anchor intervals of Lemma 2 ($t_1 = 21/25$, $t_2 = 68/25$, $t_3 = 17/4$) and the two anchor intervals of Lemma 3 ($s_1 = 37/20$, $s_2 = 4$).}
\end{figure}

As Figure 1 illustrates, trading the degree-3 Vaaler trough for the tiny two-square floor $-\frac{18}{625}$ of $P_2^{\mathrm{fl,rat}}$ (at degree $N = 2$, requiring zero periodic-orbit theorems) or zero trough in $P_3^{+,\mathrm{rat}}$ leaves strict positive separation from $\{x\}$ across every critical-point anchor interval.

## Tiered Unitarity Bound and Symplectic Reduction {#sec.tiered}

We now assemble the coherent-state trace lower bound for any degree-$N$ minorant $P_N$ by applying Theorem 2(4) up to the highest bounce tier $j$ available on each stratum $\mathcal{G}_j \setminus \mathcal{G}_{j+1}$ and bounding the remaining harmonics $p > j$ solely by unitarity $\|S_\bullet(k)\| = 1$.

```{=latex}
\begin{theorem}[Tiered-Harmonic Unitarity Trace Lower Bound]\label{thm:34}
```

*Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a smooth bounded exterior-nontrapping domain, fix $N \in \{2, 3, 4\}$, and assume that $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$ for all $1 \le p \le N$ (which holds unconditionally for $N = 2$ on every smooth domain, for $N = 3$ on every smooth convex domain in $d \ge 2$, and for $N = 4$ on every smooth convex domain in $d = 2$ by Theorem 2(5)). Let $P_N(x) = \mu_0 - \sum_{p=1}^N (a_p \cos 2\pi p x + b_p \sin 2\pi p x) \le \{x\}$ be a degree-$N$ minorant with $P_N(0) = 0$, global floor bounded below by $-m$ ($m \ge 0$), and harmonic amplitudes $r_p := \sqrt{a_p^2 + b_p^2}$ satisfying $c_1 := \mu_0 - \sum_{p=2}^N r_p \ge -m$. Let $Q_{N,\bullet}(k) := P_N(\pm\Theta^\bullet(k)/(2\pi))$ ($\bullet \in \{N, D\}$, with $+$ for Neumann and $-$ for Dirichlet). Then as $k \to \infty$,*
$$\begin{aligned}
\frac{\mathrm{Tr}\big(Q_{N,\bullet}(k)\big)}{4 B_d(\Omega, k^2)} &\;\ge\; L_N(\Omega; P_N) - o(1), \\
L_N(\Omega; P_N) &:=\; \mu_0\,\rho^{(1)}(\Omega) - \sum_{p=2}^N r_p\big(\rho^{(1)}(\Omega) - \rho^{(p)}(\Omega)\big) - m\big(\rho(\Omega) - \rho^{(1)}(\Omega)\big).
\end{aligned}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-34
label: PROVED
-->

*Proof of Theorem 3.* Fix $N \in \{2, 3, 4\}$ first. Because $P_N(0) = 0$, we have $\mu_0 = \sum_{p=1}^N a_p$, so
$$Q_{N,\bullet}(k) \;=\; -\sum_{p=1}^N \mathrm{Re}_{\mathrm{op}}\!\Big((a_p \mp i b_p)\big(S_\bullet(k)^p - I\big)\Big).$$
Since $S_\bullet(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ and $S_\bullet(k)^p - I = (S_\bullet(k) - I)\sum_{q=0}^{p-1} S_\bullet(k)^q \in \mathfrak{S}_1$, every summand is individually trace-class. Applying Theorem 2(1) yields $\mathrm{Tr}(Q_{N,\bullet}(k)) = c_k \int_{T^* S^{d-1}} \langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle\,dz$.

Fix $\varepsilon_0 > 0$, set $G_{\varepsilon_0} := \{z \in T^* S^{d-1} : \mathrm{dist}(z, \partial\mathcal{I}) < \varepsilon_0\}$ and $\mathcal{E}_{\varepsilon_0} := (T^* S^{d-1} \setminus \mathcal{I}) \setminus G_{\varepsilon_0}$, and for each $1 \le j \le N$ (with $\mathcal{G}_{N+1} := \emptyset$) choose a compact subset $K_j \subset (\mathcal{G}_j \setminus \mathcal{G}_{j+1}) \setminus G_{\varepsilon_0}$. Partition $T^* S^{d-1}$ into $\mathcal{E}_{\varepsilon_0}$, $G_{\varepsilon_0}$, $K_1, \dots, K_N$, and the interior remainder $R := \mathcal{I} \setminus (G_{\varepsilon_0} \cup \bigcup_{j=1}^N K_j)$.

1. *Deep exterior $\mathcal{E}_{\varepsilon_0}$:* Using $\|(S_\bullet(k)^p - I)\phi_z\| \le p\|(S_\bullet(k) - I)\phi_z\|$ together with Theorem 2(3) (and for Dirichlet, [BSW16, Theorem 1.1] plugged into the identical boundary lift) with $M = 2d + 2$, the integral over $\mathcal{E}_{\varepsilon_0}$ is $O_{\varepsilon_0}(k^{-(d+3)}) = o_{\varepsilon_0}(k^{d-1})$.
2. *Glancing collar $G_{\varepsilon_0}$ and remainder $R$:* Because $P_N(x) \ge -m$ everywhere, $Q_{N,\bullet}(k) \ge -m I$ as a self-adjoint operator on $L^2(S^{d-1})$. Since $\|\phi_z\|_{L^2} = 1$, $\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle \ge -m$ pointwise on both $R$ and $G_{\varepsilon_0}$.
3. *Compact strata $K_j$ ($1 \le j \le N$):* With $N$ fixed, take the finite maximum $k_0^* := \max_{1 \le j \le N} k_0(K_j)$ and $C^*_{K_j} := \max_{1 \le p \le j} C_{K_j, p}$ over the finitely many Theorem 2(4) remainders ($1 \le p \le j \le N$). For all $k \ge k_0^*$ and $z \in K_j$, $|\langle \phi_z, S_\bullet(k)^p \phi_z \rangle| \le C^*_{K_j} k^{-2}$ for $1 \le p \le j$, while unitarity $\|S_\bullet(k)\| = 1$ gives $|\langle \phi_z, S_\bullet(k)^p \phi_z \rangle| \le 1$ for $j + 1 \le p \le N$. Hence uniformly on $K_j$,
$$\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle \;\ge\; c_j - C'_{K_j} k^{-2}, \qquad c_j := \mu_0 - \sum_{p=j+1}^N r_p.$$

Integrating over the five regions, dividing by $4 B_d(\Omega, k^2) = (\frac{k}{2\pi})^{d-1}\omega_{d-1}|\partial\Omega|$, and taking $\liminf_{k \to \infty}$ first at fixed $\varepsilon_0$ and fixed $K_1, \dots, K_N$ gives
$$\liminf_{k \to \infty} \frac{\mathrm{Tr}(Q_{N,\bullet}(k))}{4 B_d(\Omega, k^2)} \;\ge\; \frac{1}{\omega_{d-1}|\partial\Omega|}\left[\sum_{j=1}^N c_j \mathrm{Vol}(K_j) - m\,\mathrm{Vol}(R) - m\,\mathrm{Vol}(G_{\varepsilon_0})\right].$$
Letting $K_j \uparrow (\mathcal{G}_j \setminus \mathcal{G}_{j+1}) \setminus G_{\varepsilon_0}$ along an increasing compact exhaustion and then letting $\varepsilon_0 \downarrow 0$ (using $\mathrm{Vol}(G_{\varepsilon_0}) \to 0$ since $\partial\mathcal{I} \subset \Sigma_{\mathrm{glanc}}$ has measure zero, and $\mathrm{Vol}(\mathcal{G}_j) = \mathrm{Vol}(\mathcal{I}_j) = \omega_{d-1}|\partial\Omega|\,\rho^{(j)}(\Omega)$ by hypothesis), summation by parts yields
$$c_N \rho^{(N)} + \sum_{j=1}^{N-1} c_j\big(\rho^{(j)} - \rho^{(j+1)}\big) - m\big(\rho - \rho^{(1)}\big) \;=\; \mu_0 \rho^{(1)} - \sum_{p=2}^N r_p\big(\rho^{(1)} - \rho^{(p)}\big) - m\big(\rho - \rho^{(1)}\big). \quad \square$$

Remarkably, Liouville measure preservation of $\kappa$ eliminates the two-step ratio $\rho^{(2)}$ completely in favor of the single-bounce escape ratio $\rho^{(1)}$.

```{=latex}
\begin{lemma}[Symplectic Single-Bounce Reduction and Hull-Contact Criterion]\label{lem:35a}
```

*Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open $C^\infty$ domain. Then:*

*1. (Exact Symplectic Inclusion.) $\kappa(\mathcal{I}_1) \subset \mathcal{I}$, and consequently*
$$\rho^{(1)}(\Omega) - \rho^{(2)}(\Omega) \;\le\; \rho(\Omega) - \rho^{(1)}(\Omega) \;\le\; 1 - \rho^{(1)}(\Omega).$$

*2. (Single-Parameter Zero-Periodic-Orbit Criterion.) For $P_2^{\mathrm{fl,rat}}$,*
$$L_2(\Omega; P_2^{\mathrm{fl,rat}}) \;\ge\; \frac{288}{625}\,\rho^{(1)}(\Omega) - \frac{83}{625},$$
*so $4 L_2(\Omega; P_2^{\mathrm{fl,rat}}) > 1$ whenever $\rho^{(1)}(\Omega) > \frac{319}{384} \approx 0.83073$.*

*3. (Analytic Hull-Contact Fraction Criterion.) Let $\partial\Omega_{\mathrm{conv}} := \partial\Omega \cap \partial\mathrm{conv}(\overline{\Omega})$ and $\alpha_{\mathrm{conv}}(\Omega) := \mathcal{H}^{d-1}(\partial\Omega_{\mathrm{conv}})/|\partial\Omega|$. Then $\rho^{(1)}(\Omega) \ge \alpha_{\mathrm{conv}}(\Omega)$. Hence every smooth exterior-nontrapping domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with hull-contact fraction $\alpha_{\mathrm{conv}}(\Omega) > \frac{319}{384}$ satisfies strict asymptotic Neumann Pólya with zero periodic-orbit theorems and zero numerical computation. In particular, this holds for shallow smooth radial graphs $r(\omega) = 1 - \varepsilon h(\omega)$ over $S^{d-1}$ ($h \in C^\infty(S^{d-1})$, $h \ge 0$, small support) whenever $\varepsilon > 0$ is small enough that $r(\omega) > 0$ (strictly star-shaped, hence exterior-nontrapping by Lemma 1) and the measured hull-contact fraction $\alpha_{\mathrm{conv}}(\Omega)$ exceeds $\frac{319}{384}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-35a
label: PROVED
-->

*Proof of Lemma 5.* For (1), let $z = (\omega, \eta) \in \mathcal{I}_1$. Because $\omega \cdot \nu(y_-(z)) < 0$, the reflected direction $\omega'$ satisfies $\omega' \cdot \nu(y_-(z)) = -\omega \cdot \nu(y_-(z)) > 0$, so $y_-(z) - \varepsilon\omega' \in \Omega$ for small $\varepsilon > 0$. Thus $L(\kappa(z))$ meets $\Omega$, proving $\kappa(\mathcal{I}_1) \subset \mathcal{I}$. Since $\mathcal{I}_2 = \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$, we have $\kappa(\mathcal{I}_1 \setminus \mathcal{I}_2) = \kappa(\mathcal{I}_1) \setminus \mathcal{I}_1 \subset \mathcal{I} \setminus \mathcal{I}_1$. Liouville measure preservation of $\kappa$ divided by $\omega_{d-1}|\partial\Omega|$ gives $\rho^{(1)} - \rho^{(2)} \le \rho - \rho^{(1)} \le 1 - \rho^{(1)}$. Substituting (1) into $L_2(\Omega; P_2^{\mathrm{fl,rat}}) = \frac{41}{125}\rho^{(1)} - \frac{13}{125}(\rho^{(1)} - \rho^{(2)}) - \frac{18}{625}(\rho - \rho^{(1)})$ gives (2), since $4 L_2 > 1 \iff 1152\rho^{(1)} > 957 \iff \rho^{(1)} > \frac{319}{384}$. For (3), every point $y \in \partial\Omega_{\mathrm{conv}}$ admits a supporting hyperplane separating $\Omega$ from the open exterior half-space $\{x : (x - y) \cdot \nu(y) > 0\}$, so every inward ray hitting $y$ enters from and reflects back into that open half-space. Santaló's formula gives $\mathrm{Vol}_{2d-2}(\mathcal{I}_1) \ge \omega_{d-1}\mathcal{H}^{d-1}(\partial\Omega_{\mathrm{conv}})$, proving $\rho^{(1)}(\Omega) \ge \alpha_{\mathrm{conv}}(\Omega)$. $\square$

## Main Spectral Theorems {#sec.main-theorems}

Combining Theorems 1, 2, and 3 with Lemmas 2-5 yields our main Neumann Pólya theorems for non-convex, weakly convex, and multiply-connected domains, as well as the unified Dirichlet corollary.

```{=latex}
\begin{theorem}[Asymptotic Neumann Pólya for Non-Convex Exterior-Nontrapping and Weakly Convex Domains]\label{thm:35}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$. Without Ivrii's periodic-billiard hypothesis:*

*1. (Unconditional Zero-Periodic-Orbit Tier, $P_2^{\mathrm{fl,rat}}$, all $d \ge 2$.)*
$$\begin{aligned}
N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) &+ \bigg(4\bigg[\frac{41}{125}\rho^{(1)} - \frac{13}{125}(\rho^{(1)} - \rho^{(2)}) \\
&\qquad - \frac{18}{625}(\rho - \rho^{(1)})\bigg] - 1\bigg) B_d(\Omega, k^2) + o(k^{d-1}),
\end{aligned}$$
*and by Lemma 5, $N_N(\Omega, k^2) \ge W_d(\Omega, k^2) + (4(\frac{288}{625}\rho^{(1)} - \frac{83}{625}) - 1) B_d(\Omega, k^2) + o(k^{d-1})$, giving strict asymptotic Neumann Pólya ($k \ge K_0(\Omega)$, non-effective) whenever*
$$\rho^{(1)}(\Omega) \;>\; \frac{319}{384} \;\approx\; 0.83073.$$

*2. (Conditional Degree-3 Non-Convex Upgrades.) Conditional on the hypothesis that $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$, Theorem 3 yields both the pure non-negative operator bound ($P_3^{+,\mathrm{rat}} \ge 0$)*
$$\begin{aligned}
N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) &+ \bigg(4\bigg[\frac{17}{50}\rho^{(1)} - \frac{33}{320}(\rho^{(1)} - \rho^{(2)}) \\
&\qquad - \frac{197}{4000}(\rho^{(1)} - \rho^{(3)})\bigg] - 1\bigg) B_d(\Omega, k^2) + o(k^{d-1})
\end{aligned}$$
*and the tiered Vaaler $P_3^{\mathrm{V}}$ bound*
$$\begin{aligned}
N_N(\Omega, k^2) &\;\ge\; W_d(\Omega, k^2) + \bigg(4\bigg[\frac{3}{8}\rho^{(1)} - \frac{149}{1000}(\rho^{(1)} - \rho^{(2)}) \\
&\qquad - \frac{13}{200}(\rho^{(1)} - \rho^{(3)}) - \frac{9}{100}(\rho - \rho^{(1)})\bigg] - 1\bigg) B_d(\Omega, k^2) + o(k^{d-1}).
\end{aligned}$$

*3. (Unconditional Smooth Weakly Convex Domains, $\rho = \rho^{(j)} = 1$.) For every bounded $C^\infty$ convex domain $\Omega \subset \mathbb{R}^d$ (flat boundary faces permitted), Theorem 2(5)(b) unconditionally yields $N_N(\Omega, k^2) \ge W_d(\Omega, k^2) + c_d B_d(\Omega, k^2) + o(k^{d-1})$ with $c_d = \frac{39}{125}$ (zero periodic-orbit input via $P_2^{\mathrm{fl,rat}}$), $c_d = \frac{1}{3}$ (zero periodic-orbit input via Vaaler $P_2^{\mathrm{V}}$), $c_d = \frac{9}{25}$ (via $P_3^{+,\mathrm{rat}}$ and [Vor94]), $c_d = \frac{1}{2}$ in all $d \ge 2$ (via Vaaler $P_3^{\mathrm{V}}$ and [Vor94]), and $c_2 = \frac{3}{5}$ in $d = 2$ (via Vaaler $P_4^{\mathrm{V}}$ and [GK12]). Here $P_2^{\mathrm{fl,rat}}$ is headlined in Part (1) because its small floor $-\frac{18}{625}$ optimizes the non-convex single-bounce threshold $\frac{319}{384}$, whereas on convex domains $\rho = \rho^{(j)} = 1$ eliminates the floor penalty so Vaaler's $P_2^{\mathrm{V}}$ achieves the sharper zero-periodic-orbit surplus $4(\frac{1}{3}) - 1 = \frac{1}{3}$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-35
label: PROVED
-->

*Proof of Theorem 4.* Parts (1) and (2) follow by combining Theorem 1(2)-(3) with Theorem 3 and Lemmas 2-5, while Part (3) follows by substituting $\rho = \rho^{(j)} = 1$ and the convex periodic-orbit measure-zero results of Theorem 2(5)(b). $\square$

Pairing the outer Neumann surpluses of Theorem 4 with variational Neumann bracketing extends strict asymptotic Neumann Pólya to non-circular multiply-connected smooth domains in every dimension $d \ge 2$, outside both the simply connected planar scope of [TW26b] and the concentric radial scope of [DS26, Li26].

```{=latex}
\begin{theorem}[Multiply-Connected Smooth Neumann Domains in All $d \ge 2$]\label{thm:36}
```

*Let $d \ge 2$, let $\Omega_{\mathrm{out}} \subset \mathbb{R}^d$ be any smooth bounded domain satisfying $N_N(\Omega_{\mathrm{out}}, k^2) \ge W_d(\Omega_{\mathrm{out}}, k^2) + c_{\mathrm{out}} B_d(\Omega_{\mathrm{out}}, k^2) + o(k^{d-1})$ with $c_{\mathrm{out}} > 0$ (for example, any domain covered by Theorem 4), and let $H_1, \dots, H_m \Subset \Omega_{\mathrm{out}}$ be pairwise disjoint smooth ($C^\infty$) bounded domains satisfying the two-term upper bound $N_N(H_i, k^2) \le W_d(H_i, k^2) + B_d(H_i, k^2) + o(k^{d-1})$ (for example, Euclidean balls, planar ellipses in $d = 2$ whose periodic billiard orbits have measure zero [Tab05], or any smooth Ivrii-admissible holes [Ivr80, SV97]). Set $\Omega := \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{H_i}$. Whenever*
$$\sum_{i=1}^m |\partial H_i| \;<\; c_{\mathrm{out}}\, |\partial\Omega_{\mathrm{out}}|,$$
*then $\Omega$ satisfies strict asymptotic Neumann Pólya:*
$$N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}| - \sum_{i=1}^m |\partial H_i|}{|\partial\Omega_{\mathrm{out}}| + \sum_{i=1}^m |\partial H_i|}\, B_d(\Omega, k^2) + o(k^{d-1}).$$
*Moreover, for arbitrary smooth hole shapes $\widetilde{H}_1, \dots, \widetilde{H}_m$ (with zero Ivrii hypothesis on either $\Omega_{\mathrm{out}}$ or the holes), the unconditional sharp Neumann Weyl remainder $N_N(\widetilde{H}_i, k^2) = W_d(\widetilde{H}_i, k^2) + O_{\widetilde{H}_i}(k^{d-1})$ [PTL81, Ivr80, SV97] implies that the punctured domain*
$$\Omega_\varepsilon \;:=\; \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{x_i + \varepsilon\widetilde{H}_i}$$
*satisfies strict asymptotic Neumann Pólya for all sufficiently small $\varepsilon > 0$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-36
label: PROVED
-->

*Proof of Theorem 5.* Variational Neumann bracketing $H^1(\Omega_{\mathrm{out}}) \subset H^1(\Omega) \oplus \bigoplus_{i=1}^m H^1(H_i)$ gives $N_N(\Omega, k^2) \ge N_N(\Omega_{\mathrm{out}}, k^2) - \sum_{i=1}^m N_N(H_i, k^2)$. Substituting $|\Omega| = |\Omega_{\mathrm{out}}| - \sum_i |H_i|$ and $|\partial\Omega| = |\partial\Omega_{\mathrm{out}}| + \sum_i |\partial H_i|$ yields the displayed surplus formula directly. Note that when $\Omega_{\mathrm{out}}$ is a circular disk (where the two-term Weyl law holds unconditionally by [Ivr80, SV97]), $c_{\mathrm{out}} = 1$ already yields $(1 - r)/(1 + r) > 0$ for an eccentric disk hole of radius $r < 1$ without exterior scattering. The new domain class established by Theorem 5 is any smooth non-circular convex or exterior-nontrapping outer domain where Ivrii's condition is open (for instance, any smooth non-circular convex planar domain with $c_{\mathrm{out}} = \frac{3}{5}$, or any smooth convex $d \ge 3$ domain with $c_{\mathrm{out}} = \frac{1}{2}$, punctured by disjoint smooth balls or planar ellipses of total boundary measure $< c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$). $\square$

Finally, combining Theorem 3 and Lemma 5 with the Dirichlet mirror duality established in the companion preprint [Per26f] improves the single-tier Dirichlet threshold $\rho^{(2)} > \frac{27}{34}$ directly to the single-bounce condition $\rho^{(1)} > \frac{319}{384}$.

```{=latex}
\begin{corollary}[Unified Sharpened Asymptotic Dirichlet Pólya via Companion Duality]\label{cor:37}
```

*Assume $N \in \{2, 3, 4\}$ and $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$ for all $1 \le p \le N$ (as in Theorem 3, holding unconditionally for $N = 2$ on every smooth domain). Combining Theorem 3 and Lemma 5 with the Dirichlet mirror duality $N_D(\Omega, k^2) \le s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}(Q_{N,D}(k))$ and exterior Dirichlet scattering-phase asymptotic $s_{\mathrm{ext}}^D(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1})$ from [Per26f], every smooth exterior-nontrapping domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) satisfies*
$$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - \big(4 L_N(\Omega; P_N) - 1\big) B_d(\Omega, k^2) + o(k^{d-1}).$$
*In particular, all smooth $d \ge 3$ non-convex exterior-nontrapping domains with $\rho^{(1)}(\Omega) > \frac{319}{384}$ (including domains meeting the hull-contact criterion of Lemma 5(3) and the two ISO C99-certified 3D shapes in Section 6.4) satisfy strict asymptotic Dirichlet Pólya as well, with zero periodic-orbit hypotheses and conditional only on the Dirichlet duality of [Per26f] (in $d = 2$, strict all-eigenvalue Dirichlet Pólya for simply connected domains is already proved by [TW26a]).*

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-37
label: CONDITIONAL
-->

*Proof of Corollary 1.* Substitute the Dirichlet trace lower bound of Theorem 3 and Lemma 5 into the Dirichlet mirror inequality and exterior scattering-phase asymptotic of [Per26f]. $\square$

# Standalone Lean 4 Algebraic Verification {#sec.lean}

The finite rational and abstract ordered-field algebraic layer of this paper is machine-checked in a standalone zero-Mathlib Lean 4 (version 4.36.0) package bundled in the companion repository (Section 8). **Formalization scope caveat:** Lean 4 certifies only the finite rational and abstract ordered-field arithmetic layer (minorant Fourier coefficients, Cauchy-Schwarz and sum-of-squares floor bounds, the rational $1/(2\pi)$ bracket, Taylor anchor margins, summation-by-parts tiered assembly, the symplectic threshold $319/384$, multiply-connected bracketing algebra, and rational surplus inequalities on the interval-certified lower endpoints). Real numbers enter as an abstract ordered field, trigonometric functions enter as abstract $(c, s)$ pairs with $c^2 + s^2 = 1$, and all analytic PDE, microlocal, real-calculus, and billiard-dynamics steps (Theorems 1 and 2, the minimum-principle step passing from anchor-interval positivity to $[0, 2\pi)$, Vaaler's $P_N^{\mathrm{V}} \le \{x\}$ [Vaa85, Theorem 18], and [Vor94, GK12]) are proved or cited in Sections 2-4 and enter Lean as explicit unformalized hypotheses. Table 2 summarizes the mechanical checks on this algebraic layer.

| Check | Scope | Outcome |
|--------------|------------------------------|------------------------------------|
| Build | 6 files, 3,719 lines | Pass (12 jobs, 0 warnings, 671 MB) |
| Axiom audit | 74 exported declarations | Standard axioms only; zero gaps |
| Kernel check | Independent typechecker | Exit 0 (unlimited stack, 1,269 MB) |

: Build, axiom, and independent kernel verification of the standalone zero-Mathlib Lean 4 algebraic package.

The package consists of four modules, a root import file, and an axiom audit script (3,719 lines total):

- *Ordered-field foundation:* Self-contained ordered-field axiomatization and constructive exact-rational model.
- *Minorants and floors:* Exact Fourier expansions, Cauchy-Schwarz positivity of $P_3^{+,\mathrm{rat}}$, the two-square floor $-\frac{18}{625}$ of $P_2^{\mathrm{fl,rat}}$, the degree-3 sum-of-squares floor $-\frac{9}{100}$ of $P_3^{\mathrm{V}}$, third-derivative bounds, and Pareto convex-combination bounds.
- *Sawtooth anchor bounds:* Rational interval certification of the $1/(2\pi)$ bracket (derived from Machin's arctangent identity $\frac{\pi}{4} = 4\arctan\frac{1}{5} - \arctan\frac{1}{239}$), quadratic Taylor anchor certificates, anchor and convexity margins, and the two conditional sawtooth minorant theorems for $P_3^{+,\mathrm{rat}}$ and $P_2^{\mathrm{fl,rat}}$, each explicitly conditioned on the real-analysis minimum-principle hypothesis linking anchor-interval positivity to $[0, 2\pi)$.
- *Tiered assembly and witnesses:* Degree-2 and degree-3 summation-by-parts identities wired into the master assembly theorems, symplectic reduction to $\rho^{(1)} > 319/384$, all four convex corollaries ($39/125$, $9/25$, $1/2$, $3/5$), multiply-connected bracketing, the unified Dirichlet corollary, rational surplus witnesses matching all five interval-certified lower endpoints of Section 6.4, and a toy algebraic polynomial satisfiability model (not a geometric domain) confirming joint satisfiability of the abstract analytic hypothesis record over the rationals.

All 74 exported declarations depend solely on standard Lean 4 kernel axioms and pass independent kernel checking with exit code 0; exact file paths, declaration names, and commands appear in Section 8.

# Verification Suite and Interval Certificates {#sec.numerics}

All compiled verification programs in the companion repository were built and executed on Linux x86\_64 with strict floating-point contraction disabled and fused multiply-add instructions disabled (confirmed to contain zero fused multiply-add instructions by disassembly in both unoptimized and optimized builds), with all 23 source, Lean, and result SHA-256 digests archived and cross-checked deterministically.

## Exact Rational Minorant Verification {#sec.num-exact}

A zero-float exact-rational Python verifier certifies every rational inequality of Lemmas 2-5 using arbitrary-precision rational arithmetic exclusively, including the rational bracket $\frac{392699}{125000} < \pi < \frac{3141593}{1000000}$ obtained from alternating Taylor partial sums of Machin's arctangent identity $\frac{\pi}{4} = 4\arctan\frac{1}{5} - \arctan\frac{1}{239}$: exact Fourier identity and $R_2 \ge \frac{1}{100}$ for $P_3^{+,\mathrm{rat}}$ with all three anchor intervals certified ($g_3 \ge 7.636 \times 10^{-5}$, $4.112 \times 10^{-3}$, $3.978 \times 10^{-3}$); exact two-square floor $-\frac{18}{625}$ and both anchor intervals for $P_2^{\mathrm{fl,rat}}$ ($g_2 \ge 1.062 \times 10^{-3}$, $1.753 \times 10^{-3}$); degree-3 sum-of-squares margin $\frac{71}{50000} > \frac{9}{100000}$ for $P_3^{\mathrm{V}}$; exact symplectic threshold $\frac{319}{384}$; and exact rational surplus verification of all five interval-certified lower endpoints from Section 6.4.

## Mirror Neumann Duality on Unit Balls {#sec.num-balls}

In our unit-ball C++17 verifier (byte-identical between unoptimized and optimized builds, zero fused multiply-add instructions), interior Neumann eigenvalues $N_N^{\mathrm{bessel}}(\mathbb{B}^d, k^2)$ are enumerated independently by bracketing and bisecting real zeros of the radial Neumann derivatives ($J_m'(k) = 0$ on $\mathbb{B}^2$, $j_\ell'(k) = 0$ on $\mathbb{B}^3$, $(k^{-1} J_{\ell+1}(k))' = 0$ on $\mathbb{B}^4$, using real Bessel evaluations only) and compared against the independently computed exterior Hankel scattering-phase sum $s_{\mathrm{ext}}^N + \sum \{+\theta/(2\pi)\}$. At low energy on $\mathbb{B}^2$ ($k = 0.05$, Remark 1), $|m| = 0$ gives $\theta_0/(2\pi) = -6.220 \times 10^{-4}$ (fractional part $0.999378$, interior count $1$) while $|m| = 1$ (multiplicity $2$) gives $\theta_{\pm 1}/(2\pi) = +6.265 \times 10^{-4}$ (fractional part $0.000626$, interior count $0$), yielding $s_{\mathrm{ext}}^N = -6.313 \times 10^{-4} \approx -k^2/4$ and zero duality error ($2.22 \times 10^{-16}$ at $k = 0.10$). Table 3 reports the high-frequency checks across $d = 2, 3, 4$.

| $d$ | $k$ | $N_N^{\mathrm{bessel}}$ | Duality err. | $\Delta s/B_d$ | $\Delta N/B_d$ | $P_2^{\mathrm{fl}}$ | $P_3^+$ | $P_3^{\mathrm{V}}$ | $P_4^{\mathrm{V}}$ |
|----:|------:|--------------:|---------:|---------:|---------:|---------:|---------:|---------:|---------:|
| 2 | 40.3 | 425 | 1.1e-13 | -0.9918 | +0.9418 | +0.2690 | +0.3762 | +0.4671 | +0.6080 |
| 2 | 320.3 | 25,808 | 3.3e-11 | -0.9990 | +0.9989 | +0.3123 | +0.3613 | +0.5004 | +0.6094 |
| 3 | 40.3 | 5,106 | 2.7e-12 | -0.9793 | +1.1731 | +0.2012 | +0.3053 | +0.3446 | +0.4503 |
| 3 | 320.3 | 2,348,979 | 2.3e-09 | -0.9974 | +0.9588 | +0.2840 | +0.3613 | +0.4571 | +0.5492 |
| 4 | 40.3 | 46,060 | 0.0e+00 | -0.9639 | +0.8886 | +0.1512 | +0.3475 | +0.2538 | +0.3988 |
| 4 | 320.3 | 167,125,601 | 0.0e+00 | -0.9953 | +0.9752 | +0.2705 | +0.3426 | +0.4460 | +0.5684 |

: Independent Bessel-zero vs exterior Hankel-phase verification of mirror Neumann duality on $\mathbb{B}^2, \mathbb{B}^3, \mathbb{B}^4$, reporting $\Delta s/B_d := (s_{\mathrm{ext}}^N - W_d)/B_d$, $\Delta N/B_d := (N_N - W_d)/B_d$, and normalized minorant surpluses (asymptotic limits $0.312$, $0.360$, $0.500$, $0.600$).

In dimensions $d = 3, 4$, the lower-order Weyl and curvature remainder is $O(k^{-1})$ relative to $B_d$, accounting for the expected finite-$k$ lag at $k = 320.3$ (for example, $+0.2840$ and $+0.2705$ approaching the asymptotic limit $\frac{39}{125} = 0.312$ as $k \to \infty$).

## Burton-Miller Boundary-Element Convergence {#sec.num-bem}

To corroborate $Q_{3,N}^+(k) \ge 0$ and the tiered traces on smooth non-convex planar obstacles, our 2D boundary-element verifier (zero fused multiply-add instructions) solves the Burton-Miller combined-field boundary integral equation [BM71, CK19] $(\frac{1}{2}I - K_k - \frac{i}{k} T_k^{\mathrm{DL}})u = u^{\mathrm{inc}} + \frac{i}{k}\partial_\nu u^{\mathrm{inc}}$ via Maue integration by parts, exact periodic trigonometric differentiation, and Martensen-Kussmaul logarithmic quadrature [CK19, Sections 3.5-3.6]. This removes all interior Dirichlet irregular frequencies, explicitly verified at the first Dirichlet zero $k = j_{0,1} = 2.404825557695773$ of the unit disk (maximum matrix discrepancy $1.67 \times 10^{-14}$ against the exact Hankel scattering matrix). Every obstacle runs a three-level discretization refinement ladder (levels 0, 1, 2 at $0.80\times$, $1.00\times$, and $1.25\times$ resolution) and a strict Hermitian QL eigensolver with non-convergence abort. Table 4 summarizes the three-level runs.

| Obstacle | $k$ | Nodes | Unit. err. | $\lambda_{\min}$ | $Q_3^+$ | $P_2^{\mathrm{fl}}$ | $V_3$ | $|\Delta_{01}|$ | $|\Delta_{12}|$ |
|---------------|------:|----------------|--------:|---------:|-------:|-------:|-------:|--------:|--------:|
| Disk ($j_{0,1}$) | 2.405 | 96/120/150 | 2.7e-15 | -1.2e-16 | 1.2300 | 0.8835 | 1.1688 | 1.6e-14 | 1.2e-14 |
| Disk | 20.30 | 192/240/300 | 4.0e-15 | -8.0e-16 | 1.3423 | 1.2689 | 1.4120 | 2.7e-15 | 7.8e-15 |
| Disk | 60.30 | 384/480/600 | 5.6e-15 | -8.8e-16 | 1.2897 | 1.2326 | 1.4097 | 1.3e-14 | 6.4e-15 |
| Peanut 0.30 | 60.30 | 480/600/750 | 7.3e-15 | -5.4e-16 | 1.3429 | 1.2642 | 1.4356 | 2.0e-15 | 1.8e-15 |
| Peanut 0.45 | 60.30 | 512/640/800 | 8.8e-15 | -9.6e-16 | 1.3253 | 1.2550 | 1.4249 | 2.9e-15 | 3.3e-15 |
| 4-star 0.25 | 60.30 | 512/640/800 | 8.8e-15 | -2.3e-16 | 1.2750 | 1.2200 | 1.3873 | 2.7e-15 | 5.8e-15 |
| 5-star 0.25 | 60.30 | 544/680/850 | 8.4e-15 | -9.3e-16 | 1.2073 | 1.1533 | 1.3048 | 1.6e-15 | 1.1e-15 |

: Three-level Burton-Miller combined-field BEM verification of scattering-matrix unitarity, positive semidefiniteness $\lambda_{\min}(Q_{3,N}^+) \ge -10^{-15}$, normalized traces (divided by $B_2$), and refinement changes $|\Delta_{01}|, |\Delta_{12}|$ across levels 0, 1, and 2.

All three refinement levels in Table 4 already sit at the $10^{-14}$ to $10^{-15}$ double-precision roundoff floor, so $|\Delta_{01}|$ and $|\Delta_{12}|$ fluctuate at machine epsilon rather than exhibiting a clean asymptotic ratio. On the out-of-scope trapping stress test (disconnected two-disk obstacle $D_1 \cup D_2$, which has a trapped hyperbolic periodic ray and lies strictly outside Theorem 2), Burton-Miller BEM at $k = 20.3$ and $k = 40.3$ gives unitarity error $\le 6.0 \times 10^{-15}$, $\lambda_{\min}(Q_{3,N}^+) \ge -1.11 \times 10^{-15}$, $|\Delta_{12}| \le 1.15 \times 10^{-14}$, and $Q_3^+/B_2 = 1.2440$ ($k = 20.3$) and $1.1818$ ($k = 40.3$).

To measure the actual pre-asymptotic convergence rate before machine precision is reached, the boundary-element verifier also executes a five-level boundary-discretization ladder at $k = 40.3$ ($M_\theta = 260$ far-field modes) against a finest reference level $N_{\mathrm{ref}} \in \{600, 640\}$, summarizing the observed convergence order $p_{\mathrm{obs}} := \log(e_{\mathrm{prev}}/e_{\mathrm{cur}})/\log(N_{\mathrm{cur}}/N_{\mathrm{prev}})$ across all three non-convex shapes in Table 5.

| Obstacle ($k = 40.3$) | $N_{\mathrm{bdy}}$ | $|Q_{3,N}^+/B_2 - \mathrm{ref}|$ | Unitarity err. | $p_{\mathrm{obs}}$ |
|-------------------------|--------:|-------------------:|---------------:|----------:|
| Peanut 0.45 | 160 | 3.968e-03 | 2.312e-03 | n/a |
| Peanut 0.45 | 200 | 1.139e-04 | 3.216e-04 | 15.91 |
| Peanut 0.45 | 250 | 1.463e-07 | 7.485e-07 | 29.84 |
| Peanut 0.45 | 320 | 3.331e-15 | 8.216e-15 | floor |
| Peanut 0.45 | 400 | 1.332e-15 | 6.254e-15 | floor |
| 4-star 0.25 | 180 | 4.826e-04 | 1.106e-03 | n/a |
| 4-star 0.25 | 220 | 2.018e-06 | 4.255e-05 | 27.29 |
| 4-star 0.25 | 280 | 2.604e-11 | 1.918e-09 | 46.68 |
| 4-star 0.25 | 360 | 1.998e-15 | 6.304e-15 | floor |
| 4-star 0.25 | 440 | 3.331e-15 | 5.884e-15 | floor |
| 5-star 0.25 | 200 | 7.211e-04 | 1.243e-03 | n/a |
| 5-star 0.25 | 250 | 1.204e-05 | 3.679e-05 | 18.34 |
| 5-star 0.25 | 310 | 1.938e-09 | 7.138e-09 | 40.60 |
| 5-star 0.25 | 390 | 3.109e-15 | 5.292e-15 | floor |
| 5-star 0.25 | 480 | 1.110e-15 | 6.217e-15 | floor |

: Five-level pre-asymptotic BEM convergence ladder at $k = 40.3$ ($M_\theta = 260$) showing $|Q_{3,N}^+/B_2 - \mathrm{ref}|$, scattering-matrix unitarity error, and observed super-algebraic convergence order $p_{\mathrm{obs}}$ of Martensen-Kussmaul quadrature before reaching the $10^{-15}$ double-precision floor.

Figure 2 plots the normalized $k = 60.3$ traces across all five smooth obstacles alongside the five-level spectral convergence ladder of Table 5.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_bem_spectrum_convergence.pdf}
\caption{Burton-Miller combined-field BEM verification on smooth planar obstacles. (a) Normalized traces $P_2^{\mathrm{fl,rat}}/B_2$ (amber), $Q_{3,N}^+/B_2$ (teal), and $P_3^{\mathrm{V}}/B_2$ (navy) at $k = 60.3$ all clear the break-even threshold $1.0$ (dashed crimson) with $\lambda_{\min}(Q_{3,N}^+) \ge -9.64 \times 10^{-16}$. (b) Five-level boundary-discretization convergence ladder at $k = 40.3$ ($M_\theta = 260$) for Peanut $0.45$ ($p_{\mathrm{obs}} = 15.9$ to $29.8$), 4-star $0.25$ ($p_{\mathrm{obs}} = 27.3$ to $46.7$), and 5-star $0.25$ ($p_{\mathrm{obs}} = 18.3$ to $40.6$), confirming super-algebraic Martensen-Kussmaul convergence down to the $10^{-15}$ double-precision floor.}
\end{figure}

As Table 5 and Figure 2 demonstrate, the observed convergence order grows monotonically with $N_{\mathrm{bdy}}$ ($p_{\mathrm{obs}} = 15.9 \to 29.8$ on Peanut $0.45$, $27.3 \to 46.7$ on 4-star $0.25$, and $18.3 \to 40.6$ on 5-star $0.25$) until double-precision roundoff is reached around $10^{-15}$.

## Zero-Libm Interval Certificates {#sec.num-c99}

To eliminate floating-point and Monte Carlo uncertainty from our certified non-convex examples, a standalone ISO C99 directed-rounding interval certifier is compiled with strict IEEE 754 rounding semantics, disabled floating-point contraction and fused multiply-add instructions, disabled compiler built-ins, and zero linkage to any external math library. Hardware SSE2 upward directed rounding is enabled directly with a runtime self-check; upward operations pass through volatile temporaries, downward operations use negation, square roots are self-verifying, $\pi$ is enclosed in $[3.141592653589788, 3.141592653589797]$ via alternating Taylor partial sums of Machin's arctangent identity, and $\sin$/$\cos$ are Taylor-enclosed on $[0, \pi/2]$.

Three structural properties tie the interval certifier to Lemma 5 and Theorem 4:

1. *Two-sided escape certification matching $\mathcal{I}_1$:* In Santaló boundary coordinates [San76] $(x, v) \in \partial\Omega \times S^{d-1}_+(x)$ (where $v \cdot \nu(x) > 0$), a ray hits $x$ transversely as its first entry point and escapes after one specular reflection if and only if **both** the reflected outgoing half-ray along $v_+ := v$ and the time-reversed incoming half-ray along $v_- := 2(v \cdot \nu(x))\nu(x) - v$ lie strictly in $\Omega^c$. For every boundary-angle cell, the certifier proves strict escape ($F_{\mathrm{lo}} > 0$ out to the receding exterior sphere $B_{R_{\max}}^c$) for **both** $v_+$ and $v_-$ simultaneously; any grazing cell or uncertified cell is discarded, which can only lower the numerator.
2. *Exact symmetry folding:* By dihedral and axial symmetries of the five shapes, the boundary-angle integral is folded over fundamental domains (two-fold quadrant folding for 2D peanuts and the 2D Cassini oval, four-fold octant folding for the 2D 4-star, and northern-hemisphere $\theta \in [0, \pi/2]$ plus azimuthal quadrant $\phi \in [0, \pi/2]$ with the exact quadrant normalization factor $2/\pi$ for 3D axisymmetric shapes), with the denominator evaluated using upper-endpoint boundary measure enclosures including the polar sliver.
3. *Analytic exterior non-trapping:* The interval marcher certifies the lower bound $\rho^{(1)}_{\mathrm{lo}} \le \rho^{(1)}(\Omega)$ only; exterior non-trapping of all five shapes is proved analytically in Lemma 1 because each shape is strictly star-shaped ($x \cdot \nu(x) > 0$ everywhere on $\partial\Omega$).

On Linux x86\_64, binary header inspection confirms zero external math-library linkage, disassembly confirms zero fused multiply-add instructions at both unoptimized and optimized compilation levels, and both builds produce byte-identical output. All five downward-truncated rational lower endpoints are verified programmatically against the Lean 4 rational witnesses and listed in Table 6.

| Shape | Scope | Grid | $|\partial\Omega|$ enclosure | $\rho^{(1)} \ge$ | $4L_2 \ge$ | Rational |
|-----------------|-----------|-----------|-----------------|----------:|----------:|------------:|
| 3D Peanut 0.85 | New 3D | 256x32x32 | [15.869, 15.891] | 0.874038 | 1.079827 | 8740/10000 |
| 3D Star $P_4$ 0.45 | New 3D | 256x48x48 | [15.291, 15.329] | 0.886894 | 1.103524 | 8868/10000 |
| 2D Peanut 0.75 | 2D illus. | 512x128 | [9.202, 9.205] | 0.853156 | 1.041337 | 8531/10000 |
| 2D Cassini 1.01 | 2D illus. | 2048x128 | [7.161, 7.208] | 0.864156 | 1.061612 | 8641/10000 |
| 2D 4-star 0.25 | 2D illus. | 512x128 | [7.653, 7.657] | 0.886842 | 1.103427 | 8868/10000 |

: Rigorous ISO C99 zero-libm directed-rounding interval certificates (zero fused multiply-add instructions, byte-identical unoptimized and optimized builds) for $\rho^{(1)}(\Omega) > 319/384$ and $4 L_2(\Omega; P_2^{\mathrm{fl,rat}}) > 1$ (zero periodic-orbit theorems).

Figure 3 shows the exact meridian cross-sections of the two genuinely new 3D certified non-convex domains in separate panels (highlighting the $12.3:1$ waist pinch of 3D Peanut $\varepsilon = 0.85$ and the two-sided escaping ray pair $(v_+, v_-)$) alongside the certified $4L_2$ lower bounds of Table 6 against the non-certified estimates of Section 6.5.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig3_certified_nonconvex_shapes.pdf}
\caption{Certified 3D non-convex geometries and ISO C99 interval surplus bounds. (a) Exact meridian cross-section of 3D axisymmetric Peanut $\varepsilon = 0.85$ (teal, $12.3:1$ waist pinch $r = 0.15$) with a certified two-sided outgoing escaping ray pair $(v_+, v_-)$ (navy). (b) Exact meridian cross-section of 3D axisymmetric Star $P_4$ $\varepsilon = 0.45$ (amber). (c) Rigorous ISO C99 interval lower bounds $4L_2(\Omega; P_2^{\mathrm{fl,rat}})_{\mathrm{lo}}$ (teal bars for genuinely new $d = 3$ shapes; slate bars for 2D method illustrations) clearing the Pólya break-even line $1.0$ (dashed crimson), compared with non-certified midpoint/Monte Carlo estimates (amber circles).}
\end{figure}

Every certified bar in Figure 3 clears $1.0$ with wide margin ($+7.98\%$ on 3D Peanut $\varepsilon = 0.85$ and $+10.35\%$ on 3D Star $P_4$ $\varepsilon = 0.45$), confirming strict unconditional asymptotic Neumann Pólya (and, conditional on the companion duality of [Per26f], asymptotic Dirichlet Pólya) for both deeply non-convex 3D shapes with zero periodic-orbit hypotheses.

## Corroborating Float and Monte Carlo Estimates {#sec.num-mc}

For numerical context only (not used as proof inputs in any theorem or Lean witness), a corroborating C++17 ray tracer (zero fused multiply-add instructions, byte-identical between unoptimized and optimized builds) computes non-certified midpoint (2D, with explicit symmetry fold factors) and Monte Carlo (3D, $N = 120{,}000$ rays with explicit standard errors) estimates of $\rho, \rho^{(1)}, \rho^{(2)}, \rho^{(3)}$ and the tiered values $4L_N$ in Table 7.

| Shape | $\rho$ | $\rho^{(1)}$ | $\rho^{(2)}$ | $\rho^{(3)}$ | $4L_2$ | $4L_3^+$ | $4L_3^{\mathrm{V}}$ | Discretization / SE |
|------------------|------:|------:|------:|------:|------:|------:|------:|---------------------|
| 2D Peanut 0.65 | 0.954 | 0.909 | 0.883 | 0.859 | 1.176 | 1.215 | 1.319 | 200x520 x 2-fold |
| 2D Peanut 0.75 | 0.932 | 0.866 | 0.836 | 0.806 | 1.116 | 1.154 | 1.242 | 200x520 x 2-fold |
| 2D Peanut 0.85 | 0.910 | 0.830 | 0.796 | 0.763 | 1.065 | 1.101 | 1.178 | 200x520 x 2-fold |
| 2D Cassini 1.01 | 0.949 | 0.901 | 0.866 | 0.841 | 1.161 | 1.199 | 1.297 | 200x520 x 2-fold |
| 2D 4-star 0.25 | 0.949 | 0.902 | 0.861 | 0.824 | 1.161 | 1.194 | 1.291 | 150x520 x 4-fold |
| 2D 4-star 0.30 | 0.922 | 0.849 | 0.790 | 0.734 | 1.081 | 1.108 | 1.182 | 150x520 x 4-fold |
| 2D 5-star 0.25 | 0.896 | 0.797 | 0.717 | 0.640 | 1.001 | 1.020 | 1.072 | 320x1040 x 5-fold |
| 3D Peanut 0.85 | 0.955 | 0.917 | 0.903 | 0.890 | 1.193 | 1.236 | 1.346 | MC 120k, SE 0.005 |
| 3D Star $P_4$ 0.45 | 0.969 | 0.946 | 0.925 | 0.906 | 1.230 | 1.271 | 1.388 | MC 120k, SE 0.004 |

: Corroborating non-certified floating-point midpoint (2D) and Monte Carlo (3D) estimates of multi-step shadow ratios and tiered values ($4L_2 := 4L_2(P_2^{\mathrm{fl}})$, $4L_3^+ := 4L_3(P_3^+)$, $4L_3^{\mathrm{V}} := 4L_3(P_3^{\mathrm{V}})$), not used as proof inputs.

Notice that on every shape in Table 6, the rigorous interval lower bound lies conservatively below the non-certified estimate of Table 7 (for example, $1.0798 < 1.193$ on 3D Peanut $0.85$ and $1.1035 < 1.230$ on 3D Star $P_4$ $0.45$), reflecting the deliberate slack from discarding grazing cells and using the single-parameter symplectic bound of Lemma 5.

# Concluding Remarks {#sec.concluding}

Without invoking Ivrii's periodic-billiard conjecture, Theorem 1 establishes the mirror $\delta'$-interaction Neumann inside-outside spectral duality in all dimensions $d \ge 2$, Theorem 2 supplies the exterior-nontrapping Neumann cutoff resolvent bound, higher-order reflected Ralston Gaussian beams, and exact convex conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$, and Theorem 3 together with Lemma 5 derives the tiered-harmonic unitarity trace bound and symplectic single-bounce reduction $\rho^{(1)}(\Omega) > 319/384$ requiring zero periodic-orbit theorems. Combining these ingredients proves strict asymptotic Neumann Pólya ($k \ge K_0(\Omega)$, non-effective) for smooth $d \ge 3$ large-shadow non-convex exterior-nontrapping domains clearing $\rho^{(1)}(\Omega) > 319/384$ (verified analytically via hull-contact fraction and rigorously by a zero-libm ISO C99 interval certifier on 3D Peanut $\varepsilon = 0.85$ and 3D Star $P_4$ $\varepsilon = 0.45$), smooth weakly convex domains in all $d \ge 2$ with surpluses $39/125$, $1/3$, $9/25$, $1/2$ (all $d \ge 2$), and $3/5$ ($d = 2$), and non-circular multiply-connected smooth domains punctured by holes of total boundary measure $< c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$ (Theorem 5). No all-frequency bound, no effective formula for $K_0(\Omega)$, no remainder sharper than $o(k^{d-1})$, and no unconditional degree-$3$ bound on general non-convex domains are claimed.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-neumann-nonconvex-tiered (DOI: 10.5281/zenodo.25454864).

Table 8 lists the four directories of the companion repository and their contents.

| Directory | Contents |
|------------|----------------------------------------------------------------|
| `code/` | Standalone zero-libm ISO C99 certifier (`certify_rays_c99.c`, SSE2 `stmxcsr`/`ldmxcsr` rounding, `build_and_verify.sh`, `c99_build_check.log`), exact rational verifier (`verify_minorants_exact.py`), C++17 ball (`verify_neumann_balls.cpp`), BEM (`verify_neumann_bem.cpp`), and ray (`verify_rays_tiered.cpp`) verifiers, `crosscheck_results.py`, and `make_figures.py`. |
| `results/` | Archived C99 (`certify_rays_c99.txt`), exact-rational, ball, BEM, ray-tracing, build-parity, and crosscheck outputs, plus `SHA256SUMS.txt` (23 SHA-256 digests). |
| `lean/` | Standalone zero-Mathlib Lean 4 (`v4.36.0`) package `PolyaNeumannNonconvex` (3,719 lines across six files including `AxiomsCheck.lean`), `axioms_check.txt` (74 declarations, standard axioms only, zero `sorry`), and `leanchecker.txt` (exit code 0); module paths and declaration names (`OrderedField`, `ExactRat.Q`, `NeumannAnalyticHyp`, `hMinPrinciple`, `rat_r1`) are in `lean/README.md`. |
| `intro/` | Plain-language companion introduction and vector figures. |

: Layout of the companion code, Lean 4 formalization, and archived verification repository.

Full reproduction commands for the ISO C99 build and parity script, the Python exact-rational and SHA-256 crosscheck, and the Lean 4 build, axiom audit, and independent kernel check are given in the repository `README.md`.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to J. D. Vaaler, whose extremal trigonometric minorants [Vaa85] underlie Section 4, and to J. Gell-Redman and M. Ingremeau, whose coherent-state scattering trace framework [GRI19] underlies Section 3; together their work led us to the mirror-duality and tiered-harmonic scattering method of this paper.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

[BEL14] J. Behrndt, P. Exner, V. Lotoreichik, "Schrödinger operators with $\delta$ and $\delta'$-interactions on Lipschitz surfaces and chromatic numbers of associated partitions", Rev. Math. Phys. 26 (2014), 1450015. https://doi.org/10.1142/S0129055X14500159

[BGN18] J. Behrndt, F. Gesztesy, S. Nakamura, "Spectral shift functions and Dirichlet-to-Neumann maps", Math. Ann. 371 (2018), 1255-1300. https://doi.org/10.1007/s00208-017-1593-4

[BK62] M. Sh. Birman, M. G. Krein, "On the theory of wave operators and scattering operators", Dokl. Akad. Nauk SSSR 144 (1962), 475-478.

[BLL13] J. Behrndt, M. Langer, V. Lotoreichik, "Schrödinger operators with $\delta$ and $\delta'$-potentials supported on hypersurfaces", Ann. Henri Poincaré 14 (2013), 385-423. https://doi.org/10.1007/s00023-012-0189-5

[BM71] A. J. Burton, G. F. Miller, "The application of integral equation methods to the numerical solution of some exterior boundary-value problems", Proc. Roy. Soc. London Ser. A 323 (1971), 201-210. https://doi.org/10.1098/rspa.1971.0097

[BMN17] J. Behrndt, M. M. Malamud, H. Neidhardt, "Scattering matrices and Dirichlet-to-Neumann maps", J. Funct. Anal. 273 (2017), 1970-2025. https://doi.org/10.1016/j.jfa.2017.06.001

[BSW16] D. Baskin, E. A. Spence, J. Wunsch, "Sharp high-frequency estimates for the Helmholtz equation and applications to boundary integral equations", SIAM J. Math. Anal. 48 (2016), 229-267; arXiv:1504.01037. https://doi.org/10.1137/15M102530X

[Chr98] T. Christiansen, "Spectral asymptotics for compactly supported perturbations of the Laplacian on $\mathbb{R}^n$", Comm. Partial Differential Equations 23 (1998), 933-948. https://doi.org/10.1080/03605309808821373

[CK19] D. Colton, R. Kress, "Inverse Acoustic and Electromagnetic Scattering Theory", 4th ed., Applied Mathematical Sciences 93, Springer, Cham, 2019. https://doi.org/10.1007/978-3-030-30351-8

[DS26] G. Dai, Y. Sun, "Pólya's conjecture for Neumann eigenvalues of annuli", arXiv:2610.05146 (2026). https://arxiv.org/abs/2610.05146

[FL24] R. L. Frank, S. Larson, "Semiclassical inequalities for Dirichlet and Neumann Laplacians on convex domains", arXiv:2410.04769 (2024). https://arxiv.org/abs/2410.04769

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for higher-dimensional Neumann balls", arXiv:2607.29305 (2026). https://arxiv.org/abs/2607.29305

[GK12] A. A. Glutsyuk, Yu. G. Kudryashov, "No planar billiard possesses an open set of quadrilateral trajectories", J. Mod. Dyn. 6 (2012), 287-326.

[GMWZ24] J. Galkowski, P. Marchand, J. Wang, M. Zworski, "The scattering phase: seen at last", SIAM J. Appl. Math. 84 (2024), 246-261; arXiv:2210.09908. https://doi.org/10.1137/23M1547147

[GRI19] J. Gell-Redman, M. Ingremeau, "Equidistribution of phase shifts in obstacle scattering", Comm. Partial Differential Equations 44 (2019), 1-19; arXiv:1704.00966. https://doi.org/10.1080/03605302.2018.1499778

[Ivr80] V. Ya. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[Kat95] T. Kato, "Perturbation Theory for Linear Operators", 2nd ed., Classics in Mathematics, Springer, Berlin, 1995.

[Li26] Y. Li, "Pólya's conjecture for Neumann eigenvalues of spherical shells", arXiv:2610.31464 (2026). https://arxiv.org/abs/2610.31464

[LSW21] D. Lafontaine, E. A. Spence, J. Wunsch, "For most frequencies, strong trapping has a weak effect in frequency-domain scattering", Comm. Pure Appl. Math. 74 (2021), 2025-2063. https://doi.org/10.1002/cpa.21932

[McG13] I. McGillivray, "The spectral shift function for planar obstacle scattering at low energy", Math. Nachr. 286 (2013), 1208-1239. https://doi.org/10.1002/mana.201100317

[Mel88] R. B. Melrose, "Weyl asymptotics for the phase in obstacle scattering", Comm. Partial Differential Equations 13 (1988), 1431-1439. https://doi.org/10.1080/03605308808820582

[MRS77] C. S. Morawetz, J. V. Ralston, W. A. Strauss, "Decay of solutions of the wave equation outside nontrapping obstacles", Comm. Pure Appl. Math. 30 (1977), 447-508. https://doi.org/10.1002/cpa.3160300405

[MS78] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. I", Comm. Pure Appl. Math. 31 (1978), 593-617. https://doi.org/10.1002/cpa.3160310504

[MS82] R. B. Melrose, J. Sjöstrand, "Singularities of boundary value problems. II", Comm. Pure Appl. Math. 35 (1982), 129-168. https://doi.org/10.1002/cpa.3160350202

[Per26e] M. Perreault, "Asymptotic Dirichlet Pólya Inequality for Strictly Convex Domains in All Dimensions via Exterior Scattering and Vaaler Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25422489

[Per26f] M. Perreault, "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25428329

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[PP82] V. Petkov, G. Popov, "Asymptotic behaviour of the scattering phase for non-trapping obstacles", Ann. Inst. Fourier (Grenoble) 32 (1982), 111-149. https://doi.org/10.5802/aif.882

[PTL81] Pham The Lai, "Meilleures estimations asymptotiques des restes de la fonction spectrale et des valeurs propres relatifs au laplacien", Math. Scand. 48 (1981), 5-38. https://doi.org/10.7146/math.scand.a-11895

[Ral82] J. Ralston, "Gaussian beams and the propagation of singularities", in: Studies in Partial Differential Equations, MAA Studies in Mathematics 23, Mathematical Association of America, Washington, D.C., 1982, 206-248.

[Rob92] D. Robert, "Asymptotique de la phase de diffusion à haute énergie pour des perturbations du second ordre du laplacien", Ann. Sci. École Norm. Sup. (4) 25 (1992), 107-134.

[Rob94] D. Robert, "Relative time-delay for perturbations of elliptic operators and semiclassical asymptotics", J. Funct. Anal. 126 (1994), 36-82. https://doi.org/10.1006/jfan.1994.1141

[San76] L. A. Santaló, "Integral Geometry and Geometric Probability", Encyclopedia of Mathematics and its Applications 1, Addison-Wesley, Reading, MA, 1976.

[Sim78] B. Simon, "A canonical decomposition for quadratic forms with applications to monotone convergence theorems", J. Funct. Anal. 28 (1978), 377-385. https://doi.org/10.1016/0022-1236(78)90094-0

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[SW20] A. Strohmaier, A. Waters, "Geometric and obstacle scattering at low energy", Comm. Partial Differential Equations 45 (2020), 1451-1511. https://doi.org/10.1080/03605302.2020.1774898

[Tab05] S. Tabachnikov, "Geometry and Billiards", Student Mathematical Library 30, AMS, Providence, RI, 2005. https://doi.org/10.1090/stml/030

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[TW26b] Q. Tang, Z. Wang, "Strict Neumann Pólya Inequality for Simply Connected Planar Lipschitz Domains", arXiv:2612.14211 (2026). https://arxiv.org/abs/2612.14211

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vai75] B. R. Vainberg, "On the short wave asymptotic behaviour of solutions of stationary problems and the asymptotic behaviour as $t \to \infty$ of solutions of non-stationary problems", Russian Math. Surveys 30 (1975), 1-58. https://doi.org/10.1070/RM1975v030n02ABEH001406

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of a billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[WP26d] P. Wu, Q. Peng, "A Uniform Boundary Surplus for the Neumann Counting Function on Convex Bodies and Strict Pólya Inequalities", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25329143

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.
