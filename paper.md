---
title: "Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants"
description: "An independent, self-contained exterior-scattering proof of unconditional asymptotic Neumann Pólya bounds in all dimensions d >= 2 for smooth large-shadow non-convex exterior-nontrapping domains (rho^(1) > 319/384, sharpened to > 791/986), smooth weakly convex domains, and perforated small-hole smooth domains, backed by zero-libm ISO C99 interval certificates and a standalone Lean 4 algebraic formalization."
author: "Michaël Perreault"
date: "2026-12-26"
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

**Abstract.** For a bounded open $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with Neumann counting function $N_N(\Omega, k^2) := \#\{j \ge 0 : \mu_j(\Omega) \le k^2\}$, stronger unconditional asymptotic bounds ($N_N \ge W_d + \frac{1}{2} B_d + o(k^{d-1})$ in all $d \ge 2$ and $N_N \ge W_2 + \frac{3}{5} B_2 + o(k)$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94] and [GK12]), while simply connected planar domains ($d = 2$) are settled for all eigenvalues by Tang and Wang [TW26b] ([TW26a] for Dirichlet). Without periodic-billiard hypotheses, this paper gives an independent, self-contained exterior-scattering proof of asymptotic surpluses $N_N \ge W_d + c(\Omega) B_d + o(k^{d-1})$ with explicit $c(\Omega) > 0$ (non-effective $k \ge K_0(\Omega)$) across two regimes. First, for smooth large-shadow non-convex exterior-nontrapping domains in all $d \ge 2$, mirror $\delta'$-interaction duality via uniform forbidden-arc form comparison and resolvent-power smoothness [Yaf07], unsmoothed two-term exterior scattering-phase asymptotics via compact torus comparison [Saf89] and dilation-commutator unsmoothing [DG14] (Theorem 1), Vasy total-field propagation [Vas08] with plane-transform outgoing extraction (Theorem 2), the degree-2 minorant $P_2^{\mathrm{fl,rat}}$ (exact floor $\ge -18/625$), and the exact symplectic reduction $\rho^{(1)} - \rho^{(2)} \le \rho - \rho^{(1)} \le 1 - \rho^{(1)}$ prove with zero periodic-orbit theorems that $\rho^{(1)}(\Omega) > 319/384 \approx 0.83073$ (sharpened to $\rho^{(1)}(\Omega) > 791/986 \approx 0.80223$ via Santaló bounce-count conservation $2\rho - \rho^{(1)} \le 1$) implies $c(\Omega) > 0$. This yields an analytic hull-contact criterion $\alpha_{\mathrm{conv}}(\Omega) > 319/384$ and zero-libm ISO C99 interval certificates (zero FMA, byte-identical unoptimized/optimized builds) for 3D peanut $\varepsilon = 0.85$ ($12.3:1$ pinch, rational $4L_2 \ge 1.07975$) and 3D star $P_4$ $\varepsilon = 0.45$ (rational $4L_2 \ge 1.10334$). Second, on smooth weakly convex domains in $d \ge 2$, exact conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$ transfers [Vor94, GK12] to give $c_d = 39/125, 1/3$ (zero periodic orbits), $9/25$ ($P_3^{+,\mathrm{rat}} \ge 0$), $1/2$ ($d \ge 2$), and $3/5$ ($d = 2$). Variational Neumann bracketing then proves strict asymptotic Neumann Pólya for perforated smooth domains $\Omega_{\mathrm{out}} \setminus \bigcup_i \overline{H_i}$ with pairwise disjoint hole closures whenever $\Omega_{\mathrm{out}}$ carries a positive surplus $c_{\mathrm{out}} > 0$, each hole obeys a two-term upper bound $N_N(H_i, k^2) \le W_d + B_d + o(k^{d-1})$, and $\sum_i |\partial H_i| < c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$ (or for arbitrary smooth holes scaled by sufficiently small $\varepsilon > 0$). The finite rational and ordered-field algebraic core is machine-checked in standalone Lean 4 (74 audited declarations, kernel check passed), with all analytic PDE, microlocal, calculus, and billiard steps proved here. Version 1.1 repairs Theorems 1 and 2 unconditionally and credits [FS10] and [GK12]; see the Version history.

**Keywords.** Pólya's conjecture; Neumann Laplacian; Weyl asymptotics; non-convex domains; multiply-connected domains; exterior scattering; Lean 4.

*Version 1.1, 2026-12-26. DOI: [doi:10.5281/zenodo.25454864](https://doi.org/10.5281/zenodo.25454864). This work is licensed under CC BY 4.0.*

# Introduction and Scope {#sec.intro}

Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open domain with smooth ($C^\infty$) boundary $\partial\Omega$, interior volume $|\Omega| := \mathrm{Vol}_d(\Omega)$, and $(d - 1)$-dimensional Hausdorff boundary measure $|\partial\Omega| := \mathcal{H}^{d-1}(\partial\Omega)$. Denote the eigenvalues of the Neumann Laplacian $-\Delta_\Omega^N$ on $L^2(\Omega)$ (counted with multiplicity, including the zero eigenvalue $\mu_0 = 0$) by
$$0 = \mu_0(\Omega) \le \mu_1(\Omega) \le \mu_2(\Omega) \le \cdots \to +\infty, \qquad N_N(\Omega, \lambda) := \#\{j \ge 0 : \mu_j(\Omega) \le \lambda\},$$
so that for a connected domain $\Omega$, $N_N(\Omega, \lambda) = 1$ for $0 \le \lambda < \mu_1(\Omega)$. Let $\omega_n := \pi^{n/2}/\Gamma(n/2 + 1)$ denote the volume of the unit ball $\mathbb{B}^n \subset \mathbb{R}^n$, and define the Weyl volume and boundary terms
$$W_d(\Omega, k^2) := \frac{\omega_d\,|\Omega|}{(2\pi)^d}\,k^d, \qquad B_d(\Omega, k^2) := \frac{\omega_{d-1}\,|\partial\Omega|}{4(2\pi)^{d-1}}\,k^{d-1}.$$
Pólya's conjecture [Pol54] for the Neumann Laplacian asserts that $N_N(\Omega, k^2) \ge W_d(\Omega, k^2)$ for every $k > 0$. Whenever the periodic billiard trajectories in $\Omega$ form a set of Liouville measure zero, the Ivrii-Safarov-Vassiliev two-term Weyl theorem [Ivr80, SV97] gives
$$N_N(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1}),$$
establishing a full boundary surplus coefficient $c = 1$. However, Ivrii's periodic-billiard measure-zero hypothesis remains open for general smooth convex domains in $\mathbb{R}^2$ (periods $p \ge 5$) and in $\mathbb{R}^d$ for $d \ge 3$ (periods $p \ge 4$), and is completely open for general smooth non-convex domains. The objective of this paper is to trade conditional $c = 1$ for an explicit unconditional asymptotic boundary surplus $c(\Omega) > 0$ via exterior Neumann scattering and tiered-harmonic minorants.

## Prior Literature and Scope Boundaries {#sec.prior-art}

Unconditional asymptotic Dirichlet and Neumann Pólya bounds for **all** bounded smooth Euclidean domains $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) (including non-convex and perforated domains, without any exterior-nontrapping, shadow-ratio, or periodic-billiard assumptions) were already established by N. D. Filonov and Yu. G. Safarov [FS10, Theorem 1.4, (1.1)-(1.5), and proof of Theorem 2.1 at (2.3)]. Specifically, bounding each oscillatory periodic-billiard functional $Q_b$ via the primitive $j$-reflection section sets $M_j$ yields $\sup_\lambda |Q_b(\lambda)| \le \frac{\pi}{(2\pi)^d}\sum_{j \ge 1} |M_j|/j$; elementary exclusions ($M_1 = \emptyset$ and null $M_2$ for $d \ge 2$) already give $|Q_b| \le \frac{2}{3} B_d$ (i.e. $c = 1/3$), Vorobets [Vor94] removes $M_3$ to yield the published Filonov-Safarov bound $|N_b(\Omega, k^2) - W_d(\Omega, k^2) - s_b B_d(\Omega, k^2)| \le \frac{1}{2} B_d(\Omega, k^2) + o(k^{d-1})$ ($b \in \{D, N\}$, $s_D = -1$, $s_N = +1$, giving $N_N \ge W_d + \frac{1}{2} B_d + o(k^{d-1})$) for every bounded smooth Euclidean domain in all $d \ge 2$, and Glutsyuk and Kudryashov [GK12, Theorem 2] further remove $M_4$ in $d = 2$ to give $|N_b - W_2 - s_b B_2| \le \frac{2}{5} B_2 + o(k)$ (giving $N_N \ge W_2 + \frac{3}{5} B_2 + o(k)$). Accordingly, **no priority claim** is made here for the unconditional asymptotic Neumann (or Dirichlet) Pólya inequality in any dimension $d \ge 2$ or on perforated domains, nor is it claimed that bounding the two-term correction requires excluding periodic billiard families of all lengths. Our contribution is **methodological**: an independent, self-contained exterior-scattering proof via mirror $\delta'$-interaction duality, Vasy total-field propagation, and tiered-harmonic minorants without invoking interior wave parametrices. Recent results situate the exact scope of our theorems:

1. **Simply connected planar domains are resolved for all eigenvalues:** Q. Tang and Z. Wang prove strict all-frequency Dirichlet Pólya for all simply connected bounded planar domains [TW26a] and strict all-frequency Neumann Pólya $|\Omega|\mu_j(\Omega) < 4\pi j$ for all simply connected bounded planar Lipschitz domains [TW26b]. Accordingly, the two-dimensional simply connected examples in Section 6 (2D peanuts, Cassini oval, 4-star, 5-star) serve strictly to illustrate the exterior-scattering tier formulas in low dimension and to validate the 2D boundary-element implementation.
2. **Separable balls, annuli, and spherical shells:** N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher prove all-eigenvalue Pólya bounds for balls and sectors [FLPS23] and higher-dimensional Neumann balls [FLPS26], while G. Dai and Y. Sun [DS26] treat concentric planar Neumann annuli and Y. Li [Li26] treats concentric Neumann spherical shells. R. L. Frank and S. Larson [FL24] obtain semiclassical Riesz-mean inequalities ($\gamma < 1$) on convex domains.
3. **Unrefereed convex-body Neumann preprints:** P. Wu and Q. Peng [WP26d] post an unrefereed Zenodo preprint claiming an asymptotic $+B_d/2$ Neumann boundary surplus on bounded open convex bodies in all $d \ge 2$ via an interior commutator method; our exterior-scattering proof recovers $+B_d/2$ independently and extends the exterior-scattering mechanism to large-shadow non-convex and perforated domains.
4. **Companion Dirichlet exterior-scattering papers:** Earlier companion work developed exterior-scattering proofs of asymptotic Dirichlet Pólya bounds for strictly convex bodies [Per26e] and for smooth weakly convex and large-shadow non-convex exterior-nontrapping domains [Per26f]. Here we establish the mirror Neumann duality and unsmoothed exterior scattering-phase asymptotics in full (Theorem 1), Vasy total-field microlocal propagation and total-field outgoing extraction for both Neumann and Dirichlet data (Theorem 2), the tiered-harmonic unitarity mechanism (Theorem 3), the exact symplectic single-bounce reduction $\rho^{(1)} > \frac{319}{384}$ (and $\rho^{(1)} > \frac{791}{986}$ via Santaló conservation) with zero periodic-orbit theorems (Lemma 5), and the perforated-domain bracketing theorem (Theorem 5; note that a ball minus a concentric ball is simply connected in $d \ge 3$, so we refer to domains with multiple boundary components as perforated domains in general $d \ge 2$).

Four explicit scope boundaries govern every statement below. First, all spectral inequalities proved in this paper are asymptotic ($k \ge K_0(\Omega)$, non-effective) with remainder $o(k^{d-1})$; no all-$k$ inequality and no effective formula for $K_0(\Omega)$ are claimed. Second, on general non-convex exterior-nontrapping domains, every unconditional theorem in this paper stays at degree $N = 2$ (requiring zero periodic-orbit theorems); degree $N = 3$ bounds on general non-convex domains ($P_3^{+,\mathrm{rat}}$ and Vaaler $P_3^{\mathrm{V}}$) are stated conditional on the hypothesis $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$, since [Vor94] and [GK12] apply to interior billiards and transfer unconditionally only on smooth convex domains via the global conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$. Third, for Theorem 5's explicit hole-area criterion $\sum_i |\partial H_i| < c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$, each fixed hole $H_i$ requires a two-term upper bound $N_N(H_i, k^2) \le W_d + B_d + o(k^{d-1})$ (and pairwise disjoint closures $\overline{H_i} \cap \overline{H_j} = \emptyset$, with connected remainder if calling $\Omega$ a domain), whereas the scaled-hole statement $\Omega_\varepsilon$ needs no two-term hypothesis on the holes and holds for every sufficiently small $\varepsilon > 0$. Fourth, rigorous directed-rounding interval certificates (implemented in ISO C99 in Section 6.4) are kept strictly separate from non-certified corroborating floating-point and Monte Carlo estimates (Section 6.5), and the disconnected two-disk boundary-element run in Section 6.3 is a trapping configuration outside Theorem 2 labeled separately as an out-of-scope numerical stress test.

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

*3. (Two-Term Exterior Neumann Scattering-Phase Asymptotic in All $d \ge 2$.) If in addition $\Omega$ is exterior-nontrapping, then as $k \to \infty$,*
$$s_{\mathrm{ext}}^N(\Omega, k^2) \;=\; W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1}).$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-1
label: PROVED
-->

*Proof of Theorem 1.* We prove Parts (1) and (2) unconditionally via a $\delta'$-interaction homotopy, uniform forbidden-arc form comparison, and resolvent-power trace smoothness [Yaf07] in Steps 1.1-1.5, and prove Part (3) unconditionally in all $d \ge 2$ via compact torus comparison [Saf89] and dilation-commutator unsmoothing [DG14] in Step 1.6.

## Step 1.1: The $\delta'$-Interaction Quadratic-Form Family {#sec.step11}

For $\beta \in (0, \infty)$, define the jump-penalization ($\delta'$-interaction) quadratic form on $\mathcal{D} = H^1(\Omega) \oplus H^1(\Omega^c)$ (writing $u = (u_{\mathrm{int}}, u_{\mathrm{ext}}) \in \mathcal{D}$ with boundary traces $\gamma_- u := \gamma_{\partial\Omega} u_{\mathrm{int}}$ and $\gamma_+ u := \gamma_{\partial\Omega} u_{\mathrm{ext}}$ in $H^{1/2}(\partial\Omega)$) by
$$q_\beta(u) := \int_\Omega |\nabla u_{\mathrm{int}}|^2\,dx + \int_{\Omega^c} |\nabla u_{\mathrm{ext}}|^2\,dx + \beta \int_{\partial\Omega} |\gamma_+ u - \gamma_- u|^2\,d\sigma.$$
By the Sobolev trace theorem on smooth $\partial\Omega$, $\|\gamma_+ u - \gamma_- u\|_{L^2(\partial\Omega)}^2 \le C\|u\|_{\mathcal{D}}^2$, so $q_\beta$ is densely defined, symmetric, non-negative, and closed on $\mathcal{D}$ for every $\beta > 0$. By Kato's first representation theorem [Kat95, Theorem VI.2.1], $q_\beta$ defines a unique self-adjoint operator $H_\beta \ge 0$ on $L^2(\mathbb{R}^d)$, with $\sigma(H_\beta) \subset [0, \infty)$.

Integrating by parts and applying elliptic transmission regularity on smooth $\partial\Omega$ [BLL13, Theorem 3.16; BEL14], every $u = (u_{\mathrm{int}}, u_{\mathrm{ext}}) \in \mathrm{dom}(H_\beta)$ obeys $u_{\mathrm{int}} \in H^2(\Omega)$, $u_{\mathrm{ext}} \in H^2(\Omega^c)$, $H_\beta u = (-\Delta u_{\mathrm{int}}, -\Delta u_{\mathrm{ext}})$, and the $\delta'$-transmission condition $\partial_\nu u_{\mathrm{int}} = \partial_\nu u_{\mathrm{ext}} = \beta(\gamma_+ u - \gamma_- u)$ on $\partial\Omega$. We denote the free endpoint by $H_\infty := H_0$ ($\beta = \infty$) and the decoupled Neumann endpoint by $H^N := H_{\mathrm{int}}^N \oplus H_{\mathrm{ext}}^N$ ($\beta = 0$, distinct from $H_0$). For $0 < \beta_1 < \beta_2 < \infty$, $q^N \le q_{\beta_1} \le q_{\beta_2} \le q_0$, so Simon's monotone form convergence theorems [Sim78, Theorems 3.1 and 4.1] yield strong resolvent convergence $H_\beta \to H_0$ as $\beta \uparrow +\infty$ and $H_\beta \to H^N$ as $\beta \downarrow 0^+$.

## Step 1.2: Krein Resolvent, Scaled Boundary Operator, and Trace-Class Continuity {#sec.step12}

For $z \in \mathbb{C} \setminus [0, \infty)$, let $R_0(z) := (H_0 - z)^{-1}$ have Green's kernel $G_z(x - y)$, let $\tau_1 u := \partial_\nu u|_{\partial\Omega}$, and set $\gamma_1(z) := \tau_1 R_0(z): L^2(\mathbb{R}^d) \to H^{1/2}(\partial\Omega)$. Its adjoint is the double-layer potential $\mathrm{DL}_z := \gamma_1(\bar z)^*: H^{-1/2}(\partial\Omega) \to L^2(\mathbb{R}^d)$, solving $(-\Delta - z)w = 0$ in $\Omega \cup \Omega^c$ with $[\partial_\nu w] = 0$ and $\gamma_+ w - \gamma_- w = \phi$ on $\partial\Omega$. Define the hypersingular operator $T(z) := -\tau_1 \mathrm{DL}_z : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$ (understood as the finite-part normal trace of the double layer). At $z = -1$, Green's identity on $\Omega \cup \Omega^c$ gives
$$\langle \phi, T(-1)\phi \rangle_{\partial\Omega} = \int_{\Omega \cup \Omega^c} (|\nabla w|^2 + |w|^2)\,dx \ge c_0 \|\phi\|_{H^{1/2}(\partial\Omega)}^2,$$
so $T(-1)$ is strictly positive, symmetric, and boundedly invertible from $H^{1/2}(\partial\Omega)$ to $H^{-1/2}(\partial\Omega)$ (an elliptic pseudodifferential operator of order $+1$ on the compact $C^\infty$ manifold $\partial\Omega$, with unscaled principal symbol $|\xi'|/2$). Solving $\partial_\nu(R_0(z)f + \mathrm{DL}_z\phi) = \beta \phi$ yields Krein's resolvent formula
$$D_\beta(z) := (H_\beta - z)^{-1} - (H_0 - z)^{-1} \;=\; \gamma_1(\bar z)^* \big(\beta I + T(z)\big)^{-1} \gamma_1(z) \qquad (\beta \in [0, \infty)),$$
whose $\beta = 0$ limit (for $z \notin \sigma(H_{\mathrm{int}}^N)$) is $(H^N - z)^{-1} - (H_0 - z)^{-1} = \gamma_1(\bar z)^* T(z)^{-1} \gamma_1(z)$.

Let $\Lambda := (1 - \Delta_{\partial\Omega})^{1/2}$ on $L^2(\partial\Omega)$, so $H^s(\partial\Omega) = \mathrm{dom}(\Lambda^s)$ for $s \ge 0$ and $H^{-s}(\partial\Omega)$ is the completion of $L^2(\partial\Omega)$ under $\|\Lambda^{-s}\cdot\|_{L^2(\partial\Omega)}$, with $\Lambda^{-1/2}$ giving unitary isomorphisms $H^{-1/2}(\partial\Omega) \to L^2(\partial\Omega)$ and $L^2(\partial\Omega) \to H^{1/2}(\partial\Omega)$. By Weyl's law on the $(d-1)$-manifold $\partial\Omega$, $\Lambda^{-s} \in \mathfrak{S}_p(L^2(\partial\Omega))$ for every $p > (d - 1)/s$. Conjugate $\beta I + T(z)$ on both sides by $\Lambda^{-1/2}$ to act on $L^2(\partial\Omega)$:
$$M_\beta(z) := \Lambda^{-1/2}\big(\beta I + T(z)\big)\Lambda^{-1/2} = \Lambda^{-1/2} T(z)\Lambda^{-1/2} + \beta\Lambda^{-1}, \qquad H_i := \Lambda^{-1/2} T(-1)\Lambda^{-1/2} \ge c_0 I,$$
and put $A_\beta := H_i + \beta\Lambda^{-1} \ge c_0 I$ on $L^2(\partial\Omega)$ (with $A_\infty^{-1} := 0$). Because $D_0 := \Lambda^{-1} > 0$ is bounded and injective on $L^2(\partial\Omega)$, $\|A_\beta^{-1}\| \le c_0^{-1}$ uniformly on $[0, \infty]$, $A_\beta^{-1}$ is operator-norm continuous on $[0, \infty)$ (by $A_{\beta_1}^{-1} - A_{\beta_2}^{-1} = (\beta_2 - \beta_1) A_{\beta_1}^{-1}\Lambda^{-1} A_{\beta_2}^{-1}$), and $A_\beta^{-1} \to 0$ strongly on $L^2(\partial\Omega)$ as $\beta \to +\infty$ (by spectral calculus for $H_i^{-1/2}\Lambda^{-1} H_i^{-1/2}$ and injectivity of $\Lambda^{-1}$).

Fix an integer $m > d + 2$ (so $2m > 2d + 4 > d - 1$). Setting $K_+(z) := \gamma_1(\bar z)^*\Lambda^{-1/2}$ and $K_-(z) := \Lambda^{-1/2}\gamma_1(z)$, Krein's formula reads $D_\beta(z) = K_+(z) M_\beta(z)^{-1} K_-(z)$. Differentiating $(m-1)$ times at $z = -1$ expresses $(H_\beta + 1)^{-m} - (H_0 + 1)^{-m}$ as a finite sum of words in $A_\beta^{-1}$, $\partial_z^j M_\beta(-1) = \Lambda^{-1/2}(\partial_z^j T(-1))\Lambda^{-1/2}$ ($j \ge 1$, independent of $\beta$ and of boundary order $-2j$), and $\partial_z^p K_\pm(-1)$ (whose gramian $\Lambda^{-1/2}\gamma_1(-1) R_0(-1)^{2p+2}\gamma_1(-1)^*\Lambda^{-1/2}$ has order $-(4p + 2)$, hence singular values $O(n^{-(2p+1)/(d-1)})$). Every word has total order $-2m < -(d-1)$ and Schatten exponents summing to $1$. By Schatten-Hölder and strong continuity of $A_\beta^{-1}$ on $[0, \infty]$ (via singular-value truncation of the adjacent compact factors),
$$\beta \longmapsto T_\beta - T_\infty := -(H_\beta + 1)^{-m} + (H_0 + 1)^{-m}$$
is continuous from $[0, \infty]$ into $\mathfrak{S}_1(L^2(\mathbb{R}^d))$, vanishing at $\beta = \infty$.

## Step 1.3: Far-Field Flux, Sign Convention, and $\beta$-Monotonicity {#sec.step13}

Define the normalized spectral restriction $F_0(k) : L^2_{\mathrm{comp}}(\mathbb{R}^d) \to L^2(S^{d-1})$ by
$$(F_0(k) f)(\omega) := \sqrt{\frac{k^{d-2}}{2}}\,(2\pi)^{-d/2} \int_{\mathbb{R}^d} e^{-ik x \cdot \omega} f(x)\,dx,$$
so $\langle f, \mathrm{Im} R_0(k^2 + i0) f \rangle = \pi \|F_0(k) f\|_{L^2(S^{d-1})}^2$ and $\mathrm{Im} R_0(k^2 + i0) = \pi F_0(k)^* F_0(k)$. Every outgoing potential $u = R_0(k^2 + i0) f$ (or $w = \mathrm{DL}_{k^2+i0}\phi$) has far-field expansion $u(r\hat x) = \frac{e^{i(kr - \pi(d-1)/4)}}{\sqrt{4\pi k}\,r^{(d-1)/2}} a_u(\hat x) + O(r^{-(d+1)/2})$ with $a_u(\hat x) = 2\pi i (F_0(k) f)(\hat x)$ and outgoing flux $k \lim_{R\to\infty}\int_{\partial B_R} |u|^2\,dS = \pi\|F_0(k) f\|_{L^2(S^{d-1})}^2$.

Set $L_1(k) := \tau_1 F_0(k)^* : L^2(S^{d-1}) \to H^{1/2}(\partial\Omega)$ (with smooth kernel $K_{L_1(k)}(y, \omega) = i k(\nu(y)\cdot\omega)\sqrt{k^{d-2}/2}\,(2\pi)^{-d/2} e^{ik y\cdot\omega}$). For $\phi \in C^\infty(\partial\Omega)$, $w = \mathrm{DL}_{k^2+i0}\phi$ has far-field amplitude $a_w(\hat x) = 2\pi i(L_1(k)^*\phi)(\hat x)$. Applying Green's second identity to $w$ and $\bar w$ on $\Omega$ and $B_R \setminus \overline{\Omega}$ with $[\partial_\nu w] = 0$, $\gamma_+ w - \gamma_- w = \phi$, and Sommerfeld's radiation condition gives, under our standing inner product $\langle u, v \rangle = \int \overline{u}\, v$ (antilinear in the first slot),
$$\mathrm{Im}\langle \phi,\, T(k^2 + i0)\phi \rangle_{\partial\Omega} = -\lim_{R\to\infty} \mathrm{Im}\int_{\partial B_R} \overline{w}\,(\partial_r w)\,dS = -k\lim_{R\to\infty} \int_{\partial B_R} |w|^2\,dS = -\pi \|L_1(k)^*\phi\|_{L^2(S^{d-1})}^2$$
(equivalently $\mathrm{Im}\langle T(k^2 + i0)\phi, \phi \rangle_{\partial\Omega} = +\pi\|L_1(k)^*\phi\|_{L^2(S^{d-1})}^2$). Thus $\mathrm{Im}\,T(k^2 + i0) := \frac{1}{2i}(T(k^2 + i0) - T(k^2 + i0)^*) = -\pi L_1(k) L_1(k)^* \le 0$ with exact constant $-\pi$ in every $d \ge 2$. Conjugating to $L^2(\partial\Omega)$ via $\Lambda^{-1/2}$, put
$$G(k) := \sqrt{\pi}\,\Lambda^{-1/2} L_1(k) : L^2(S^{d-1}) \to L^2(\partial\Omega), \qquad C(k) := G(k) G(k)^* \ge 0,$$
$$H(k) := \Lambda^{-1/2}\,\mathrm{Re}\,T(k^2 + i0)\,\Lambda^{-1/2}, \qquad M_\beta(k) := M_\beta(k^2 + i0) = H(k) + \beta\Lambda^{-1} - i C(k).$$
By the resolvent identity $R_0(k^2 + i0) - R_0(-1) = (k^2 + 1) R_0(k^2 + i0) R_0(-1)$, $T(k^2 + i0) - T(-1)$ has boundary order $-1$, so $P(k) := \Lambda^{-1/2}(T(k^2 + i0) - T(-1))\Lambda^{-1/2} = -K(k) - i C(k)$ is real-analytic into $\mathfrak{S}_\infty(L^2(\partial\Omega))$ (order $-2$), giving $H(k) = H_i - K(k) \ge c_0 I - K(k)$ and $M_\beta(k) = A_\beta + P(k)$. For every $\beta \in (0, \infty)$ and $k > 0$ (and at $\beta = 0$ whenever $k^2 \notin \sigma(H_{\mathrm{int}}^N)$, where $M_0(k)$ is invertible by Step 1.4), stationary scattering theory [Yaf92, Section 5.5; BMN17; BGN18] gives the unitary scattering matrix
$$S_\beta(k) \;=\; I + 2\pi i\, L_1(k)^*(\beta I + T(k^2 + i0))^{-1} L_1(k) \;=\; I + 2i\, G(k)^* M_\beta(k)^{-1} G(k),$$
with $S_\infty(k) = I$ and $S_0(k) = S_N(k)$ (note $S_N(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ extends real-analytically in trace norm to all $k > 0$ because the outgoing exterior Neumann problem has no real poles).

## Step 1.4: Uniform Forbidden Arc and Trace-Norm Continuous Normalized Lift {#sec.step14}

Fix any compact interval $J = [a, b] \subset (0, \infty)$ with $J^2 := [a^2, b^2]$ disjoint from $\sigma(H_{\mathrm{int}}^N)$.

First, $\ker C(k) = \{0\}$ on $L^2(\partial\Omega)$ for every $k \in J$: if $C(k) u = 0$, then $G(k)^* u = 0$, so $\phi := \Lambda^{-1/2} u \in H^{1/2}(\partial\Omega)$ satisfies $L_1(k)^*\phi = 0$, giving vanishing far-field pattern for $w = \mathrm{DL}_{k^2+i0}\phi$. By Rellich's uniqueness lemma [CK19, Lemma 2.12] and unique continuation on connected $\Omega^c$, $w \equiv 0$ in $\Omega^c$, so $\gamma_+ w = 0$ and $\partial_\nu w_{\mathrm{int}} = \partial_\nu w_{\mathrm{ext}} = 0$ on $\partial\Omega$. Since $k^2 \notin \sigma(H_{\mathrm{int}}^N)$, $w \equiv 0$ in $\Omega$, forcing $\phi = \gamma_+ w - \gamma_- w = 0$ and $u = 0$. Consequently $M_\beta(k) = A_\beta(I + A_\beta^{-1} P(k))$ is Fredholm of index $0$ and injective (if $M_\beta(k) u = 0$, then $\mathrm{Im}\langle u, M_\beta(k) u \rangle = -\langle u, C(k) u \rangle = 0$ gives $u = 0$), hence boundedly invertible for all $(k, \beta) \in J \times [0, \infty)$. Likewise, if $S_\beta(k) g = g$, setting $\psi := M_\beta(k)^{-1} G(k) g$ gives $0 = \mathrm{Re}\langle g, (I - S_\beta(k)) g \rangle = \mathrm{Re}(-2i\langle M_\beta(k)\psi, \psi \rangle) = 2\langle C(k)\psi, \psi \rangle$, so $\psi = 0$ and $L_1(k) g = 0$; the real-analytic Herglotz wave $u_g = F_0(k)^* g$ has zero Neumann trace on $\partial\Omega$, hence vanishes in $\Omega$ and on $\mathbb{R}^d$, forcing $g = 0$. Thus $1 \notin \sigma_p(S_\beta(k))$ on $J \times [0, \infty)$.

Second, because $1$ remains in the essential spectrum of $S_\beta(k)$, trace-norm continuity and $1 \notin \sigma_p(S_\beta(k))$ alone do not prevent an eigenphase from disappearing at $2\pi$. We close this via a uniform forbidden-arc form comparison: there exists $L = L(\Omega, J) > 0$, uniform over $k \in J$, such that
$$H(k) + L\, C(k) \ge 0 \quad \text{on } L^2(\partial\Omega) \qquad \forall\, k \in J.$$
Indeed, if there were $L_n \to \infty$, $k_n \in J$, and unit vectors $u_n \in L^2(\partial\Omega)$ with $\langle u_n, (H(k_n) + L_n C(k_n)) u_n \rangle < 0$, passing to $k_n \to k_* \in J$ and $u_n \rightharpoonup u$ would force $\langle u_n, C(k_n) u_n \rangle \to 0$ (by uniform boundedness of $H(k)$ on $J$), hence $\langle u, C(k_*) u \rangle = 0$ by norm continuity and compactness of $C(k)$, so $u = 0$. Norm continuity and compactness of $K(k)$ then yield $K(k_n) u_n \to 0$, contradicting $0 > \langle u_n, H(k_n) u_n \rangle \ge c_0 - \langle u_n, K(k_n) u_n \rangle = c_0 - o(1)$.

Now let $(k, \beta) \in J \times [0, \infty)$ (including $\beta = 0$) and let $s = e^{+ia} \in \sigma(S_\beta(k)) \setminus \{1\}$ with $a \in (0, 2\pi)$ and normalized eigenvector $g \in L^2(S^{d-1})$. Put $\psi := M_\beta(k)^{-1} G(k) g \neq 0$. From $(e^{ia} - 1) g = 2i G(k)^*\psi$, we have $g = (\cot(a/2) - i) G(k)^*\psi$. Multiplying on the left by $G(k)$ and comparing with $G(k) g = M_\beta(k)\psi = (H(k) + \beta\Lambda^{-1} - i C(k))\psi$ cancels $-i C(k)\psi$ and yields
$$(H(k) + \beta\Lambda^{-1})\psi = \cot(a/2)\, C(k)\psi.$$
Pairing with $\psi$, using $\beta\langle \psi, \Lambda^{-1}\psi \rangle \ge 0$ and $H(k) + L C(k) \ge 0$, gives $(\cot(a/2) + L)\langle \psi, C(k)\psi \rangle \ge 0$. Since $\langle \psi, C(k)\psi \rangle > 0$, we obtain $\cot(a/2) \ge -L$ uniformly across all $(k, \beta) \in J \times [0, \infty]$. Setting $\gamma_0(J) := 2\,\mathrm{arccot}(L) \in (0, \pi)$,
$$\sigma\big(S_\beta(k)\big) \subset K_J := \big\{ e^{+ia} : a \in [0, 2\pi - \gamma_0(J)] \big\} \qquad \forall\, (k, \beta) \in J \times [0, \infty].$$
No eigenphase turn can disappear at $a = 2\pi$, and $a \le C_J |e^{ia} - 1|$ on $K_J$.

Third, because $A_\beta^{-1}$ is self-adjoint, uniformly bounded by $c_0^{-1}$, and strongly continuous on $[0, \infty]$ with $A_\infty^{-1} = 0$, while $P(k) \in \mathfrak{S}_\infty$ is norm-continuous and $G(k) \in \mathfrak{S}_1$ is trace-norm continuous on $J$, both $(I + A_\beta^{-1} P(k))^{-1}$ (in operator norm) and $A_\beta^{-1} G(k)$ (in $\mathfrak{S}_1$) are jointly continuous on $J \times [0, \infty]$. Hence $(k, \beta) \mapsto S_\beta(k) - I$ is jointly $\mathfrak{S}_1$-continuous on $J \times [0, \infty]$ with $S_\infty(k) - I = 0$. Fix a smooth closed positively oriented contour $\Gamma_J$ surrounding $K_J$ in the slit plane $\mathbb{C} \setminus \{t e^{-i\gamma_0(J)/2} : t \ge 0\}$ and let $\mathrm{Log}_J$ be the holomorphic logarithm branch there with $\mathrm{Log}_J(1) = 0$ (so $\mathrm{Log}_J(e^{ia}) = +ia$ for $a \in [0, 2\pi - \gamma_0(J)]$). Setting $L_J(U) := \frac{i}{2\pi}\mathrm{Log}_J(U) = \frac{1}{4\pi^2}\oint_{\Gamma_J} \mathrm{Log}_J(z)((z - U)^{-1} - (z - I)^{-1})\,dz \in \mathfrak{S}_1$ yields a trace-norm Lipschitz map on $\{U : \sigma(U) \subset K_J,\; U - I \in \mathfrak{S}_1\}$. Therefore
$$F(\lambda, \beta) := \mathrm{Tr}\big(L_J(S_\beta(\sqrt{\lambda}))\big) = -\sum_{j=1}^\infty \frac{a_j(\beta, \sqrt{\lambda})}{2\pi}$$
converges absolutely, is jointly continuous on $J^2 \times [0, \infty]$ with $F(\lambda, \infty) = 0$, satisfies $\det S_\beta(\sqrt{\lambda}) = e^{-2\pi i F(\lambda, \beta)}$, and at $\beta = 0$ equals $-\sum_{j=1}^\infty \{+\theta_j^N(\sqrt{\lambda})/(2\pi)\}$.

## Step 1.5: Resolvent-Power Smoothness [Yaf07], Integer Normalization, and the Zero Mode {#sec.step15}

Applying Yafaev [Yaf07, Theorem 2.6 and Corollary 2.7] to $T_\beta = -(H_\beta + 1)^{-m}$ ($m > d + 2$, Step 1.2) yields the spectral shift function $\xi(\lambda; H_\beta, H_0)$ (normalized to $0$ on $(-\infty, 0)$) with $\int_0^\infty |\xi(\lambda; H_\beta, H_0)|(\lambda + 1)^{-m-1}\,d\lambda < \infty$ and
$$\Phi_\beta(z) := \mathrm{Tr}_{L^2(\mathbb{R}^d)}\big((H_\beta - z)^{-m} - (H_0 - z)^{-m}\big) = -m \int_0^\infty \xi(\lambda; H_\beta, H_0)\,(\lambda - z)^{-m-1}\,d\lambda \qquad (\mathrm{Im}\,z \neq 0).$$
Splitting $T_{\beta_1} - T_{\beta_2} = V_+ - V_-$ ($V_\pm \ge 0$, $\mathrm{Tr}(V_+) + \mathrm{Tr}(V_-) = \|T_{\beta_1} - T_{\beta_2}\|_{\mathfrak{S}_1}$) gives $m\int_0^\infty |\xi(\lambda; H_{\beta_1}, H_0) - \xi(\lambda; H_{\beta_2}, H_0)|(\lambda + 1)^{-m-1}\,d\lambda \le \|T_{\beta_1} - T_{\beta_2}\|_{\mathfrak{S}_1} \to 0$, so $\beta \mapsto \xi(\cdot; H_\beta, H_0)$ is continuous from $[0, \infty]$ into $L^1(J^2)$.

Next, for fixed $\beta \in [0, \infty)$ and $z \in \mathbb{C}_+$ with $\mathrm{Re}\,z \in J^2$, differentiate Krein's formula $D_\beta(z) = +K_+(z) M_\beta(z)^{-1} K_-(z)$ $(m-1)$ times before cycling the trace. Since $K_-(z) K_+(z) = \Lambda^{-1/2}\gamma_1(z)\gamma_1(\bar z)^*\Lambda^{-1/2} = -M_\beta'(z)$ (the negative sign from $T(z) = -\tau_1 \mathrm{DL}_z$ cancels the $+$ sign in $D_\beta(z)$!), cycling each trace-class summand of order $-2m < -(d-1)$ yields
$$\Phi_\beta(z) = -\frac{1}{(m-1)!}\,\mathrm{Tr}_{L^2(\partial\Omega)}\Big(\partial_z^{m-1}\big(M_\beta(z)^{-1} M_\beta'(z)\big)\Big).$$
Because $M_\beta(z)$ and its derivatives continue smoothly across $J^2 + i0$ with $M_\beta(\lambda + i0)$ invertible (Step 1.4), $\Phi_\beta(\lambda + i0) \in C^\infty(J^2)$. Fixing $\eta \in C_c^\infty((0, \infty))$ equal to $1$ near $J^2$ and splitting $\xi = \eta\xi + (1 - \eta)\xi$ inside [Yaf07, Corollary 2.7] makes the $(1 - \eta)\xi$ integral holomorphic across $J^2$ with real boundary values, so taking imaginary boundary values in $\mathcal{D}'(\mathrm{int}(J^2))$ yields $-\frac{\pi}{(m-1)!}\xi^{(m)}(\lambda; H_\beta, H_0) = \mathrm{Im}\,\Phi_\beta(\lambda + i0) \in C^\infty(\mathrm{int}(J^2))$. Hence $\xi(\cdot; H_\beta, H_0)$ has a $C^\infty$ representative on $\mathrm{int}(J^2)$. By Birman-Krein, $n(\lambda, \beta) := \xi(\lambda; H_\beta, H_0) - F(\lambda, \beta) \in \mathbb{Z}$ a.e., hence constant on $\mathrm{int}(J^2)$ ($n(\lambda, \beta) \equiv n_J(\beta)$), and continuous on $[0, \infty]$ by $L^1(J^2)$-continuity of $\xi$ and $C(J^2)$-continuity of $F$. Thus $n_J(\beta) \equiv n_J(\infty) = 0$; at $\beta = 0$, $\xi(\lambda; H^N, H_0) = F(\lambda, 0) = -\sum_{j=1}^\infty \{+\theta_j^N(\sqrt{\lambda})/(2\pi)\}$ on $\mathrm{int}(J^2)$.

To pass to $s_{\mathrm{ext}}^N$, extend exterior test operators by $0$ on $L^2(\Omega)$: for any $f \in C_c^\infty(\mathbb{R})$, $f(H^N) - f(H_0) = (f(H_{\mathrm{int}}^N) \oplus 0) + ((0 \oplus f(H_{\mathrm{ext}}^N)) - f(H_0))$. Since $f(\mu_n) = -\int_{\mathbb{R}} f'(\lambda)\mathbf{1}_{[\mu_n, \infty)}(\lambda)\,d\lambda$ for every $\mu_n \ge 0$ (including $\mu_0 = 0$ with exact multiplicity $b_0(\Omega)$), the interior trace equals $-\int_{\mathbb{R}} f'(\lambda) N_N(\Omega, \lambda)\,d\lambda$. Meanwhile $H_{\mathrm{ext}}^N$ on connected unbounded $\Omega^c$ has no zero eigenvalue, so $s_{\mathrm{ext}}^N(\Omega, \lambda)$ (normalized to $0$ on $(-\infty, 0)$) satisfies $\mathrm{Tr}((0 \oplus f(H_{\mathrm{ext}}^N)) - f(H_0)) = \int_{\mathbb{R}} f'(\lambda) s_{\mathrm{ext}}^N(\Omega, \lambda)\,d\lambda$. Thus $\xi(\lambda; H^N, H_0) = s_{\mathrm{ext}}^N(\Omega, \lambda) - N_N(\Omega, \lambda)$ a.e. At any interior Neumann eigenvalue $\lambda_0 > 0$ of multiplicity $\mu_0$, block elimination of $M_0(z)^{-1} = (z - \lambda_0)^{-1} P_K G_{\mathrm{int}}^{-1} P_K + B(z)$ (where $K = \ker M_0(\lambda_0 + i0) \cong \ker(H_{\mathrm{int}}^N - \lambda_0)$ and $G_{\mathrm{int}} = -P_K M_0'(\lambda_0 + i0) P_K > 0$ is the interior Gram matrix, with the minus sign from $M_0'(z) = -K_-(z) K_+(z)$) shows that $\Phi_0(z) = \mu_0(\lambda_0 - z)^{-m} + H_0^{\mathrm{reg}}(z)$; subtracting $\mathrm{Tr}_{L^2(\Omega)}((H_{\mathrm{int}}^N - z)^{-m})$ cancels the pole identically and proves that $s_{\mathrm{ext}}^N(\Omega, \lambda)$ extends smoothly across all $\lambda > 0$. Taking the right-continuous representative $\xi(\lambda; H^N, H_0) := s_{\mathrm{ext}}^N(\Omega, \lambda) - N_N(\Omega, \lambda)$ fixes the value everywhere and proves Part (1) for every $k > 0$ with $k^2 \notin \sigma(H_{\mathrm{int}}^N)$.

**Remark 1 (Low-Energy $k \to 0^+$ Channel Cancellation on the Unit Disk $\mathbb{B}^2$).** Although Step 1.4 works at fixed $k > 0$ and never passes through $k \to 0^+$, checking the low-energy limit on $\mathbb{B}^2$ clarifies how opposite-sign channel departures reconcile $\mu_0 = 0$. On $\mathbb{B}^2$, $S_m^N(k) = -H_m^{(2)\prime}(k)/H_m^{(1)\prime}(k)$. As $k \to 0^+$, $Y_1'(k) = 2/(\pi k^2) + (\log(k/2) + \gamma + 1/2)/\pi + O(k^2|\log k|)$, so the $m = 0$ mode (multiplicity $1$) satisfies $\theta_0^N(k)/(2\pi) = -\frac{k^2}{4} + O(k^4|\log k|)$, contributing $+\frac{k^2}{4}$ to $s_{\mathrm{ext}}^N$ and $1 - \frac{k^2}{4}$ to $\{+\theta_0^N/(2\pi)\}$, whereas the $m = \pm 1$ dipole modes (multiplicity $2$) satisfy $\theta_{\pm 1}^N(k)/(2\pi) = +\frac{k^2}{4} - \frac{1}{8} k^4 \log k + O(k^4) = +\frac{k^2}{4} + O(k^4|\log k|)$, contributing $-\frac{k^2}{2}$ to $s_{\mathrm{ext}}^N$ and $+\frac{k^2}{2}$ to $\sum \{+\theta_m^N/(2\pi)\}$, while $|m| \ge 2$ contributes $O(k^{2|m|})$. Summing yields $s_{\mathrm{ext}}^N(\mathbb{B}^2, k^2) = -\frac{k^2}{4} + O(k^4|\log k|)$ (matching the dipole polarizability sign in [SW20]; note [McG13] treats Dirichlet) and $\sum_m \{+\theta_m^N/(2\pi)\} = 1 + \frac{k^2}{4} + O(k^4|\log k|)$, whose sum is identically $1 = N_N(\mathbb{B}^2, k^2)$ for $0 < k < j'_{1,1}$.

Part (2) of Theorem 1 follows by diagonalizing $S_N(k)$ in an orthonormal eigenbasis for $k^2 \notin \sigma(H_{\mathrm{int}}^N)$ and taking right limits $k_n \downarrow k_0$ at any $k_0^2 \in \sigma(H_{\mathrm{int}}^N)$ using right-continuity of $N_N(\Omega, \lambda)$, smoothness of $s_{\mathrm{ext}}^N$, and $\mathfrak{S}_1$-continuity of $Q_N(k)$ (without asserting continuity of $F$ across interior eigenvalues).

## Step 1.6: Unconditional Proof of Part (3) Across All $d \ge 2$ {#sec.step16}

Rather than extrapolating whole-space or planar Dirichlet scattering-phase theorems to curved Neumann boundaries in $d = 2$, we prove Part (3) directly in all dimensions $d \ge 2$ via finite propagation speed, compact torus comparison [Saf89], a $T$-independent local spectral-window bound, and dilation-commutator unsmoothing [DG14].

Set $P_X := H_{\mathrm{ext}}^N$ on $\Omega^c$ (extended by $0$ on $\Omega$) and $P_Y := H_0$ on $\mathbb{R}^d$, and put $\sigma(r) := s_{\mathrm{ext}}^N(\Omega, r^2)$ for $r > 0$, so $\mathrm{Tr}_{\mathrm{rel}}(f(\sqrt{P_X}) - f(\sqrt{P_Y})) = \int_0^\infty f'(r)\sigma(r)\,dr$. As in finite-speed dyadic time partitioning via local Sobolev embedding of order $> d$, $d\sigma$ defines a continuous distribution on even Schwartz test functions.

1. *Compact torus comparison on a fixed time window $T \ge 1$:* Fix even non-negative Schwartz $\rho$ of mass $1$, positive on $[-1, 1]$, with $\mathrm{supp}\,\widehat{\rho} \subset (-1, 1)$, and set $\rho_T(s) := T\rho(Ts)$. Close $\mathbb{R}^d$ on a flat torus $\mathbb{T}_L^d$ of side $L \gg \mathrm{diam}(\Omega) + 10T$ keeping $\Omega$ unchanged, so no regular periodic billiard orbit of length $\le T$ wraps around $\mathbb{T}_L^d$ and any non-wrapping periodic orbit lifts to non-trapping $\Omega^c$. Because the scalar Laplacian has simple reflection and Neumann is a regular self-adjoint elliptic boundary condition, Safarov [Saf89, Theorem 1.2, (1.7), Section 5 (dispensing with Condition 2), Propositions 2.3 and 2.4, and proof of (2.10)] applies to both $\mathbb{T}_L^d \setminus \overline{\Omega}$ (Neumann) and $\mathbb{T}_L^d$. Convolving [Saf89, (1.7)] with $\rho_T \ge 0$ (first with shift $\varepsilon > 0$, then $\varepsilon \to 0$) kills all surviving periodic sawtooth terms (whose frequencies exceed $T$), yielding $(\rho_T * N_{\mathbb{T}_L^d \setminus \overline{\Omega}}^N)(k) = c_d(L^d - |\Omega|) k^d + \frac{1}{4} c_{d-1}|\partial\Omega| k^{d-1} + o_T(k^{d-1})$ and $(\rho_T * N_{\mathbb{T}_L^d})(k) = c_d L^d k^d + o_T(k^{d-1})$ ($c_j := \omega_j/(2\pi)^j$). Taking the difference $Y - X$ of odd primitives and transferring from $\mathbb{T}_L^d$ to $\mathbb{R}^d$ by finite propagation speed for $|t| < T$ gives $(\rho_T * \sigma)(k) = W_d(\Omega, k^2) - B_d(\Omega, k^2) + o_T(k^{d-1})$.
2. *Local window bound independent of $T$:* Fix real smooth $\chi, \psi$ with $\chi^2 + \psi^2 = 1$, $\chi = 1$ on a fixed compact ball $K \supset \overline{\Omega}$ independently of $T$. On the torus cap, applying [Saf89, (2.8)-(2.9) and proof of (2.10)] via microlocal splitting of $\psi^2$ into a good part avoiding the finite-time exceptional set and a bad part of arbitrarily small phase volume $a_{\mathrm{bad}} \to 0$ shows that the $\psi^2$-weighted smoothed count has leading coefficient $c_d\int\psi^2$ and zero second term. Subtracting from the global smoothed count cancels the $T$-growing torus volume and transfers to open space by finite speed, yielding $\limsup_{k\to\infty} k^{1-d}\mathrm{Tr}(\chi E_{\sqrt{P}}([k - 1/T, k + 1/T])\chi) \le C_\chi/T$ for $P \in \{P_X, P_Y\}$, with $C_\chi$ independent of $T$.
3. *Dilation-commutator unsmoothing [DG14]:* Let $A$ equal $x \cdot \partial_x + d/2$ outside a ball enclosing $\overline{\Omega}$ and $0$ on a neighborhood of $\overline{\Omega}$, and put $C_P := P - \frac{1}{2}[P, A]$ (compactly supported coefficients, equal to $P$ near $\partial\Omega$). Truncating $A$ far beyond propagation range and comparing on a large torus (where $\langle [P, A] u_j, u_j \rangle = 0$ since the truncated $A$ vanishes near $\partial\Omega$) proves $\mathrm{Tr}_{\mathrm{rel}}(P_X f(\sqrt{P_X}) - P_Y f(\sqrt{P_Y})) = \mathrm{Tr}(C_X f(\sqrt{P_X})) - \mathrm{Tr}(C_Y f(\sqrt{P_Y}))$ for even bandlimited Schwartz $f$, and by continuity for all even Schwartz $f$. Away from zero, the signed measure $r^2 d\sigma$ is the difference of localized weighted spectral measures in order $Y - X$. Interior elliptic estimates $\|C_P u\| \le C(1 + r^2)\|\tilde\chi u\|$ on $P u = r^2 u$ (with Hilbert-Schmidt factorization and Cauchy-Schwarz over partitions) bound the total variation of $\sigma$ on $I \subset [k - 1, k + 1]$ by $C \mathrm{Tr}(\tilde\chi E_{\sqrt{P}}(I)\tilde\chi)$, giving $\limsup_{k\to\infty} k^{1-d} |d\sigma|([k - 1/T, k + 1/T]) \le C_1/T$ (and polynomial growth at $T = 1$). Telescoping $|\sigma(k) - \sigma(k - s/T)|$ in at most $1 + |s|$ windows and integrating against $\rho(s)$ yields $\limsup_{k\to\infty} k^{1-d}|\sigma(k) - (\rho_T * \sigma)(k)| \le C'/T$ with $C'$ independent of $T$. Sending $T \to \infty$ proves $s_{\mathrm{ext}}^N(\Omega, k^2) = W_d(\Omega, k^2) - B_d(\Omega, k^2) + o(k^{d-1})$ in all $d \ge 2$.

For literature context, Table 1 reconciles classical exterior scattering-phase sign conventions relative to $s_{\mathrm{ext}}^N(\Omega, k^2) := \xi(k^2; H_{\mathrm{ext}}^N, H_0)$ with $\det S_N(k) = e^{-2\pi i s_{\mathrm{ext}}^N}$.

| Reference | Scope | Authors' Phase Definition | Sign vs $s_{\mathrm{ext}}^N$ | Two-Term Expansion |
|---------------|---------------------|---------------------------|--------------------|-------------------------------|
| [PP82] | $d \ge 3$ (D and N), nontrapping | $e^{-2\pi i s_+} = \det S_+$ | $+s_{\mathrm{ext}}^N$ | $+W_d - B_d + O(k^{d-2})$ |
| [Mel88] | $d \ge 3$ odd, general obstacles | $\frac{1}{2\pi i}\log\det S(k)$ | $-s_{\mathrm{ext}}^N$ | $-W_d + B_d + o(k^{d-1})$ |
| [Rob92, Rob94] | Whole-space & obstacle context | $\xi(\lambda; H, H_0)$ | $+s_{\mathrm{ext}}^N$ | $+W_d - B_d + O(k^{d-2})$ |
| [Chr98] | All $d \ge 2$, compactly supported | $\frac{1}{2\pi i}\log\det S(k)$ | $-s_{\mathrm{ext}}^N + O(1)$ | $-W_d + B_d + o(k^{d-1})$ |
| [SW20] | $d = 2$, even $d$, low $k$ | $\xi(\lambda; H_{\mathrm{ext}}, H_0)$ | $+s_{\mathrm{ext}}^N$ | $-\frac{k^2}{4} + O(k^4|\log k|)$ on $\mathbb{B}^2$ |
| [GMWZ24] | All $d \ge 2$ (Dirichlet review) | $+\frac{1}{2\pi i}\log\det S(k)$ | $-s_{\mathrm{ext}}^D$ | $-W_d - B_d + o(k^{d-1})$ (Dir.) |

: Reconciliation of classical scattering-phase sign conventions in the literature relative to $s_{\mathrm{ext}}^N(\Omega, k^2) = \xi(k^2; H_{\mathrm{ext}}^N, H_0)$ (note that Step 1.6 proves Part (3) directly for Neumann across all $d \ge 2$, including $d = 2$, without relying on [Rob92] or [GMWZ24]).

This completes the proof of Theorem 1.

# Exterior Non-Trapping and Total-Field Propagation {#sec.thm2}

Identify $T^* S^{d-1}$ with $\{(\omega, \eta) \in S^{d-1} \times \mathbb{R}^d : \omega \cdot \eta = 0\}$ equipped with canonical Liouville measure $dz := d\omega\, d\eta$. Each $z = (\omega, \eta)$ parametrizes the directed straight line $L(z) := \{\eta + t\omega : t \in \mathbb{R}\}$. Let $\mathcal{I} := \{z \in T^* S^{d-1} : L(z) \cap \Omega \neq \emptyset\}$ be the interacting region, and let $\mathcal{I}_1 \subset \mathcal{I}$ be the open subset of strictly transverse single-bounce rays: the incoming open half-ray $\{\eta + t\omega : t < t_-(z)\}$ is disjoint from $\overline{\Omega}$ (deleting any earlier grazing contact before first entry), $L(z)$ meets $\partial\Omega$ transversely at its first entry point $y_-(z) = \eta + t_-(z)\omega$ ($t_-(z) := \min\{t \in \mathbb{R} : \eta + t\omega \in \overline{\Omega}\}$) with $\omega \cdot \nu(y_-(z)) < 0$, and the reflected outgoing open half-ray $\gamma_{\mathrm{ref}}(t) = y_-(z) + t\omega'$ ($t > 0$, where $\omega' := \omega - 2(\omega \cdot \nu(y_-(z)))\nu(y_-(z))$) lies strictly inside $\Omega^c$. Define the smooth symplectic exterior scattering map $\kappa : \mathcal{I}_1 \to T^* S^{d-1}$ by $\kappa(\omega, \eta) := (\omega', \pi_{(\omega')^\perp}(y_-(z)))$, where $\pi_{v^\perp}(x) := x - (x \cdot v)v$; $\kappa$ preserves $dz$.

For each integer $p \ge 1$, set
$$\mathcal{I}_p := \bigcap_{j=0}^{p-1} \kappa^{-j}(\mathcal{I}_1), \qquad \mathcal{P}'_m := \{z \in \mathcal{I}_m : \kappa^m(z) = z\}, \qquad \mathcal{G}_p := \mathcal{I}_p \setminus \bigcup_{m=1}^{p} \mathcal{P}'_m,$$
$$\rho(\Omega) := \frac{\mathrm{Vol}_{2d-2}(\mathcal{I})}{\omega_{d-1}|\partial\Omega|}, \qquad \rho^{(p)}(\Omega) := \frac{\mathrm{Vol}_{2d-2}(\mathcal{I}_p)}{\omega_{d-1}|\partial\Omega|}.$$
By Cauchy's surface-area formula, $0 \le \rho^{(p)}(\Omega) \le \cdots \le \rho^{(1)}(\Omega) \le \rho(\Omega) \le 1$, with equality $\rho^{(p)}(\Omega) = \rho(\Omega) = 1$ for every smooth convex domain, and $(\frac{k}{2\pi})^{d-1}\omega_{d-1}|\partial\Omega| = 4 B_d(\Omega, k^2)$. Recall that $\Omega$ is called exterior-nontrapping (in the generalized-geodesic sense of Melrose-Sjöstrand and Vasy [MS78, MS82, Vas08, Definition 1.1(iii)]) if for every $R > 0$ there exists $T(R) < \infty$ such that no generalized broken bicharacteristic in $\overline{\Omega^c}$ (including gliding rays) remains inside $B_R \cap \overline{\Omega^c}$ for a time interval longer than $T(R)$ in either time direction.

```{=latex}
\begin{lemma}[Escape-Function Criterion for Exterior Non-Trapping]\label{lem:20}
```

*Following [MRS77], let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be a bounded open $C^\infty$ domain that is star-shaped about the origin in the sense that $x \cdot \nu(x) \ge 0$ for all $x \in \partial\Omega$. Then $\Omega$ is uniformly exterior-nontrapping: every generalized broken bicharacteristic $(x(t), \xi(t))$ ($|\xi(t)| = 1$) in $\overline{\Omega^c}$ escapes any ball $B_R \supset \overline{\Omega}$ in time $\le 2R$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-20
label: PROVED
-->

*Proof of Lemma 1.* Set $E(t) := x(t) \cdot \xi(t)$ along a unit-speed generalized broken bicharacteristic in $\overline{\Omega^c}$ [Vas08, Definition 1.1(iii)]. In boundary normal coordinates on a collar of $\partial\Omega$ with distance $b > 0$ outside, tangential coordinates and momenta obey Hamilton's equations also at glancing and are locally Lipschitz. The normal momentum $p = \dot b$ has bounded free derivative $F$, jumps from $-a_i$ to $+a_i$ at transverse reflections, and vanishes on the closed glancing set. On any compact collar interval, each outgoing jump requires waiting time at least $a_i/\sup|F|$ before the next contact (except possibly a final truncated interval), so the jumps are summable; integrating on the open complement of the closed glancing set (using zero one-sided $p$ at glancing endpoints) gives $dp = F\mathbf{1}_{\mathrm{free}}\,dt + \sum 2a_i\delta_{t_i}$ with no singular continuous part. At glancing, $F > 0$ is strictly diffractive and contact is isolated, so $dp - F\,dt$ is a non-negative measure supported at contact. Transforming back yields a non-negative outward conormal reaction measure on $\partial\Omega$, proving $dE \ge dt$ distributionally (including across accumulated contacts and infinite-order contact). Since $|E(t)| \le R$ inside $B_R$, the trajectory exits $B_R$ in time at most $2R$. $\square$

Every smooth polar surface $r(\omega) > 0$ ($\omega \in S^{d-1}$, including all 2D and 3D peanuts and stars in Section 6) satisfies $x \cdot \nu(x) = r / \sqrt{1 + |\nabla_{S^{d-1}}\log r|^2} > 0$, and every 2D Cassini oval $F(x, y) := (x^2 + y^2)^2 - 2(x^2 - y^2) + 1 - b^4 = 0$ ($b > 1$) satisfies $x \cdot \nabla F = 2(r^4 + b^4 - 1) > 0$. Thus every single-component non-convex domain studied in Section 6 is strictly star-shaped ($x \cdot \nu > 0$) and hence exterior-nontrapping by Lemma 1.

```{=latex}
\begin{theorem}[Unit-Packet Frame, Total-Field Propagation, Outgoing Extraction, and Periodic Sets]\label{thm:2}
```

*Let $d \ge 2$ and let $\Omega \subset \mathbb{R}^d$ be a bounded open $C^\infty$ exterior-nontrapping domain with connected exterior $\Omega^c$, and let $\bullet \in \{N, D\}$ denote either the Neumann or Dirichlet exterior scattering matrix $S_\bullet(k)$.*

*1. (Explicit Unit-Packet Rotational-Cap Frame.) For $k \ge 16$ and $z = (\omega_0, \eta_0) \in T^* S^{d-1}$, let $\phi_z(\omega; k) := b_k(\omega; \omega_0) e^{-ik\eta_0\cdot\omega}$ with $b_k(\omega; \omega_0) := \widetilde{A}_k \chi(k^{1/4}|\omega - \omega_0|) e^{-\frac{k}{2}|\omega - \omega_0|^2}$ ($\chi \in C_c^\infty([0, 1/2]; [0, 1])$, $\chi \equiv 1$ on $[0, 1/4]$) and $\widetilde{A}_k > 0$ chosen so $\|\phi_z(\cdot; k)\|_{L^2(S^{d-1})} = 1$ identically. Then with $I_k := \int_{S^{d-1}} |b_k(\omega; \omega_0)|^2/|\omega \cdot \omega_0|\,d\omega_0 = 1 + O(k^{-1})$ (independent of $\omega$) and $c_k := (k/(2\pi))^{d-1}/I_k = (k/(2\pi))^{d-1}(1 + O(k^{-1}))$,*
$$\mathrm{Tr}(A) = c_k \int_{T^* S^{d-1}} \langle \phi_z, A \phi_z \rangle\, dz \qquad \forall\, A \in \mathfrak{S}_1\big(L^2(S^{d-1})\big).$$

*2. (Vasy Total-Field Propagation and Polynomial Local Bounds.) Setting $h = 1/k$, let $u$ solve $(-h^2\Delta - 1) u = 0$ in $\Omega^c$ with homogeneous $\bullet \in \{N, D\}$ boundary data and $u - H_h f$ outgoing ($H_h f(x) := \int_{S^{d-1}} e^{ix\cdot\omega/h} f(\omega)\,d\omega$). Then $u$ satisfies a local polynomial bound $\|u\|_{L^2(B)} \le C_B h^{-M_B}\|f\|_{L^2(S^{d-1})}$ on every ball $B$, outgoing solutions to $(-h^2\Delta - 1) w = F$ with $O(h^\infty)$ compact smooth forcing and homogeneous $\bullet$-data have $O(h^\infty)$ local norms and $O(h^\infty)$ far-field amplitude, and any failure of rapid microlocal decay propagates backward along generalized broken bicharacteristics to the incoming end.*

*3. (Missing-Line and Large-Offset Rapid Decay.) Fix $R > \max_{y \in \overline{\Omega}} |y|$. For every integer $N \ge 1$, $\|(S_\bullet(k) - I)\phi_z\|_{L^2(S^{d-1})} \le C_{N, \Omega} k^{-N}(1 + |\eta_0|)^{-N}$ for all $z = (\omega_0, \eta_0)$ with $|\eta_0| > 2R + 2$ and $k \ge 16$; and for every bounded missing ray $z \in T^* S^{d-1} \setminus \overline{\mathcal{I}}$, $\|(S_\bullet(k) - I)\phi_z\|_{L^2(S^{d-1})} = O_z(k^{-\infty})$.*

*4. (Pointwise $m$-Step Microlocal Propagation and Off-Diagonal Decay.) Fix any integer $p \ge 1$ and any $z \in \mathcal{G}_p$. Then for every $1 \le m \le p$, $S_\bullet(k)^m \phi_z$ has $L^2(S^{d-1})$-norm $O_{z, U}(k^{-\infty})$ outside every open neighborhood $U \subset T^* S^{d-1}$ of $\kappa^m(z)$, and consequently*
$$\lim_{k \to \infty} \langle \phi_z, S_\bullet(k)^m \phi_z \rangle = 0 \qquad (1 \le m \le p).$$

*5. (Measure Zero of Periodic Sets Respecting Convexity Boundaries.)*
*(a) For every bounded $C^\infty$ domain $\Omega \subset \mathbb{R}^d$ (convex or non-convex), $\mathcal{P}'_1 = \emptyset$ and $\mathrm{Vol}_{2d-2}(\mathcal{P}'_2) = 0$ elementarily in all $d \ge 2$.*
*(b) If $\Omega \subset \mathbb{R}^d$ is a bounded $C^\infty$ convex domain (flat faces allowed), then $\Psi(\omega, \eta) := (y_-(\omega, \eta), \omega)$ is a diffeomorphism from the full-measure non-glancing subset $\mathcal{I}^\circ \subset \mathcal{I}$ onto the inward billiard phase space $\mathcal{B}_{\mathrm{in}} := \{(y, v) \in \partial\Omega \times S^{d-1} : v \cdot \nu(y) < 0\}$ (its inverse $\Psi^{-1}$ has projection Jacobian $|\omega \cdot \nu(y)|$ relative to unweighted measures, so $\Psi$ preserves Liouville/Santaló flux measure) satisfying $\Psi \circ \kappa = \beta^{-1} \circ \Psi$, where $\beta$ is the interior billiard map. Consequently, $\mathrm{Vol}_{2d-2}(\mathcal{P}'_3) = 0$ in all $d \ge 2$ by [Vor94] and $\mathrm{Vol}_2(\mathcal{P}'_4) = 0$ in $d = 2$ by [GK12].*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-2
label: PROVED
-->

*Proof of Theorem 2.*

*(1) Exact unit-packet frame.* On $\mathrm{supp}\,b_k(\cdot; \omega_0)$ ($k \ge 16$), $|\omega - \omega_0| \le \frac{1}{2} k^{-1/4} \le \frac{1}{4}$ implies $\omega \cdot \omega_0 \ge \frac{31}{32} > 0$, and orthogonal projection $x' = \pi_{\omega_0^\perp}(\omega')$ gives $d\omega' = dx'/(\omega' \cdot \omega_0)$. Fourier inversion in $\eta_0 \in \omega_0^\perp$ yields $\int_{\omega_0^\perp} \phi_{\omega_0, \eta_0}(\omega)\langle \phi_{\omega_0, \eta_0}, f \rangle\, d\eta_0 = (2\pi/k)^{d-1}(|b_k(\omega; \omega_0)|^2/|\omega \cdot \omega_0|) f(\omega)$. Integrating over $\omega_0 \in S^{d-1}$ with $O(d)$-invariance gives the exact resolution of the identity with $c_k = (k/(2\pi))^{d-1}/I_k = (k/(2\pi))^{d-1}(1 + O(k^{-1}))$, and singular-value decomposition + Fubini-Tonelli gives the trace formula.

*(2) Total outgoing solution, lacunary wave lift, and Vasy propagation [Vas08].* Set $h = 1/k$, normalize angular scattering $S_\bullet(k)$ to be the identity on free space, and let $u$ be the unique total solution of $(-h^2\Delta - 1) u = 0$ in $\Omega^c$ with homogeneous $\bullet \in \{N, D\}$ boundary condition and $u - H_h f$ outgoing (Fredholm via cutting on an enclosing sphere with the outgoing free Dirichlet-to-Neumann map, and uniqueness by imaginary flux, Rellich, and unique continuation). Fix $\theta \in C^\infty(\mathbb{R}^d)$ equal to $0$ near $\overline{\Omega}$ and $1$ farther out. Applying $(-h^2\Delta - 1)$ and outgoing uniqueness yields
$$\theta u = H_h f + R_{0,h}^+\big([-h^2\Delta, \theta]\, u\big) \qquad \text{on } \mathbb{R}^d, \qquad R_{0,h}^+ := (-h^2\Delta - 1 - i0)^{-1}.$$
Off the compact annulus $\mathrm{supp}(\nabla\theta)$, the outgoing free kernel is a symbol times $e^{i|x-y|/h}$ by the Hankel formula (carrying no inward wavefront at larger radii for polynomially bounded sources and satisfying polynomial local operator bounds on bounded sets).

For any polynomially locally bounded family solving $(-h^2\Delta - 1) u_h = O(h^\infty)$ smoothly with homogeneous $\bullet$-data, any failure of rapid microlocal decay along a sequence persists on a lacunary subsequence $k_{j+1} > 4 k_j$ ($h_j = 1/k_j$). Form $U(t, x) := \sum_{j=1}^\infty k_j^{-M} e^{-ik_j t} u_{1/k_j}(x)$ with $M$ chosen (by local elliptic regularity) for local $H^1$ convergence. Then $(\partial_t^2 - \Delta) U \in C^\infty$, and the weak Neumann identity [Vas08, (8.1)] (for $\bullet = N$) or Dirichlet condition (for $\bullet = D$) holds termwise. Localizing in time by a smooth function of nonzero integral and Fourier transforming at $\tau = -k_j$ isolates the $j$-th term modulo $O(k_j^{-\infty})$ by lacunarity, lifting spatial symbols $b(x, hD)$ to $b(x, D/|\tau|)$ (in tangential and scaled normal b-variables at $\partial\Omega$); conversely rapid spatial decay in a slightly larger cone yields empty lifted wavefront. Thus Vasy [Vas08, Theorems 8.1 and 8.5] propagates any failure of rapid decay backward along a complete generalized broken bicharacteristic to the incoming end.

To prove the local polynomial bound by contradiction, suppose $\|u_h\|_{L^2(B)}$ on a ball $B$ enclosing $\mathrm{supp}(\nabla\theta)$ with room to spare grows faster than every power of $k$ along a sequence for unit $\|f_h\|_{L^2(S^{d-1})} = 1$. Dividing by $\|u_h\|_{L^2(B)}$ gives a common polynomial local bound on every larger ball (via $\theta u = H_h f + R_{0,h}^+[-h^2\Delta, \theta] u$ and interior elliptic estimates) while incoming data become $O(h^\infty)$. The lifted wave has empty incoming wavefront, hence empty wavefront everywhere by exterior non-trapping and [Vas08, Theorems 8.1 and 8.5], contradicting unit $L^2(B)$ norm. The identical contradiction proof applies to outgoing solutions of $(-h^2\Delta - 1) w_h = F_h$ with compact smooth forcing bounded polynomially in every fixed Sobolev order (taking $\theta = 0$ on $\mathrm{supp}\,F_h$); in particular $O(h^\infty)$ compact smooth forcing produces $O(h^\infty)$ local solutions and $O(h^\infty)$ outgoing far-field amplitude.

*(3) Missing-line and large-offset rapid decay (with zero omitted Neumann boundary cutoff term).* For $|\eta_0| > 2R + 2$, pick $\chi_0 \in C^\infty(\mathbb{R}^d)$ equal to $0$ on $B_{R + 1/2} \supset \overline{\Omega}$ and $1$ outside $B_{R + 1}$, and set $\widetilde{u} := \chi_0 H_h\phi_z$. Because $\widetilde{u} \equiv 0$ on a neighborhood of $\partial\Omega$, it satisfies BOTH homogeneous Dirichlet and homogeneous Neumann conditions identically (with zero boundary derivative of $\chi_0$ on $\partial\Omega$), while $(-h^2\Delta - 1)\widetilde{u} = [-h^2\Delta, \chi_0] H_h\phi_z$ is supported in $\{R + 1/2 \le |x| \le R + 1\}$. There $|\nabla_{S^{d-1}}((x - \eta_0)\cdot\omega)| = |\pi_{\omega^\perp}(x - \eta_0)| \ge \frac{1}{4}|\eta_0|$ on $\mathrm{supp}\,b_k$, so repeated angular integration by parts gains $(h^{1/2}/|\eta_0|)^M$ for every $M \ge 1$. Multiplying the compact forcing by $\langle\eta_0\rangle^N$ and applying Part (2) by linearity yields $\|(S_\bullet(k) - I)\phi_z\|_{L^2(S^{d-1})} \le C_{N, \Omega} k^{-N}(1 + |\eta_0|)^{-N}$ for every $N \ge 1$. For any individual bounded missing ray $z \in T^* S^{d-1} \setminus \overline{\mathcal{I}}$, cutting $H_h\phi_z$ to $0$ on a $\delta_z/2$-neighborhood of $\overline{\Omega}$ ($\delta_z := \mathrm{dist}(L(z), \overline{\Omega}) > 0$) yields compact $O_z(k^{-\infty})$ forcing with zero boundary data and hence $\|(S_\bullet(k) - I)\phi_z\|_{L^2(S^{d-1})} = O_z(k^{-\infty})$ by Part (2).

*(4) Total-field plane-transform outgoing extraction, time reversal, and iteration.* For $z \in \mathcal{I}_1$, the angular phase $-\eta_0 \cdot \omega/h$ localizes $H_h\phi_z$ to the single oriented line $L(z)$ by stationary phase, while the scattered part has no inward wavefront in the outer incoming annulus. By Part (2), every wavefront point of the total solution $u$ propagates backward to the incoming end; since $z \in \mathcal{I}_1$ has a unique strictly transverse hit at $y_-(z)$ and no re-hit along the reflected ray, the only possible outgoing wavefront of $u$ is $L(\kappa(z))$. To extract the **total** outgoing field directly (avoiding the shadow-continuation error of a lone reflected wave), take a plane $x = R e + y$ ($y \perp e$) beyond $\mathrm{supp}(\nabla\theta)$ and form the semiclassical Fourier transform $\widehat{u}(R, p) := (2\pi h)^{-(d-1)}\int_{e^\perp} e^{-i y\cdot p/h} u(R e + y)\, dy$ with $q := \sqrt{1 - |p|^2}$ ($|p| < 1$). On this plane,
$$\big(S_\bullet(k) f\big)(p + q e) = q\, e^{-i R q/h}\,\tfrac{1}{2}\big(1 + h D_R / q\big)\,\widehat{u}(R, p), \qquad D_R := -i\partial_R,$$
because $H_h f$ contributes $f(p \pm q e) e^{\pm i R q/h}/q$ (whose negative root is annihilated identically by $\frac{1}{2}(1 + h D_R/q)$) while $R_{0,h}^+$ contributes only the positive root with scattered outgoing angular density divided by $q$. Working in charts $q > c > 0$, non-stationary phase localizes $y$ to a bounded set modulo $O(h^\infty \langle y \rangle^{-\infty})$ (for the annular source, the tangential distance gradient approaches $1$, separated from $|p| \le \sqrt{1 - c^2}$; for the free field, $y$-Fourier projection to the two roots and non-stationary angular phase yield rapid decay outside a compact $y$-set). On that compact $y$-set, the plane formula maps the positive-root outgoing line $L(\kappa(z))$ to angular covector minus its transverse offset, so outside every neighborhood of $\kappa(z)$ the angular $L^2$-norm of $S_\bullet(k)\phi_z$ is $O(h^\infty) = O(k^{-\infty})$. The identical propagation and plane extraction apply to any polynomially smooth family microlocalized at a single phase point. Iterating $m \le p$ times on $z \in \mathcal{G}_p$ (by microlocalizing to a compact neighborhood of $\kappa^j(z)$ at each step and discarding the $O(k^{-\infty})$ complement by unitarity of $S_\bullet(k)$; or using time reversal $S_\bullet(k)^* = J S_\bullet(k) J$ with $(J f)(\omega) := \overline{f(-\omega)}$ for $m = 2$) localizes $S_\bullet(k)^m \phi_z$ to $\kappa^m(z)$ modulo $O(k^{-\infty})$ in $L^2(S^{d-1})$. Because $z \in \mathcal{G}_p$ implies $\kappa^m(z) \neq z$ for all $1 \le m \le p$, disjoint microlocal cutoffs give $\langle \phi_z, S_\bullet(k)^m \phi_z \rangle \to 0$.

*(5) Measure zero of periodic sets and convex conjugacy.* For (a), $\omega \cdot \nu(y_-(z)) < 0$ forces $\omega' \neq \omega$ ($\mathcal{P}'_1 = \emptyset$), and if $\kappa^2(z) = z$ then the two distinct reflection points $y_1, y_2$ would lie on both directed lines $L(z)$ and $L(\kappa(z))$, forcing collinearity $\omega' = -\omega$ and normal incidence $\omega = -\nu(y_1)$, a $(d - 1)$-dimensional submanifold of $(2d - 2)$-dimensional $T^* S^{d-1}$, so $\mathrm{Vol}_{2d-2}(\mathcal{P}'_2) = 0$. For (b), on a smooth convex domain $\Omega$, $\Psi(\omega, \eta) = (y_-(\omega, \eta), \omega)$ is a diffeomorphism from $\mathcal{I}^\circ$ onto $\mathcal{B}_{\mathrm{in}}$ whose inverse $\Psi^{-1}(y, v) = (v, \pi_{v^\perp}(y))$ has projection Jacobian $|v \cdot \nu(y)|$ relative to unweighted measures, so $\Psi$ is measure-preserving between $d\omega\, d\eta$ and the Santaló flux measure $|v \cdot \nu(y)|\, d\sigma(y)\, dv$ [San76]. Given $(y, v) \in \mathcal{B}_{\mathrm{in}}$ and $z = \Psi^{-1}(y, v)$, exterior reflection sends $v$ to $v_{\mathrm{arr}} := v - 2(v \cdot \nu(y))\nu(y)$; because $\Omega$ is convex and $v_{\mathrm{arr}} \cdot \nu(y) > 0$, the directed line $L(\kappa(z)) = \{y + t v_{\mathrm{arr}}\}$ enters $\Omega$ at the backward interior hit $y_- = y - \ell' v_{\mathrm{arr}}$, giving $\Psi(\kappa(\Psi^{-1}(y, v))) = (y_-, v_{\mathrm{arr}}) = \beta^{-1}(y, v)$. Thus $\mathcal{P}'_m \cap \mathcal{I}^\circ = \Psi^{-1}(\mathrm{Fix}(\beta^m))$, and [Vor94] ($m = 3$, all $d \ge 2$) together with [GK12] ($m = 4$, $d = 2$) completes the proof. $\square$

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

For zero-periodic-orbit theorems ($N = 2$), a degree-2 three-term rational minorant keeps the penalty small on both the multi-bounce complement and the second-tier harmonic.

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
$$Q_{N,\bullet}(k) \;=\; -\sum_{p=1}^N \mathrm{Re}_{\mathrm{op}}\!\Big((a_p \mp i b_p)\big(S_\bullet(k)^p - I\big)\Big)$$
(with $a_p - i b_p$ for Neumann and $a_p + i b_p$ for Dirichlet, since $\mathrm{Re}((a_p \mp i b_p) e^{i p \theta}) = a_p\cos(p\theta) \pm b_p\sin(p\theta)$). Since $S_\bullet(k) - I \in \mathfrak{S}_1(L^2(S^{d-1}))$ and $S_\bullet(k)^p - I = (S_\bullet(k) - I)\sum_{q=0}^{p-1} S_\bullet(k)^q \in \mathfrak{S}_1$, every summand is individually trace-class. Applying Theorem 2(1) yields $\mathrm{Tr}(Q_{N,\bullet}(k)) = c_k \int_{T^* S^{d-1}} \langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle\,dz$.

Fix $R > \max_{y \in \overline{\Omega}} |y|$ and set $B_R := \{z = (\omega, \eta) \in T^* S^{d-1} : |\eta| \le 2R + 2\}$ (compact, containing $\overline{\mathcal{I}}$). Split the trace integral into $\{|\eta| > 2R + 2\}$ and $B_R$:

1. *Unbounded tail $\{|\eta| > 2R + 2\}$:* Telescoping $\|(S_\bullet(k)^p - I)\phi_z\| \le p\|(S_\bullet(k) - I)\phi_z\|$ and applying Theorem 2(3) with $M \ge d + 1$ yields $|\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle| \le C_{M,\Omega} k^{-M}(1 + |\eta|)^{-M}$, so $c_k \int_{|\eta| > 2R + 2} |\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle|\, dz = O(k^{-\infty})$.
2. *Bounded impact set $B_R$:* Because $P_N(x) \ge -m$ everywhere and $\|\phi_z\|_{L^2} = 1$, we have the uniform lower bound $\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle \ge -m$ for every $z \in B_R$ and every $k \ge 16$ (so $\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle + m \ge 0$ on $B_R$). Moreover, $\partial\mathcal{I}$ (the smooth image of the $(2d-3)$-dimensional unit tangent bundle $S(T\partial\Omega)$) and $\bigcup_{p=1}^N \mathcal{P}'_p$ have measure zero. Pointwise on $B_R$:
   - On $B_R \setminus \overline{\mathcal{I}}$, Theorem 2(3) gives $\lim_{k\to\infty} \langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle = 0$.
   - On each stratum $\mathcal{G}_j \setminus \mathcal{G}_{j+1}$ ($1 \le j \le N$, with $\mathcal{G}_{N+1} := \emptyset$), Theorem 2(4) gives $\langle \phi_z, S_\bullet(k)^p \phi_z \rangle \to 0$ for $1 \le p \le j$, while unitarity $\|S_\bullet(k)\| = 1$ bounds $|\langle \phi_z, S_\bullet(k)^p \phi_z \rangle| \le 1$ for $j + 1 \le p \le N$, yielding $\liminf_{k\to\infty} \langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle \ge c_j := \mu_0 - \sum_{p=j+1}^N r_p$.
   - On $\mathcal{I} \setminus \mathcal{G}_1$, $\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle \ge -m$.

Applying Fatou's lemma to the non-negative function $\langle \phi_z, Q_{N,\bullet}(k)\phi_z \rangle + m$ on $B_R$, subtracting $m\,\mathrm{Vol}_{2d-2}(B_R)$ (since $\int_{B_R} \mathbf{1} = \mathrm{Vol}_{2d-2}(B_R) < \infty$), dividing by $4 B_d(\Omega, k^2) = (k/(2\pi))^{d-1}\omega_{d-1}|\partial\Omega|$, and using $c_k = (k/(2\pi))^{d-1}(1 + O(k^{-1}))$ and $\mathrm{Vol}(\mathcal{G}_j) = \mathrm{Vol}(\mathcal{I}_j) = \omega_{d-1}|\partial\Omega|\,\rho^{(j)}(\Omega)$, summation by parts yields
$$\liminf_{k \to \infty} \frac{\mathrm{Tr}(Q_{N,\bullet}(k))}{4 B_d(\Omega, k^2)} \;\ge\; c_N \rho^{(N)} + \sum_{j=1}^{N-1} c_j\big(\rho^{(j)} - \rho^{(j+1)}\big) - m\big(\rho - \rho^{(1)}\big) \;=\; \mu_0 \rho^{(1)} - \sum_{p=2}^N r_p\big(\rho^{(1)} - \rho^{(p)}\big) - m\big(\rho - \rho^{(1)}\big). \quad \square$$

Remarkably, Liouville measure preservation of $\kappa$ eliminates the two-step ratio $\rho^{(2)}$ completely in favor of the single-bounce escape ratio $\rho^{(1)}$.

```{=latex}
\begin{lemma}[Symplectic Single-Bounce Reduction and Hull-Contact Criterion]\label{lem:35a}
```

*Let $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) be any bounded open $C^\infty$ domain. Then:*

*1. (Exact Symplectic Inclusion.) $\kappa(\mathcal{I}_1) \subset \mathcal{I}$, and consequently*
$$\rho^{(1)}(\Omega) - \rho^{(2)}(\Omega) \;\le\; \rho(\Omega) - \rho^{(1)}(\Omega) \;\le\; 1 - \rho^{(1)}(\Omega).$$

*2. (Single-Parameter Zero-Periodic-Orbit Criteria.) For $P_2^{\mathrm{fl,rat}}$,*
$$L_2(\Omega; P_2^{\mathrm{fl,rat}}) \;\ge\; \frac{288}{625}\,\rho^{(1)}(\Omega) - \frac{83}{625},$$
*so the reduced lower bound exceeds $\frac{1}{4}$ if and only if $\rho^{(1)}(\Omega) > \frac{319}{384} \approx 0.83073$ (a sufficient condition for $4 L_2(\Omega; P_2^{\mathrm{fl,rat}}) > 1$). Furthermore, counting the disjoint injective images of the first two regular collisions into the boundary state space yields the Santaló bounce-count conservation inequality $2\rho(\Omega) - \rho^{(1)}(\Omega) \le 1$, i.e. $\rho(\Omega) - \rho^{(1)}(\Omega) \le \frac{1 - \rho^{(1)}(\Omega)}{2}$, which tightens the reduced lower bound to $4 L_2(\Omega; P_2^{\mathrm{fl,rat}}) - 1 \ge \frac{986\rho^{(1)}(\Omega) - 791}{625}$, sufficient for strict positivity whenever $\rho^{(1)}(\Omega) > \frac{791}{986} \approx 0.80223$.*

*3. (Analytic Hull-Contact Fraction Criterion.) Let $\partial\Omega_{\mathrm{conv}} := \partial\Omega \cap \partial\mathrm{conv}(\overline{\Omega})$ and $\alpha_{\mathrm{conv}}(\Omega) := \mathcal{H}^{d-1}(\partial\Omega_{\mathrm{conv}})/|\partial\Omega|$. Then $\rho^{(1)}(\Omega) \ge \alpha_{\mathrm{conv}}(\Omega)$. Hence every smooth exterior-nontrapping domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) with hull-contact fraction $\alpha_{\mathrm{conv}}(\Omega) > \frac{319}{384}$ satisfies strict asymptotic Neumann Pólya with zero periodic-orbit theorems and zero numerical computation. In particular, this holds for shallow smooth radial graphs $r(\omega) = 1 - \varepsilon h(\omega)$ over $S^{d-1}$ ($h \in C^\infty(S^{d-1})$, $h \ge 0$, small support) whenever $\varepsilon > 0$ is small enough that $r(\omega) > 0$ (strictly star-shaped, hence exterior-nontrapping by Lemma 1) and the measured hull-contact fraction $\alpha_{\mathrm{conv}}(\Omega)$ exceeds $\frac{319}{384}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-35a
label: PROVED
-->

*Proof of Lemma 5.* For (1), let $z = (\omega, \eta) \in \mathcal{I}_1$. Because $\omega \cdot \nu(y_-(z)) < 0$, the reflected direction $\omega'$ satisfies $\omega' \cdot \nu(y_-(z)) = -\omega \cdot \nu(y_-(z)) > 0$, so $y_-(z) - \varepsilon\omega' \in \Omega$ for small $\varepsilon > 0$. Thus $L(\kappa(z))$ meets $\Omega$, proving $\kappa(\mathcal{I}_1) \subset \mathcal{I}$. Since $\mathcal{I}_2 = \mathcal{I}_1 \cap \kappa^{-1}(\mathcal{I}_1)$, we have $\kappa(\mathcal{I}_1 \setminus \mathcal{I}_2) = \kappa(\mathcal{I}_1) \setminus \mathcal{I}_1 \subset \mathcal{I} \setminus \mathcal{I}_1$. Liouville measure preservation of $\kappa$ divided by $\omega_{d-1}|\partial\Omega|$ gives $\rho^{(1)} - \rho^{(2)} \le \rho - \rho^{(1)} \le 1 - \rho^{(1)}$. Substituting (1) into $L_2(\Omega; P_2^{\mathrm{fl,rat}}) = \frac{41}{125}\rho^{(1)} - \frac{13}{125}(\rho^{(1)} - \rho^{(2)}) - \frac{18}{625}(\rho - \rho^{(1)})$ gives $L_2 \ge \frac{288}{625}\rho^{(1)} - \frac{83}{625}$, and $4(\frac{288}{625}\rho^{(1)} - \frac{83}{625}) > 1 \iff 1152\rho^{(1)} > 957 \iff \rho^{(1)} > \frac{319}{384}$ (a sufficient condition for $4 L_2 > 1$). Similarly, mapping the first regular bounce of every $z \in \mathcal{I}^{\mathrm{trans}}$ and the second regular bounce of every $z \in (\mathcal{I} \setminus \mathcal{I}_1)^{\mathrm{trans}}$ injectively and disjointly (since reversing the second bounce determines the prior bounce) into the normalized boundary state space of total measure $1$ yields $\rho + (\rho - \rho^{(1)}) \le 1$, i.e. $2\rho - \rho^{(1)} \le 1$; substituting $\rho^{(1)} - \rho^{(2)} \le \rho - \rho^{(1)} \le \frac{1 - \rho^{(1)}}{2}$ into $625 L_2 \ge 205\rho^{(1)} - 83(\rho - \rho^{(1)})$ gives $4 L_2 - 1 \ge (986\rho^{(1)} - 791)/625$, which is positive whenever $\rho^{(1)} > \frac{791}{986}$. For (3), every point $y \in \partial\Omega_{\mathrm{conv}}$ admits a supporting hyperplane separating $\Omega$ from the open exterior half-space $\{x : (x - y) \cdot \nu(y) > 0\}$, so every inward ray hitting $y$ enters from and reflects back into that open half-space. Santaló's formula gives $\mathrm{Vol}_{2d-2}(\mathcal{I}_1) \ge \omega_{d-1}\mathcal{H}^{d-1}(\partial\Omega_{\mathrm{conv}})$, proving $\rho^{(1)}(\Omega) \ge \alpha_{\mathrm{conv}}(\Omega)$. $\square$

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
*and by Lemma 5, $N_N(\Omega, k^2) \ge W_d(\Omega, k^2) + (4(\frac{288}{625}\rho^{(1)} - \frac{83}{625}) - 1) B_d(\Omega, k^2) + o(k^{d-1})$ (and $N_N(\Omega, k^2) \ge W_d(\Omega, k^2) + \frac{986\rho^{(1)} - 791}{625} B_d(\Omega, k^2) + o(k^{d-1})$ under Santaló conservation), giving strict asymptotic Neumann Pólya ($k \ge K_0(\Omega)$, non-effective) whenever*
$$\rho^{(1)}(\Omega) \;>\; \frac{319}{384} \;\approx\; 0.83073 \qquad \text{(or } \rho^{(1)}(\Omega) \;>\; \frac{791}{986} \;\approx\; 0.80223 \text{)}.$$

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

*3. (Unconditional Smooth Weakly Convex Domains, $\rho = \rho^{(j)} = 1$.) For every bounded $C^\infty$ convex domain $\Omega \subset \mathbb{R}^d$ (flat boundary faces permitted), Theorem 2(5)(b) unconditionally yields $N_N(\Omega, k^2) \ge W_d(\Omega, k^2) + c_d B_d(\Omega, k^2) + o(k^{d-1})$ with $c_d = \frac{39}{125}$ (zero periodic-orbit input via $P_2^{\mathrm{fl,rat}}$), $c_d = \frac{1}{3}$ (zero periodic-orbit input via Vaaler $P_2^{\mathrm{V}}$), $c_d = \frac{9}{25}$ (via $P_3^{+,\mathrm{rat}}$ and [Vor94]), $c_d = \frac{1}{2}$ in all $d \ge 2$ (via Vaaler $P_3^{\mathrm{V}}$ and [Vor94]), and $c_2 = \frac{3}{5}$ in $d = 2$ (via Vaaler $P_4^{\mathrm{V}}$ and [GK12]). Here $P_2^{\mathrm{fl,rat}}$ is headlined in Part (1) because its small floor $-\frac{18}{625}$ yields the single-bounce threshold $\frac{319}{384}$ (sharpened to $\frac{791}{986}$ under Santaló conservation), whereas on convex domains $\rho = \rho^{(j)} = 1$ eliminates the floor penalty so Vaaler's $P_2^{\mathrm{V}}$ achieves the sharper zero-periodic-orbit surplus $4(\frac{1}{3}) - 1 = \frac{1}{3}$.*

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
\begin{theorem}[Perforated Smooth Neumann Domains in All $d \ge 2$]\label{thm:36}
```

*Let $d \ge 2$, let $\Omega_{\mathrm{out}} \subset \mathbb{R}^d$ be any smooth bounded domain satisfying $N_N(\Omega_{\mathrm{out}}, k^2) \ge W_d(\Omega_{\mathrm{out}}, k^2) + c_{\mathrm{out}} B_d(\Omega_{\mathrm{out}}, k^2) + o(k^{d-1})$ with $c_{\mathrm{out}} > 0$ (for example, any domain covered by Theorem 4), and let $H_1, \dots, H_m \Subset \Omega_{\mathrm{out}}$ be smooth ($C^\infty$) bounded domains with pairwise disjoint closures ($\overline{H_i} \cap \overline{H_j} = \emptyset$ for $i \neq j$) and connected remainder $\Omega := \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{H_i}$, each satisfying the two-term upper bound $N_N(H_i, k^2) \le W_d(H_i, k^2) + B_d(H_i, k^2) + o(k^{d-1})$ (for example, Euclidean balls, planar ellipses in $d = 2$ whose periodic billiard orbits have measure zero [Tab05], or any smooth Ivrii-admissible holes [Ivr80, SV97]). Whenever*
$$\sum_{i=1}^m |\partial H_i| \;<\; c_{\mathrm{out}}\, |\partial\Omega_{\mathrm{out}}|,$$
*then $\Omega$ satisfies strict asymptotic Neumann Pólya:*
$$N_N(\Omega, k^2) \;\ge\; W_d(\Omega, k^2) + \frac{c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}| - \sum_{i=1}^m |\partial H_i|}{|\partial\Omega_{\mathrm{out}}| + \sum_{i=1}^m |\partial H_i|}\, B_d(\Omega, k^2) + o(k^{d-1}).$$
*Moreover, for arbitrary fixed bounded smooth hole shapes $\widetilde{H}_1, \dots, \widetilde{H}_m$ (with zero Ivrii hypothesis on either $\Omega_{\mathrm{out}}$ or the holes) and distinct interior centers $x_1, \dots, x_m \in \Omega_{\mathrm{out}}$, the perforated domain*
$$\Omega_\varepsilon \;:=\; \Omega_{\mathrm{out}} \setminus \bigcup_{i=1}^m \overline{x_i + \varepsilon\widetilde{H}_i}$$
*satisfies strict asymptotic Neumann Pólya for every sufficiently small $\varepsilon > 0$ (non-effective $k \ge K_0(\Omega_\varepsilon)$).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-36
label: PROVED
-->

*Proof of Theorem 5.* Because the closures $\overline{H_i} \subset \Omega_{\mathrm{out}}$ are pairwise disjoint, $|\Omega| = |\Omega_{\mathrm{out}}| - \sum_i |H_i|$ and $|\partial\Omega| = |\partial\Omega_{\mathrm{out}}| + \sum_i |\partial H_i|$. Variational Neumann bracketing $H^1(\Omega_{\mathrm{out}}) \subset H^1(\Omega) \oplus \bigoplus_{i=1}^m H^1(H_i)$ gives $N_N(\Omega, k^2) \ge N_N(\Omega_{\mathrm{out}}, k^2) - \sum_{i=1}^m N_N(H_i, k^2)$. Substituting the outer lower bound and the assumed two-term upper bound on each $H_i$ yields the displayed surplus formula directly. (Note that when $\Omega_{\mathrm{out}}$ is a unit disk, where the two-term Weyl law holds unconditionally by [Ivr80, SV97], $c_{\mathrm{out}} = 1$ already yields $(1 - r)/(1 + r) > 0$ for an eccentric disk hole of radius $r < 1$ without exterior scattering.)

For the scaled-hole assertion, choose $\varepsilon > 0$ small enough that the closures $\overline{x_i + \varepsilon\widetilde{H}_i} \Subset \Omega_{\mathrm{out}}$ are pairwise disjoint with connected remainder $\Omega_\varepsilon$. By eigenvalue scaling, $N_N(x_i + \varepsilon\widetilde{H}_i, k^2) = N_N(\widetilde{H}_i, (\varepsilon k)^2)$. Applying the unconditional sharp Neumann Weyl remainder $N_N(\widetilde{H}_i, \mu^2) \le W_d(\widetilde{H}_i, \mu^2) + C_i \mu^{d-1} + C_i'$ [PTL81, Ivr80, SV97] to each fixed shape $\widetilde{H}_i$ yields $N_N(x_i + \varepsilon\widetilde{H}_i, k^2) \le W_d(x_i + \varepsilon\widetilde{H}_i, k^2) + C_i \varepsilon^{d-1} k^{d-1} + C_i'$. Choosing $\varepsilon > 0$ small enough that $\sum_{i=1}^m C_i \varepsilon^{d-1} < c_{\mathrm{out}}\,\frac{\omega_{d-1}|\partial\Omega_{\mathrm{out}}|}{4(2\pi)^{d-1}}$ leaves a strictly positive $k^{d-1}$ surplus as $k \to \infty$ (with no scattering analysis on $\Omega_\varepsilon$ required). $\square$

Finally, combining Theorem 3 and Lemma 5 with the unconditional Dirichlet inside-outside duality and exterior scattering-phase asymptotic of the companion paper [Per26f] (version 1.1) improves the single-tier Dirichlet threshold $\rho^{(2)} > \frac{27}{34}$ directly to the single-bounce condition $\rho^{(1)} > \frac{319}{384}$ (and $> \frac{791}{986}$ via Santaló conservation).

```{=latex}
\begin{corollary}[Unified Sharpened Asymptotic Dirichlet Pólya]\label{cor:37}
```

*Assume $N \in \{2, 3, 4\}$ and $\mathrm{Vol}_{2d-2}(\mathcal{P}'_p) = 0$ for all $1 \le p \le N$ (as in Theorem 3, holding unconditionally for $N = 2$ on every smooth domain). Combining Theorem 3 and Lemma 5 with the unconditional Dirichlet inside-outside duality $N_D(\Omega, k^2) \le s_{\mathrm{ext}}^D(\Omega, k^2) - \mathrm{Tr}(Q_{N,D}(k))$ and exterior Dirichlet scattering-phase asymptotic $s_{\mathrm{ext}}^D(\Omega, k^2) = W_d(\Omega, k^2) + B_d(\Omega, k^2) + o(k^{d-1})$ of [Per26f], every smooth exterior-nontrapping domain $\Omega \subset \mathbb{R}^d$ ($d \ge 2$) satisfies*
$$N_D(\Omega, k^2) \;\le\; W_d(\Omega, k^2) - \big(4 L_N(\Omega; P_N) - 1\big) B_d(\Omega, k^2) + o(k^{d-1}).$$
*In particular, all smooth exterior-nontrapping domains with $\rho^{(1)}(\Omega) > \frac{319}{384}$ (or $> \frac{791}{986}$ via Santaló conservation, including domains meeting the hull-contact criterion of Lemma 5(3) and the two ISO C99-certified 3D shapes in Section 6.4) satisfy strict asymptotic Dirichlet Pólya as well, unconditionally with zero periodic-orbit hypotheses.*

```{=latex}
\end{corollary}
```

<!-- statement
id: cor-37
label: PROVED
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
- *Tiered assembly and witnesses:* Degree-2 and degree-3 summation-by-parts identities wired into the master assembly theorems, symplectic reduction to $\rho^{(1)} > 319/384$, the four convex corollaries ($39/125$, $9/25$, $1/2$, $3/5$; the analytic $1/3$ convex case of Theorem 4(3) and the scaled-hole argument of Theorem 5 are proved on paper), perforated-domain bracketing, the unified Dirichlet corollary, rational surplus witnesses matching all five interval-certified lower endpoints of Section 6.4, and a toy algebraic polynomial satisfiability model (not a geometric domain) confirming joint satisfiability of the abstract analytic hypothesis record over the rationals.

All 74 audited declarations (selected among 80 public theorem declarations in the three main modules) depend solely on standard Lean 4 kernel axioms and pass independent kernel checking with exit code 0; exact file paths, declaration names, and commands appear in Section 8.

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

To corroborate $Q_{3,N}^+(k) \ge 0$ and the tiered traces on smooth non-convex planar obstacles, our 2D boundary-element verifier (zero fused multiply-add instructions) solves the Burton-Miller combined-field boundary integral equation [BM71, CK19] $(\frac{1}{2}I - K_k - \frac{i}{k} T_k^{\mathrm{DL}})u = u^{\mathrm{inc}} + \frac{i}{k}\partial_\nu u^{\mathrm{inc}}$ via Maue integration by parts, exact periodic trigonometric differentiation, and Martensen-Kussmaul logarithmic quadrature [CK19, Sections 3.5-3.6]. This removes all interior Dirichlet irregular frequencies, checked at the first Dirichlet zero $k = j_{0,1} = 2.404825557695773$ of the unit disk (maximum discrepancy $1.67 \times 10^{-14}$ over selected diagonal Fourier Rayleigh quotients against the exact Hankel scattering matrix). Every obstacle runs a three-level discretization refinement ladder (levels 0, 1, 2 at $0.80\times$, $1.00\times$, and $1.25\times$ resolution) and a strict Hermitian QL eigensolver with non-convergence abort. Table 4 summarizes the three-level runs.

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

As Table 5 and Figure 2 demonstrate, the observed pre-floor slopes against the finite reference grid grow rapidly with $N_{\mathrm{bdy}}$ ($p_{\mathrm{obs}} = 15.9 \to 29.8$ on Peanut $0.45$, $27.3 \to 46.7$ on 4-star $0.25$, and $18.3 \to 40.6$ on 5-star $0.25$) until double-precision roundoff is reached around $10^{-15}$.

## Zero-Libm Interval Certificates {#sec.num-c99}

To eliminate floating-point and Monte Carlo uncertainty from our certified non-convex examples, a standalone ISO C99 directed-rounding interval certifier is compiled with strict IEEE 754 rounding semantics, disabled floating-point contraction and fused multiply-add instructions, disabled compiler built-ins, and zero linkage to any external math library. Hardware SSE2 upward directed rounding is enabled directly with a runtime self-check; upward operations pass through volatile temporaries, downward operations use negation, square roots are self-verifying, $\pi$ is enclosed in $[3.141592653589788, 3.141592653589797]$ via alternating Taylor partial sums of Machin's arctangent identity, and $\sin$/$\cos$ are Taylor-enclosed on $[0, \pi/2]$.

Three structural properties tie the interval certifier to Lemma 5 and Theorem 4:

1. *Two-sided escape certification matching $\mathcal{I}_1$:* In Santaló boundary coordinates [San76] $(x, v) \in \partial\Omega \times S^{d-1}_+(x)$ (where $v \cdot \nu(x) > 0$), a ray hits $x$ transversely as its first entry point and escapes after one specular reflection if and only if **both** the reflected outgoing half-ray along $v_+ := v$ and the time-reversed incoming half-ray along $v_- := 2(v \cdot \nu(x))\nu(x) - v$ lie strictly in $\Omega^c$. For every boundary-angle cell, the certifier proves strict escape ($F_{\mathrm{lo}} > 0$ out to the receding exterior sphere $B_{R_{\max}}^c$) for **both** $v_+$ and $v_-$ simultaneously; any grazing cell or uncertified cell is discarded, which can only lower the numerator.
2. *Exact symmetry folding:* By dihedral and axial symmetries of the five shapes, the boundary-angle integral is folded over fundamental domains (two-fold quadrant folding for the 2D peanuts, 2D Cassini oval, and 2D 4-star, and northern-hemisphere $\theta \in [0, \pi/2]$ plus azimuthal quadrant $\phi \in [0, \pi/2]$ with the exact quadrant normalization factor $2/\pi$ for 3D axisymmetric shapes), with the denominator evaluated using upper-endpoint boundary measure enclosures including the polar sliver.
3. *Analytic exterior non-trapping:* The interval marcher certifies the lower bound $\rho^{(1)}_{\mathrm{lo}} \le \rho^{(1)}(\Omega)$ only; exterior non-trapping of all five shapes is proved analytically in Lemma 1 because each shape is strictly star-shaped ($x \cdot \nu(x) > 0$ everywhere on $\partial\Omega$).

On Linux x86\_64, binary header inspection confirms zero external math-library linkage, disassembly confirms zero fused multiply-add instructions at both unoptimized and optimized compilation levels, and both builds produce byte-identical output. In Table 6, the rigorous outward-rounded certificates are the exact downward-truncated integer-ratio rational endpoints in the rightmost column (which imply exact reduced bounds $4 L_2 \ge 1.0797568$, $1.10334976$, $1.04123392$, $1.06150912$, and $1.10334976$, all strictly exceeding $1$, and are verified directly against the Lean 4 rational witnesses); the 3-decimal boundary enclosures and 6-decimal floats are ordinary decimal displays from `results/certify_rays_c99.txt`.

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

Unconditionally and self-containedly without invoking Ivrii's periodic-billiard conjecture, Theorem 1 establishes mirror $\delta'$-interaction Neumann inside-outside spectral duality (via uniform forbidden-arc form comparison and resolvent-power smoothness [Yaf07]) and unsmoothed two-term exterior Neumann scattering-phase asymptotics across all $d \ge 2$ (via compact torus comparison [Saf89] and dilation-commutator unsmoothing [DG14]), Theorem 2 supplies Vasy total-field propagation [Vas08], plane-transform total-field outgoing extraction, exact unit-packet frame normalization, and exact convex conjugacy $\Psi \circ \kappa = \beta^{-1} \circ \Psi$, and Theorem 3 together with Lemma 5 derives the tiered-harmonic unitarity trace bound and symplectic single-bounce reduction $\rho^{(1)}(\Omega) > 319/384$ (sharpened to $> 791/986$ via Santaló conservation) requiring zero periodic-orbit theorems. Combining these ingredients gives an independent exterior-scattering proof of strict asymptotic Neumann Pólya ($k \ge K_0(\Omega)$, non-effective) for smooth large-shadow non-convex exterior-nontrapping domains clearing $\rho^{(1)}(\Omega) > 319/384$ (or $> 791/986$), smooth weakly convex domains in all $d \ge 2$ with surpluses $39/125$, $1/3$, $9/25$, $1/2$ (all $d \ge 2$), and $3/5$ ($d = 2$), and perforated smooth domains punctured by holes with pairwise disjoint closures obeying two-term upper bounds and total boundary measure $< c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$ (or arbitrary sufficiently small scaled holes, Theorem 5). Stronger unconditional bounds ($+B_d/2$ in all $d \ge 2$ and $+3 B_2/5$ in $d = 2$) for all bounded smooth Euclidean domains (including perforated domains) were already proved by Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] (with [Vor94]) and Glutsyuk and Kudryashov [GK12, Theorem 2]; no priority claim is made over those results. No all-frequency bound, no effective formula for $K_0(\Omega)$, no remainder sharper than $o(k^{d-1})$, and no unconditional degree-$3$ bound on general non-convex domains are claimed.

# Version history {#sec.version-history .unnumbered}

**Version 1.1 (26 December 2026).** Replaces the essential-spectrum phase-lift step and exterior scattering-phase import of Theorem 1 and the reflected-beam construction of Theorem 2 with self-contained unconditional proofs: uniform forbidden-arc form comparison $H(k) + L C(k) \ge 0$ (with $\Lambda^{-1/2}$ conjugation and $D_0 = \Lambda^{-1}$), holomorphic normalized phase lift, and resolvent-power trace smoothness [Yaf07] (correcting the antilinear-first-slot sign in Step 1.3 and the low-energy $O(k^4|\log k|)$ dipole remainder in Remark 1); compact torus comparison [Saf89] and dilation-commutator unsmoothing [DG14] across all $d \ge 2$ in Step 1.6 (fixing Table 1 sign conventions); exact unit-packet rotational-cap frame normalization, Vasy total-field propagation [Vas08] with weak Neumann boundary condition, total-field plane-transform outgoing extraction (passing the disk exit test), and zero-boundary-derivative missing-line/large-offset cutoffs in Theorem 2; distributional positive conormal reaction for accumulated contacts in Lemma 1; Fatou/dominated-convergence trace assembly in Theorem 3; exact sufficient-condition wording and Santaló `791/986` sharpening in Lemma 5; pairwise disjoint closures and explicit scaled-hole proof in Theorem 5; and accurate reporting of Lean declaration counts, BEM checks, 4-star quadrant folding, and exact downward-truncated rational endpoints in Table 6. Credits Filonov and Safarov [FS10, Theorem 1.4 and proof of Theorem 2.1 at (2.3)] and Glutsyuk and Kudryashov [GK12, Theorem 2] across the manuscript, withdrawing first-proof claims.

**Version 1.0.1 (20 December 2026).** Stamped the Zenodo DOI and bibliographic metadata.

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

[DG14] S. Dyatlov, C. Guillarmou, "Microlocal limits of plane waves and Eisenstein functions", Ann. Sci. Éc. Norm. Supér. (4) 47 (2014), 371-448 (and "Scattering phase asymptotics", preprint). https://doi.org/10.24033/asens.2217

[DS26] G. Dai, Y. Sun, "Pólya's conjecture for Neumann eigenvalues of annuli", arXiv:2610.05146 (2026). https://arxiv.org/abs/2610.05146

[FL24] R. L. Frank, S. Larson, "Semiclassical inequalities for Dirichlet and Neumann Laplacians on convex domains", arXiv:2410.04769 (2024). https://arxiv.org/abs/2410.04769

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for higher-dimensional Neumann balls", arXiv:2607.29305 (2026). https://arxiv.org/abs/2607.29305

[FS10] N. D. Filonov, Yu. G. Safarov, "Asymptotic estimates of the difference between the Dirichlet and Neumann counting functions", Funct. Anal. Appl. 44 (2010), 286-294. https://doi.org/10.1007/s10688-010-0039-5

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

[Saf89] Yu. G. Safarov, "Exact asymptotics of the spectrum of a boundary value problem, and periodic billiards", Math. USSR Izv. 33 (1989), 553-573. https://doi.org/10.1070/IM1989v033n03ABEH000856

[San76] L. A. Santaló, "Integral Geometry and Geometric Probability", Encyclopedia of Mathematics and its Applications 1, Addison-Wesley, Reading, MA, 1976.

[Sim78] B. Simon, "A canonical decomposition for quadratic forms with applications to monotone convergence theorems", J. Funct. Anal. 28 (1978), 377-385. https://doi.org/10.1016/0022-1236(78)90094-0

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[SW20] A. Strohmaier, A. Waters, "Geometric and obstacle scattering at low energy", Comm. Partial Differential Equations 45 (2020), 1451-1511. https://doi.org/10.1080/03605302.2020.1774898

[Tab05] S. Tabachnikov, "Geometry and Billiards", Student Mathematical Library 30, AMS, Providence, RI, 2005. https://doi.org/10.1090/stml/030

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[TW26b] Q. Tang, Z. Wang, "Strict Neumann Pólya Inequality for Simply Connected Planar Lipschitz Domains", arXiv:2612.14211 (2026). https://arxiv.org/abs/2612.14211

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vai75] B. R. Vainberg, "On the short wave asymptotic behaviour of solutions of stationary problems and the asymptotic behaviour as $t \to \infty$ of solutions of non-stationary problems", Russian Math. Surveys 30 (1975), 1-58. https://doi.org/10.1070/RM1975v030n02ABEH001406

[Vas08] A. Vasy, "Propagation of singularities for the wave equation on manifolds with corners", Ann. of Math. (2) 168 (2008), 749-812. https://doi.org/10.4007/annals.2008.168.749

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of a billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[WP26d] P. Wu, Q. Peng, "A Uniform Boundary Surplus for the Neumann Counting Function on Convex Bodies and Strict Pólya Inequalities", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25329143

[Yaf07] D. R. Yafaev, "The Schrödinger operator: perturbation determinants, the spectral shift function, trace identities, and more", Funct. Anal. Appl. 41 (2007), 217-236; arXiv:math/0701301. https://doi.org/10.1007/s10688-007-0019-6

[Yaf92] D. R. Yafaev, "Mathematical Scattering Theory: General Theory", Translations of Mathematical Monographs 105, AMS, Providence, RI, 1992.
