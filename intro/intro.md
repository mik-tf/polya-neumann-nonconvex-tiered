---
title: "Exterior mirrors and tiered light filters: asymptotic Neumann Pólya bounds for large-shadow non-convex drums and drums with small holes"
description: "A plain-language companion introduction to Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants."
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
header_title: "Exterior mirrors and tiered light filters"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants* explains how turning an acoustic cavity inside out provides an independent, self-contained exterior-scattering proof of high-frequency Neumann Pólya inequalities without assuming Ivrii's open periodic-billiard conjecture. Stronger unconditional asymptotic bounds ($+B_d/2$ in all $d \ge 2$ and $+3 B_2/5$ in $d = 2$) for all bounded smooth Euclidean domains were already proved by Filonov and Safarov [FS10] (with [Vor94] and [GK12]); here we build an independent exterior proof. By connecting the free Laplacian to the decoupled Neumann Laplacian through a monotone jump-penalization homotopy (closed via uniform forbidden-arc form comparison and resolvent-power smoothness), we obtain a mirror inside-outside duality whose scattering eigenphases rotate counter-clockwise and add positively to the exterior scattering phase. Replacing the sawtooth phase sum by a small-floor degree-2 rational filter ($P_2^{\mathrm{fl,rat}}$ with exact two-square floor $\ge -18/625$) and applying a symplectic single-bounce shadow reduction proves strict asymptotic Neumann Pólya ($k \ge K_0(\Omega)$, non-effective) using zero periodic-orbit theorems whenever the single-bounce escape ratio exceeds $319/384 \approx 0.83073$ (sharpened to $791/986 \approx 0.80223$ under Santaló conservation), certified rigorously by standalone directed-rounding interval arithmetic (written in ISO C 1999 without external math-library linkage) on deeply pinched three-dimensional non-convex shapes (3D peanut $\varepsilon = 0.85$ and 3D star $P_4$ $\varepsilon = 0.45$). On smooth weakly convex domains in all dimensions $d \ge 2$ (flat faces allowed), exact exterior-to-interior billiard conjugacy yields unconditional boundary surpluses $+39/125$ and $+1/3$ (zero periodic-orbit input), $+9/25$, $+1/2$ (all $d \ge 2$), and $+3/5$ ($d = 2$), which combine with variational Neumann bracketing to establish strict asymptotic Neumann Pólya for perforated smooth domains punctured by holes of total boundary measure below $c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$ (when each hole obeys a two-term upper bound) or sufficiently small scaled holes.

**Keywords.** Pólya's conjecture; Neumann eigenvalues; Weyl law; non-convex domains; multiply-connected domains; exterior scattering; tiered-harmonic minorants; Lean 4.

*Version 1.1, 2026-12-26. DOI: [doi:10.5281/zenodo.25454864](https://doi.org/10.5281/zenodo.25454864). This text is licensed under CC BY 4.0.*

# Turning a free-edge drum inside out {#sec.mirror}

Strike a smooth acoustic cavity $\Omega$ in $d$-dimensional space whose boundary is left completely free to vibrate rather than clamped. Its resonant squared frequencies $0 = \mu_0 \le \mu_1 \le \mu_2 \le \cdots$ are the eigenvalues of the Neumann Laplacian, and $N_N(\Omega, k^2)$ counts how many lie at or below $k^2$. At high frequencies, the count tracks the $d$-dimensional Weyl volume term $W_d(\Omega, k^2) = \omega_d |\Omega| (2\pi)^{-d} k^d$, and Pólya's 1954 conjecture [Pol54] asserts that $N_N(\Omega, k^2) \ge W_d(\Omega, k^2)$ for every $k > 0$.

Under Ivrii's unproved conjecture that periodic billiard trajectories inside $\Omega$ have measure zero [Ivr80, SV97], the full two-term Weyl law $N_N(\Omega, k^2) = W_d + B_d + o(k^{d-1})$ gives a full boundary surplus $+B_d$. Yet Ivrii's hypothesis remains open even for general smooth convex domains in $\mathbb{R}^2$ (for periods $p \ge 5$) and in $\mathbb{R}^d$ ($d \ge 3$, for periods $p \ge 4$), and is completely open for non-convex domains. Our strategy trades conditional $+B_d$ for an unconditional fractional boundary surplus $+c(\Omega) B_d + o(k^{d-1})$ ($c(\Omega) > 0$) by stepping **outside** the drum and bouncing sound waves off its exterior surface.

For clamped (Dirichlet) drums, inserting a hard wall raises the energy ($H_0 \le H_{\mathrm{int}}^D \oplus H_{\mathrm{ext}}^D$). For free-edge (Neumann) drums, cutting the space along $\partial\Omega$ allows the wave to jump freely across the boundary, which **lowers** the energy ($H_{\mathrm{int}}^N \oplus H_{\mathrm{ext}}^N \le H_0$). Interpolating continuously between the uncut space ($\beta = +\infty$) and the cut Neumann boundary ($\beta = 0$) via a jump-penalization term $\beta \int_{\partial\Omega} |u_+ - u_-|^2\,d\sigma$ produces a mirror inside-outside spectral duality:
$$N_N(\Omega, k^2) \;=\; s_{\mathrm{ext}}^N(\Omega, k^2) \;+\; \sum_{j=1}^\infty \left\{\frac{+\theta_j^N(k)}{2\pi}\right\}.$$
Here $s_{\mathrm{ext}}^N(\Omega, k^2) = W_d - B_d + o(k^{d-1})$ is the classical exterior Neumann scattering phase [Rob92, Rob94, Chr98], and $\{e^{i\theta_j^N(k)}\}$ are the eigenvalues of the exterior Neumann scattering matrix $S_N(k)$. Notice the mirror sign flip relative to Dirichlet [Per26f]: the exterior phase now carries a $-B_d$ deficit, while the sawtooth sum adds **positively** on top of it.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig1_exterior_neumann_mirror.pdf}
\caption{Two geometric domains opened by mirror Neumann duality and tiered minorants. (a) On a pinched non-convex drum, exterior rays hitting an outer lobe cleanly once so both the incoming and reflected half-rays escape (teal) supply the main positive lower bound, while multi-bounce waist rays (amber) are controlled safely by the filter's tiny floor and unitarity. (b) On a punctured non-circular convex drum, the unconditional outer boundary surplus $+c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$ outweighs the combined boundary cost $-\sum |\partial H_i|$ of smooth interior holes.}
\end{figure}

Figure 1 shows the two open geometric regimes unlocked by this mirror duality: deeply pinched non-convex exterior-nontrapping shapes in three and higher dimensions (left) and non-circular smooth domains punctured by interior holes (right).

# Tiered light filters and the $319/384$ rule {#sec.tiered}

To beat the $-B_d$ exterior deficit and prove a net positive boundary surplus, we need the sawtooth sum $\sum_j \{+\theta_j^N(k)/(2\pi)\}$ to exceed $+B_d$. Replacing the jagged sawtooth $\{x\}$ from below by a smooth trigonometric polynomial $P_N(x) \le \{x\}$ with $P_N(0) = 0$ turns the sawtooth sum into the trace $\mathrm{Tr}(Q_{N,N}(k))$ of a trace-class operator built from powers $S_N(k)^p$ ($1 \le p \le N$). Each power $S_N(k)^p$ tracks exterior Gaussian wave packets through $p$ reflections [GRI19, Ral82].

On a non-convex drum, some rays escape cleanly after one bounce, some return to hit a second time, and some bounce inside a concave waist. Our **tiered-harmonic unitarity bound** treats each ray stratum according to how many clean bounces it executes: on rays that escape cleanly through $j$ steps, harmonics $1 \le p \le j$ vanish via reflected Gaussian beams, while any higher harmonic $p > j$ is controlled trivially by unitarity ($\|S_N(k)\| = 1$). Even better, because the exterior reflection map preserves Liouville phase-space volume and maps every single-bounce ray back into the interacting set, the drop from one clean bounce to two clean bounces obeys the exact symplectic inequality $\rho^{(1)} - \rho^{(2)} \le 1 - \rho^{(1)}$.

Using our explicit three-term degree-2 minorant
$$P_2^{\mathrm{fl,rat}}(x) = \frac{28}{125}(1 - \cos 2\pi x) + \frac{13}{125}(1 - \cos 4\pi x) - \frac{24}{125}\sin 2\pi x,$$
whose exact two-square identity proves a global floor of at least $-18/625 = -0.0288$ and exact mean $41/125 = 0.328$, the symplectic inequality eliminates $\rho^{(2)}$ completely. Every smooth exterior-nontrapping domain in every dimension $d \ge 2$ whose single-bounce escape ratio satisfies $\rho^{(1)}(\Omega) > 319/384 \approx 0.83073$ automatically enjoys a strict asymptotic Neumann Pólya surplus with **zero periodic-orbit theorems**.

\begin{figure}[H]
\centering
\includegraphics[width=0.98\linewidth]{figures/fig2_tiered_minorant_surplus.pdf}
\caption{Trigonometric filters underneath the sawtooth and the resulting unconditional Neumann boundary surpluses. (a) Comparison of Vaaler's $P_3^{\mathrm{V}}$ (dashed crimson, mean $3/8$), our pure non-negative degree-3 filter $P_3^{+,\mathrm{rat}}$ (solid teal, mean $17/50$), and the zero-periodic-orbit degree-2 filter $P_2^{\mathrm{fl,rat}}$ (dash-dotted amber, mean $41/125$, floor $\ge -18/625$) underneath $\{x\}$ (navy). (b) Certified asymptotic Neumann surpluses $c(\Omega) > 0$ in $N_N \ge W_d + c(\Omega) B_d + o(k^{d-1})$ for the two C99-certified 3D non-convex shapes (amber) and all four smooth weakly convex tiers (teal and navy).}
\end{figure}

Figure 2 displays both the smooth filters underneath the sawtooth and the hierarchy of unconditional Neumann boundary surpluses they produce. For smooth weakly convex drums (flat faces allowed), every exterior ray bounces once and the exterior scattering map is globally conjugate to the inverse interior billiard map, allowing proved measure-zero theorems for triangular billiards in all dimensions [Vor94] and quadrilateral planar billiards [GK12] to push the unconditional convex surplus from $+39/125$ and $+1/3$ (zero periodic orbits) up to $+9/25$ (pure positive $P_3^{+,\mathrm{rat}}$), $+1/2$ in all $d \ge 2$ (Vaaler $P_3^{\mathrm{V}}$), and $+3/5$ in $d = 2$ (Vaaler $P_4^{\mathrm{V}}$).

# Punctured drums, scope, and verification {#sec.scope}

Once an outer drum $\Omega_{\mathrm{out}}$ carries an unconditional asymptotic surplus $+c_{\mathrm{out}} B_d(\Omega_{\mathrm{out}}, k^2)$, punching smooth disjoint holes $H_1, \dots, H_m$ inside it yields a multiply-connected domain $\Omega = \Omega_{\mathrm{out}} \setminus \bigcup_i \overline{H_i}$. Variational Neumann bracketing subtracts the eigenvalues of each hole, costing at most $|\partial H_i|$ in boundary measure whenever each hole satisfies Ivrii's two-term Weyl law (that is, its periodic billiard trajectories have measure zero [Ivr80, SV97], as holds for Euclidean balls or planar ellipses [Tab05]). Whenever the total hole boundary measure stays below $c_{\mathrm{out}}|\partial\Omega_{\mathrm{out}}|$, the net boundary surplus remains strictly positive, establishing asymptotic Neumann Pólya for non-circular multiply-connected domains in every dimension $d \ge 2$.

Four scope boundaries are essential. First, stronger unconditional asymptotic Neumann Pólya bounds ($+B_d/2$ in all $d \ge 2$ and $+3 B_2/5$ in $d = 2$) for all bounded smooth Euclidean domains (including perforated domains) were already established by Filonov and Safarov [FS10] (with [Vor94] and [GK12]); no priority claim is made over those results, and version 1.1 of the accompanying paper provides an independent, self-contained exterior-scattering proof. Second, every theorem is **asymptotic and non-effective** ($k \ge K_0(\Omega)$ with remainder $o(k^{d-1})$); no all-frequency bound is claimed, and in two dimensions ($d = 2$) strict all-frequency Neumann and Dirichlet Pólya inequalities for every simply connected planar domain are already proved by Q. Tang and Z. Wang [TW26a, TW26b]. Third, on general non-convex domains, all unconditional theorems stay at degree $N = 2$ (zero periodic-orbit theorems); degree $N = 3$ non-convex upgrades are stated conditional on the hypothesis that virtual specular triangles have measure zero. Fourth, an unrefereed preprint by P. Wu and Q. Peng [WP26d] independently reports the convex $+B_d/2$ surplus via an interior commutator method; our exterior-scattering proof obtains $+B_d/2$ independently and extends the exterior-scattering method to large-shadow non-convex and perforated domains.

To certify the deeply pinched 3D non-convex shapes without floating-point or Monte Carlo uncertainty, a standalone directed-rounding interval program written in the ISO C 1999 standard (linked without any external math library, containing zero fused multiply-add instructions, and producing byte-identical output at unoptimized and optimized compilation levels) certifies both outgoing escape rays on every Santaló boundary-angle cell [San76], yielding $4L_2 \ge 1.0798 > 1$ for 3D Peanut $\varepsilon = 0.85$ and $4L_2 \ge 1.1035 > 1$ for 3D Star $P_4$ $\varepsilon = 0.45$. The finite rational and abstract ordered-field algebraic core (minorant identities, sum-of-squares floors, anchor margins, tiered summation-by-parts assembly, the $319/384$ threshold, and the rational witnesses matching the interval lower endpoints) is machine-checked in standalone zero-Mathlib Lean 4 (74 exported theorems, zero gaps, verified by independent kernel checking), with all analytic PDE, microlocal, calculus, and billiard-dynamics arguments proved in the research paper and passed into Lean as explicit hypotheses.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to J. D. Vaaler, whose extremal trigonometric minorants [Vaa85] underlie the filter construction, and to J. Gell-Redman and M. Ingremeau, whose coherent-state scattering trace framework [GRI19] underlies the wave-packet decomposition.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read-paper .unnumbered}

The full proofs, bibliography, zero-libm ISO C99 interval certifier, exact rational minorant scripts, Burton-Miller boundary-element convergence study [BM71], and standalone Lean 4 algebraic formalization are in the accompanying research paper, *Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants*, with all source code, proofs, and archived logs hosted at https://github.com/mik-tf/polya-neumann-nonconvex-tiered (an archival Zenodo DOI is assigned upon public release).

# References {#sec.refs .unnumbered}

[BM71] A. J. Burton, G. F. Miller, "The application of integral equation methods to the numerical solution of some exterior boundary-value problems", Proc. Roy. Soc. London Ser. A 323 (1971), 201-210. https://doi.org/10.1098/rspa.1971.0097

[Chr98] T. Christiansen, "Spectral asymptotics for compactly supported perturbations of the Laplacian on $\mathbb{R}^n$", Comm. Partial Differential Equations 23 (1998), 933-948. https://doi.org/10.1080/03605309808821373

[DS26] G. Dai, Y. Sun, "Pólya's conjecture for Neumann eigenvalues of annuli", arXiv:2610.05146 (2026). https://arxiv.org/abs/2610.05146

[FS10] N. D. Filonov, Yu. G. Safarov, "Asymptotic estimates of the difference between the Dirichlet and Neumann counting functions", Funct. Anal. Appl. 44 (2010), 286-294. https://doi.org/10.1007/s10688-010-0039-5

[GK12] A. A. Glutsyuk, Yu. G. Kudryashov, "No planar billiard possesses an open set of quadrilateral trajectories", J. Mod. Dyn. 6 (2012), 287-326.

[GRI19] J. Gell-Redman, M. Ingremeau, "Equidistribution of phase shifts in obstacle scattering", Comm. Partial Differential Equations 44 (2019), 1-19; arXiv:1704.00966. https://doi.org/10.1080/03605302.2018.1499778

[Ivr80] V. Ya. Ivrii, "Second term of the spectral asymptotic expansion of the Laplace-Beltrami operator on manifolds with boundary", Funct. Anal. Appl. 14 (1980), 98-106. https://doi.org/10.1007/BF01086550

[Li26] Y. Li, "Pólya's conjecture for Neumann eigenvalues of spherical shells", arXiv:2610.31464 (2026). https://arxiv.org/abs/2610.31464

[Per26f] M. Perreault, "Asymptotic Dirichlet Pólya Bounds for Smooth Convex and Large-Shadow Exterior-Nontrapping Domains via Positive-Operator Minorants", Zenodo preprint (2026). https://doi.org/10.5281/zenodo.25428329

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Ral82] J. Ralston, "Gaussian beams and the propagation of singularities", in: Studies in Partial Differential Equations, MAA Studies in Mathematics 23, Mathematical Association of America, Washington, D.C., 1982, 206-248.

[Rob92] D. Robert, "Asymptotique de la phase de diffusion à haute énergie pour des perturbations du second ordre du laplacien", Ann. Sci. École Norm. Sup. (4) 25 (1992), 107-134.

[Rob94] D. Robert, "Relative time-delay for perturbations of elliptic operators and semiclassical asymptotics", J. Funct. Anal. 126 (1994), 36-82. https://doi.org/10.1006/jfan.1994.1141

[San76] L. A. Santaló, "Integral Geometry and Geometric Probability", Encyclopedia of Mathematics and its Applications 1, Addison-Wesley, Reading, MA, 1976.

[SV97] Yu. Safarov, D. Vassiliev, "The Asymptotic Distribution of Eigenvalues of Partial Differential Operators", Translations of Mathematical Monographs 155, AMS, Providence, RI, 1997.

[Tab05] S. Tabachnikov, "Geometry and Billiards", Student Mathematical Library 30, AMS, Providence, RI, 2005. https://doi.org/10.1090/stml/030

[TW26a] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026). https://arxiv.org/abs/2610.13139

[TW26b] Q. Tang, Z. Wang, "Strict Neumann Pólya Inequality for Simply Connected Planar Lipschitz Domains", arXiv:2612.14211 (2026). https://arxiv.org/abs/2612.14211

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Vor94] Ya. B. Vorobets, "On the measure of the set of periodic points of a billiard", Math. Notes 55 (1994), 455-460. https://doi.org/10.1007/BF02110371

[WP26d] P. Wu, Q. Peng, "A Uniform Boundary Surplus for the Neumann Counting Function on Convex Bodies and Strict Pólya Inequalities", Zenodo preprint (2026), unrefereed. https://doi.org/10.5281/zenodo.25329143
