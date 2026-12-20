# PolyaNeumannNonconvex (Standalone Lean 4 Formalization)

Standalone zero-Mathlib Lean 4 (`v4.36.0`) formalization accompanying `paper.md`
(*Asymptotic Neumann Pólya Bounds for Large-Shadow Non-Convex Exterior-Nontrapping Domains and Small-Hole Multiply-Connected Domains via Mirror Duality and Tiered-Harmonic Minorants*).

## Modules

- `PolyaNeumannNonconvex/OrderedField.lean`: Self-contained `OrderedField R`
  axiomatization, rational fraction arithmetic, powers, and the constructive
  exact-rational model `ExactRat.Q`.
- `PolyaNeumannNonconvex/Minorants.lean`: Exact rational Fourier expansion,
  Cauchy-Schwarz non-negativity (`R_2 >= 1/100`), harmonic amplitude bounds,
  and anchor-interval ordering for `P_3^{+,rat}`; exact two-square SOS floor
  identity `P_2^{fl,rat} + 18/625 = (8/25)(s - 3/10)^2 + (14/125)(1 - c)^2`
  for the zero-periodic-orbit degree-2 Pareto witness; exact Fejer-Riesz SOS
  floor certification `P_3^V >= -9/100` for Vaaler `P_3^V`; and the Pareto
  convex family `P_3^{(lam)}`.
- `PolyaNeumannNonconvex/SawtoothBounds.lean`: Machine-checked rational
  interval certifications of the Machin `1/(2*pi)` enclosure, second-order
  Taylor quadratic lower bounds (`anchor_interval_cert`), anchor-margin
  inequalities, third-derivative convexity margins, and the conditional
  sawtooth minorant theorems `p3p_sawtooth_minorant_of_min_principle` and
  `p2fl_sawtooth_minorant_of_min_principle` (each taking the real-analysis
  minimum principle `hMinPrinciple` as an explicit hypothesis).
- `PolyaNeumannNonconvex/TieredAssembly.lean`: Exact Tiered-Harmonic Unitarity
  identities (`N = 2, 3`) wired directly into the master surplus assembly
  theorems (`theorem_neumann_p2fl_tiered_zero_po`,
  `theorem_neumann_p2fl_symplectic_zero_po`, `theorem_neumann_p3plus_tiered`,
  `theorem_neumann_vaaler3_tiered`), exact symplectic single-bounce reduction
  (`symplectic_p2fl_single_bounce_lb`, `symplectic_p2fl_threshold`:
  `rho^(1) > 319/384`), all four convex corollaries (`+39/125 B_d` zero-PO,
  `+9/25 B_d` with `P_3^{+,rat}`, `+1/2 B_d` all `d >= 2`, `+3/5 B_2` in
  `d = 2`), multiply-connected Neumann bracketing theorem, unified sharpened
  Dirichlet corollary, concrete `ExactRat.Q` witnesses matching the lower
  endpoints in `results/certify_rays_c99.txt` (verified programmatically by
  `code/crosscheck_results.py`), and a toy polynomial satisfiability model
  (`toyPolyNeumannModel_strict_polya`, `toyPolyNeumannModelQ_strict_polya`)
  confirming joint satisfiability of `NeumannAnalyticHyp` in `ExactRat.Q`.
- `AxiomsCheck.lean`: Prints kernel axiom dependencies for all 74 exported
  theorems (`axioms_check.txt`).

## Verification Commands

```bash
lake build
lake env lean AxiomsCheck.lean
ulimit -s unlimited && lake env leanchecker PolyaNeumannNonconvex
```

All 74 exported algebraic and conditional-assembly theorems depend exclusively
on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorryAx`, zero `native_decide`, zero custom axioms, and
`leanchecker` exit code `0`.

## Honesty of Formalization Scope

This package machine-checks finite rational and abstract `OrderedField`
arithmetic of the trigonometric minorant coefficients, SOS and Cauchy-Schwarz
positivity/floor identities, anchor-interval sawtooth upper-bound margins,
summation-by-parts tiered assembly algebra, the symplectic single-bounce
threshold `rho^(1) > 319/384`, and concrete rational surplus inequalities
evaluated on lower endpoints produced by the standalone C99 zero-libm
directed-rounding interval certifier (`code/certify_rays_c99.c`).

Nothing beyond this algebraic and rational arithmetic layer is formalized in
Lean. In particular, real numbers are represented by an abstract
`OrderedField`, trigonometric functions enter via abstract `(c, s)` pairs with
`c^2 + s^2 = 1` and rational enclosures of `1/(2*pi)`, and all analytic PDE,
microlocal, real-calculus, and billiard-dynamics inputs (Theorem 1 delta-prime
duality and exterior scattering-phase asymptotics, Theorem 2 higher-order
reflected Ralston Gaussian beams and Melrose-Sjostrand/Vainberg nontrapping
resolvent bounds, real IVT/MVT calculus steps linking pointwise derivatives to
anchor-interval bounds via `hMinPrinciple`, Vaaler's `P_N^V <= {x}` [Vaa85,
Theorem 18], and the convex-domain period-3/period-4 measure-zero theorems
[Vor94], [GK12]) enter as explicit unformalized hypotheses proved or cited in
`paper.md`.
