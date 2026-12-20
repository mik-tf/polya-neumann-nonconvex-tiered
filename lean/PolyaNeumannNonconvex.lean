import PolyaNeumannNonconvex.OrderedField
import PolyaNeumannNonconvex.Minorants
import PolyaNeumannNonconvex.SawtoothBounds
import PolyaNeumannNonconvex.TieredAssembly

/-!
# PolyaNeumannNonconvex

Root module for the standalone zero-Mathlib Lean 4 (`v4.36.0`) formalization
accompanying `paper.md`.

Honest scope: Lean 4 checks finite rational and abstract `OrderedField` algebra
of the minorant coefficients, SOS/Cauchy-Schwarz positivity and floor bounds,
anchor-interval Taylor margins, summation-by-parts tiered-harmonic assembly,
symplectic single-bounce reduction (`rho1 > 319/384`), multiply-connected
bracketing assembly, and the C99 interval-certified rational witnesses, given
the explicitly stated analytic PDE, microlocal, calculus, and dynamical
hypotheses proved or cited in `paper.md`.
-/
