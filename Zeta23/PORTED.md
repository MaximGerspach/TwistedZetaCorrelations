# Where these files come from

The 59 Lean files in this folder are copied from the directory `zeta23` of
<https://github.com/anthropics/formal-math>, commit
`6bb031d7ecd6f25331359cd20e5d4333f389da9b` (2 December 2026).

They are licensed under the Apache License, Version 2.0; see `LICENSE` and `NOTICE`,
both copied from the same directory.  Files under `FromPNTPlus/` come originally from
PrimeNumberTheoremAnd, and each carries its own notice.

Only the files needed for these results were taken, together with everything they
import:

- `Zeta23.WeilEF.Main`: the explicit formula for zeta
- `Zeta23.GammaFacts`, `Zeta23.GammaFacts.Mu`, `Zeta23.GammaFacts.StirlingVert`:
  estimates for the Gamma factor
- `Zeta23.Chebyshev`: sums over primes

The original was written for Lean v4.33.0-rc2.  Here it is built with the Lean and
Mathlib versions of this project.

## Changes made to the files

Four lemma names, because this Mathlib version states the old names for `f * g`
instead of `fun s => f s * g s`:

- `Analytic/RectangleLogDeriv.lean` (two places) and `WeilEF/GammaRBracket.lean`:
  `logDeriv_mul` became `logDeriv_fun_mul`
- `WeilEF/Landau.lean`: `logDeriv_prod` became `logDeriv_fun_prod`
