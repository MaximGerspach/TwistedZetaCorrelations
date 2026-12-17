# What is already formalised, and what is not

Survey made on 16 December 2026 for the proof of Theorem 1.2 in *Twisted
Correlations of Zeta Zeros*.  The rows follow the paper's own proof, because the
formal proof is meant to follow it too.

The survey was made before the proof was written, and its "Status" column describes
that moment.  Everything marked "To prove" or "Not found" has since been proved in
`Proof/` (see `Proof/BLUEPRINT.md`).  Of the outside libraries only `zeta23` is used,
through the 59 files copied to `Zeta23/` (see `Zeta23/PORTED.md`); Möbius inversion
over set partitions is proved in `Proof/Sec6/Mobius.lean` rather than taken from
`formal-papers`.

"Read" means: the Lean statement was read in the source code.  None of the outside
libraries has been built or axiom-checked on this machine.

## Libraries that matter

| Library | What it has for us | Lean version | How far checked |
|---|---|---|---|
| [anthropics/formal-math, `zeta23`](https://github.com/anthropics/formal-math/tree/main/zeta23) (for [arXiv:2608.13637](https://arxiv.org/abs/2608.13637)) | Explicit formula, Gamma-factor estimates, zero counting, prime sums | v4.33.0-rc2 | Read; keyword search finds no `sorry` or `axiom` in code |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | Möbius function of the lattice of set partitions | v4.36.0 | Read; its README warns that some results rest on extra axioms |
| [Mathlib](https://github.com/leanprover-community/mathlib4) (installed) | Zeta, von Mangoldt, Fourier inversion and Parseval, Chebyshev bounds, abstract Möbius inversion | v4.34.0-rc1 here | In use |
| [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | Prime number theorem, Mertens-type sums | not checked | README only |
| [QuantQJ/kerr-zeta-lean](https://github.com/QuantQJ/kerr-zeta-lean), [QuantQJ/weil-gaussian-lean](https://github.com/QuantQJ/weil-gaussian-lean), [cc-chen-tech/riemann-pnt-lean4](https://github.com/cc-chen-tech/riemann-pnt-lean4) | Other versions of the explicit formula and of zero counting | v4.35.0 / not checked / v4.33.0-rc2 | README only; fallback |

`zeta23` is Apache-2.0 licensed and was written by Claude under the direction of
the authors of arXiv:2608.13637, Levent Alpöge and Ralph Furman, as its README says.  Its definitions of nontrivial zero,
multiplicity, `γ = (ρ - 1/2)/i` and `h` agree with the ones in `Statement.lean`.
The parts we need are 59 of its 313 files (about 19,500 of 97,000 lines).

## Step by step through the paper

| Step in the paper | Status | Where |
|---|---|---|
| Lemma 2.1, explicit formula | **Exists.** Needs a change of variables to the form with `T^{-iγξ}` | `Zeta23.WeilEF.EF_lit_zetaZeroConfig` |
| Absolute convergence of sums over zeros | **Exists** for one zero; the `n`-fold sum is to be proved here | `Zeta23.WeilEF.EF_zero_sum_summable`, `zero_sum_inv_sq` |
| Bounds for `g_T` ([RS1] Lemmas 3.1 and 3.6) | **Inputs exist** (Stirling, smoothness, derivative bound); the lemmas are to be proved here | `mu_stirling`, `mu_smooth`, `mu_deriv_bound` |
| Lemma 2.2, polar terms | To prove | |
| Section 3: support bounds, near-diagonal condition, `aN = bM` | To prove; elementary | |
| [RS1] Lemma 3.4, "applies verbatim" | To prove; the argument must be written out | |
| Analog of [RS1] Proposition 3.1 and Corollary for `ω(a)+ω(b) > n` | To prove; elementary sums | |
| Proposition for irrational `q` (dyadic count of fractions near `q`) | To prove; elementary | |
| Section 4: convolution lemma, refined diagonal | To prove | |
| [RS1] Lemmas 3.8 and 3.9 (prime sums over `∏ mᵢ = ∏ mⱼ`) | To prove | |
| Section 5: `∑ (log p)²/p · F(log p / log T)` | **Input exists** (`∑ Λ(n)²/n = ½ log² x + O(log x)`); then partial summation | `sum_vonMangoldt_sq_div_eq` |
| [RS1] Lemma 3.10, sum over bijections | To prove | |
| Section 6: Möbius inversion over set partitions | **Formula exists** | `mu_bot_finpartition` in `PaperLib/Order/Partition/Mobius.lean` |
| **[RS1] Theorem 4.1, the combinatorial identity giving `Ŵ_c`** | **Not found anywhere. The largest gap.** | |
| Parseval step and `f_c = f̃_c` | To prove; Mathlib has the one-function tools | |

## Searched for and not found

- Rudnick–Sarnak `n`-level correlations, for any `n`
- The Rudnick–Sarnak combinatorial identity
- Sine-kernel or GUE correlation functions
- A Landau–Gonek formula, uniform or not

This is a statement about searches of the web and of the libraries above, not a
proof that no such formalisation exists.

## Practical points

- **Versions differ.**  Lean projects must share one Mathlib version.  `zeta23` is
  slightly older than this project and `formal-papers` is newer, so the files we use
  have to be ported, or this project's version changed.
- **RH.**  Some repositories refer to a recent Lean proof of the Riemann hypothesis.
  The paper does not depend on it, and neither should this formalisation.
