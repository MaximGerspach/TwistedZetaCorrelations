# TwistedZetaCorrelations

Lean formalization of the paper *Twisted Correlations of Zeta Zeros*, joint with Alessandro Fazzari.

## Main results

| Paper | Statement | Proof |
|---|---|---|
| Theorem 1.2 | `MainTheorem` in `TwistedCorrelations/Statement.lean` | `TwistedCorrelations.Proof.mainTheorem` |
| Corollaries 1.3 and 1.4 | `Corollaries` in `TwistedCorrelations/Corollaries.lean` | `TwistedCorrelations.Proof.corollaries` |

`R T q φ g` is the twisted `n`-level correlation `R_n^{(q)}(f,T)`: the sum over `n`-tuples of
distinct nontrivial zeros `1/2 + iγ`, counted with multiplicity, of
`h₁(γ₁/T) ⋯ hₙ(γₙ/T) · q^{i(γ₁+⋯+γₙ)/n} · f((log T/2π) γ₁, …, (log T/2π) γₙ)`, where the `hⱼ`
come from weights `gⱼ ∈ C_c^∞(ℝ)` and `f` from a test function `φ ∈ C_c^∞(ℝⁿ)`.  RH is not
assumed.

- `PartI`, Theorem 1.2 (i): for `q = a/b` in lowest terms with `ω(a) + ω(b) ≤ n`, under the
  support conditions (K1), (K2) and `ab ≪ T^σ`,
  `R = N(T) k(𝐡)/√(ab) · Σ_c ∫ f_c^{(q)} W_c + O(T/√(ab) · ∏_{p | ab} log p/log T)`.
- `PartII`, Theorem 1.2 (ii): if `ω(a) + ω(b) > n`, then `R ≪ T^{1-δ/4}/√(ab)`.
- `PartIII`, Theorem 1.2 (iii): for irrational `q` under (K1), (K3) and (K4), `R ≪ T^{1-δ/8}/√q`.
- `Corollary13`, `Corollary14`: for symmetric `φ`, the main term in terms of the integrals
  `I_n^{(r)}(f)`, `r = ω(ab)`, up to a relative error `O((1 + log ab)/log T)`; and for `q = p`
  prime, the main term with the phase `e(-cLy/n)`, with the error of Theorem 1.2 (i).
- `Convergence`, `CorConvergence`: the series and integrals in the statements converge
  absolutely.  The paper leaves this implicit; Lean needs it, because it gives a divergent sum
  or integral the value `0`.

The constants depend only on `n`, `δ`, `φ`, the weights and the constant in `ab ≪ T^σ`.
`TwistedCorrelations/Proof/BLUEPRINT.md` maps the results of the paper to their Lean
names.

## Why these are the paper's statements

Every definition in `Statement.lean` and `Corollaries.lean` is named after the object of the
paper it transcribes, and its comment gives the label of the formula.  The points where a
choice had to be made:

- **Zeros.** The nontrivial zeros are the zeros of Mathlib's `riemannZeta` with
  `0 < Re s < 1`.  A zero of order `m` appears as `m` entries of the list `ZeroIndex`, and `R`
  sums over injective maps `Fin n ↪ ZeroIndex`, that is over tuples of distinct entries, so a
  multiple zero can occur several times in a tuple, as in the paper.  `γ` is defined by
  `ρ = 1/2 + iγ` and is complex, since RH is not assumed.
- **δ-functions.** `∫ F(x) δ(x₁ + ⋯ + xₙ) dx` is the integral over the hyperplane, with `x₁`
  eliminated; `δ((x₁ + ⋯ + x_c)/c) = c δ(x₁ + ⋯ + x_c)`; and for `c = 0` the δ-factor is `1`.
- **The main term.** `fc` transcribes the definition of `f_c^{(q)}` term by term: the triples
  `(𝒜, ℬ, 𝒞)`, the partitions `F_𝒜`, `F_ℬ` with the Möbius function of the partition lattice,
  the Dirichlet convolutions of `Λ_y`, the point `z(y, x)`, and for `c = 0` the variable fixed
  at `0`.  The proof also shows that `fc` agrees with the paper's second form `f̃_c^{(q)}` of
  the main term (Proposition 6.3), which is a check on the transcription.
- **Uniformity.** The constants `C` and `T₀` are chosen after `n`, `δ`, `φ`, the weights and
  `κ`, and before `T`, `a`, `b` (or `q`) and `σ`.
- **Convergence.** Lean gives a divergent sum or integral the value `0`, so an asymptotic
  formula alone could hold for the wrong reason.  `Convergence` and `CorConvergence` assert
  that every series and integral in the statements converges absolutely; they are proved too.

`Checks.lean` and `CorChecks.lean` prove that the definitions behave as the paper says:

- every nontrivial zero has finite positive order, so it does appear in the list (`order_pos`);
- the two normalisations of the δ-functions are consistent (`integralDeltaSum_coarea`,
  `integralDeltaMean_two`);
- the phases of `Λ_y` and `q^{(z)}` fit together: the integrand of `f_c^{(q)}` is invariant
  under translating all variables by `(t, …, t)` (`fcIntegrand_add`);
- for `q = 1` the main term is that of Rudnick–Sarnak (`mainTerm_one`), and for `n = 1` and
  `q` a prime power it is that of Landau–Gonek (`mainTerm_n_one`); the main terms of the
  corollaries agree with that of Theorem 1.2 in these cases (`cor13_mainTerm_one`,
  `cor13_mainTerm_n_one`, `cor14_mainTerm_n_one`);
- without the phase, the sum in Corollary 1.4 is the case `r = 1` of `I_n^{(r)}(f)`
  (`cor14Sum_eq_Iterm`), with the paper's coefficient `n!/(c! (n-c))` (`cor14_factor`);
- the hypotheses can be satisfied for every large `T`, so no part is vacuous
  (`satisfiable_rational`, `satisfiable_irrational`, `satisfiable_symmetric`).

## Verifying

1. Compare the statements with the paper.  `Statement.lean` imports only Mathlib, and
   `Corollaries.lean` imports only `Statement.lean`, so these two files contain every
   definition the results use.
2. Install [elan](https://github.com/leanprover/elan) and run, in this folder:

   ```
   lake exe cache get
   lake build
   lake env lean Axioms.lean
   ```

   The last command checks that the two proofs have the types `MainTheorem` and `Corollaries`,
   and prints the axioms they depend on.  Both should be `[propext, Classical.choice, Quot.sound]`.

## Credits

The Lean code in this repository was written by Claude (Anthropic) under Maxim Gerspach's
direction.

`Zeta23/` contains files from the `zeta23` directory of
[anthropics/formal-math](https://github.com/anthropics/formal-math/tree/main/zeta23), the Lean
formalization accompanying L. Alpöge and R. Furman, *More than two thirds of the zeta zeros are
simple and on the critical line*, [arXiv:2608.13637](https://arxiv.org/abs/2608.13637).  Some of
those files derive from [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd);
see `Zeta23/PORTED.md` and `Zeta23/NOTICE`.  Everything builds on
[Mathlib](https://github.com/leanprover-community/mathlib4).

## License

Apache License 2.0, see `LICENSE`.  `Zeta23/` keeps its own `LICENSE` and `NOTICE`, also
Apache 2.0.
