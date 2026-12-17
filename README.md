# TwistedZetaCorrelations

Lean formalization of the paper *Twisted Correlations of Zeta Zeros*, joint with Alessandro Fazzari.

## Main results

| Paper | Statement | Proof |
|---|---|---|
| Theorem 1.2 | `MainTheorem` in `LeanAI/TwistedCorrelations/Statement.lean` | `TwistedCorrelations.Proof.mainTheorem` |
| Corollaries 1.3 and 1.4 | `Corollaries` in `LeanAI/TwistedCorrelations/Corollaries.lean` | `TwistedCorrelations.Proof.corollaries` |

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
`LeanAI/TwistedCorrelations/Proof/BLUEPRINT.md` maps the results of the paper to their Lean
names.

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
