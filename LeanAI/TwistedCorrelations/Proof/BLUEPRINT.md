# Blueprint of the proof

One Lean statement for each lemma of the paper, in the paper's order and with the paper's
numbering; labels in brackets are those of the LaTeX source.  The Lean names follow the
labels, which do not always match the numbers: `Lemma3_2` is Lemma 3.1, `Lemma3_1` is
Lemma 3.5, `Prop4_2` is Proposition 5.2 and `prop52_identity` is Proposition 6.2.
"Proved" means proved with no `sorry` and only Lean's three standard axioms.

The final theorem `TwistedCorrelations.Proof.mainTheorem : MainTheorem` (file
`Main.lean`) is assembled from these statements.  Every statement below is proved, so
the main theorem is proved: `#print axioms mainTheorem` gives
`[propext, Classical.choice, Quot.sound]`.

Corollaries 1.3 and 1.4 are stated in `Corollaries.lean`, frozen like `Statement.lean`
(`verify-statement.ps1` checks both), and proved in `Cor/`:
`TwistedCorrelations.Proof.corollaries : Corollaries` (file `Cor/Main.lean`), with the same
three axioms.  See the second table and deviation 12.

## Status

| Paper | Lean name | File | Status |
|---|---|---|---|
| Lemma 2.1 [ExplicitFormula] | `explicitFormula` | ExplicitFormula | **proved** |
| (30mar.3) | `Cunr_eq_Cpsi` | Sec2/Unr | **proved** |
| Lemma 2.2 [LemmaPolarTerms] | `polarTerms` | Sec2/Polar | **proved** |
| expansion after Lemma 2.2 | `Cnopol_eq_Csum` | Sec2/Expand | **proved** |
| Lemma 3.1 [Lemma3.2], parts (i), (ii) | `Lemma3_2` | Sec3/Support | **proved** |
| Lemma 3.2 [LemmaDraft.2] | `LemmaDraft_2` | Sec3/Support | **proved** |
| Lemma 3.3 [Lemma3.3] | `Lemma3_3` | Sec3/Support | **proved** |
| Lemma 3.4 [Lemma3.4] | `Lemma3_4` | Sec3/Lemma34 | **proved** |
| Lemma 3.5 [Lemma3.1] | `Lemma3_1` | Sec3/Lemma31 | **proved** |
| Corollary 3.6 [CorOmega>n] | `CorOmega_gt_n` | Sec3/Lemma31 | **proved** |
| Proposition 3.7 [Prop3.1++] | `Prop3_1pp` | Sec3/Prop37 | **proved** |
| Proposition 3.8 [Prop3.1++Irr] | `Prop3_1ppIrr` | Sec3/Irr | **proved** |
| integrals over the hyperplane: change of variables, one sup norm and `L¹` norms | `intDelta_affine`, `norm_intDelta_le_sum` | Sec3/Hyper | **proved** |
| Lemma 3.1 for `Ã` and for `A - Ã`; finiteness of the sums over `m` | `Lemma3_2_til`, `Lemma3_2_sub`, `wt_mul_Atil_eq_zero` | Sec3/Support | **proved** |
| the trivial bound for `A_𝒮(m)` in the proof of Proposition 3.8 | `norm_A_le` | Sec3/Lemma34 | **proved** |
| grouping by `(M, N)`, `Λ^{*v}(k) ≤ (log k)^v`, `ω(MN) ≤ \|𝒮±\|` | `sum_wt_le`, `numPrimeFactors_of_wt_ne_zero` | Sec3/Group | **proved** |
| the sums `Σ_diag`, `Σ_off` (`S₁`, `S₂`) for `q = a/b` | `diag_sum_le`, `offdiag_sum_le` | Sec3/SumsRat | **proved** |
| the sums `Σ_far` (`S₁`, `S₂`) and `Σ_near` for irrational `q` | `far_sum_le`, `near_sum_le` | Sec3/SumsIrr | **proved** |
| (1apr.3) and the Taylor expansion | `Atil_diag` | Sec3/Taylor | **proved** |
| Lemma 4.1 [LemmaConvolution] | `LemmaConvolution` | Sec4/Conv | **proved** |
| Proposition 4.2 [LemmaD1] | `LemmaD1` | Sec4/LemmaD1 | **proved** |
| sums over tuples of prime powers are `≤ Λ^{*v}` | `sum_prod_vonMangoldt_le` | Sec4/Conv | **proved** |
| splitting the diagonal into (1apr.8)–(1apr.10) | `split_le` | Sec4/Split | **proved** |
| (2apr.3) for (1apr.8); the identities with `Λ^{*v}` and [LemmaConvolution] for (1apr.9), (1apr.10) | `sum1_le`, `sum2_le` | Sec4/Bounds | **proved** |
| the bounds for `D₁`, `D₂` | `nonmain_le` | Sec4/NonMain | **proved** |
| `D(T; 𝒮, φ) = M(T; 𝒮, φ)/√(ab) + (D₁, D₂ terms)` | `Dterm_split`, `nonmain_reindex` | Sec4/DSplit | **proved** |
| Lemma 5.1 [LemmaMT.1] | `LemmaMT_1` | Sec5/LemmaMT1 | **proved** |
| the prime number theorem in the form `Σ_{n≤T} Λ(n)²/n F(log n/log T) = (log T)² ∫₀¹ yF + O(log T)` | `prime_sum_one` | Sec5/PNT1 | **proved** |
| the same in `u` variables | `prime_sum_multi` | Sec5/PNTMulti | **proved** |
| reduction to distinct primes ([RS1] Lemma 3.8), then to all `n` | `reduce_le` | Sec5/Reduce | **proved** |
| Proposition 5.2 [Prop4.2] | `Prop4_2` | Sec5/Prop42 | **proved** |
| `M(T; 𝒮, φ)` grouped by the entries outside `𝓘 ∪ 𝓙`; the weights of these entries | `Mterm_eq`, `weights_le` | Sec5/MSplit | **proved** |
| oriented pairs `(𝓘, 𝓙, σ)` and `[0,1]^u` become pairs `i_t < j_t` and `ℝ^u` | `orient` | Sec5/Orient | **proved** |
| exchanging the order of summation: `Σ_𝒮 … = MP` | `MPtil_eq` | Sec5/Regroup | **proved** |
| (21april.1) Möbius inversion | `mobius` | Sec6/Mobius | **proved** |
| (19nov.1) | `CF_eq_Cpsi` | Sec6/CF | **proved** |
| properties of `h_F` | `hOf_gF`, `areWeights_gF`, `kOf_gF` | Sec6/Weights | **proved** |
| properties of `φ_F` | `pushF_phiShift`, `isTest_pushF`, `tame_pushF`, `suppIn_pushF` | Sec6/PushF | **proved** |
| Proposition 6.1 [PropC_F] | `PropC_F` | Sec6/PropCF | **proved** |
| Proposition 6.2 [prop:5.2] | `prop52_identity` = `P52.prop52` | Distinct, P52/Main | **proved** |
| main terms as integrals over affine subspaces | `MP_pushF_blocks` | P52/PairsAB | **proved** |
| regrouping `F ↦ (𝒜, ℬ, F_𝒜, F_ℬ, F_𝒞)` | `regroup52` | P52/Regroup | **proved** |
| `φ_{𝒜,ℬ}` is a test function, with the support condition | `isTest_fiberInt`, `suppIn_fiberInt` | P52/Smooth | **proved** |
| integrating over `𝒜 ∪ ℬ` first | `subInt_fiberInt` | P52/Fubini | **proved** |
| per `(𝒜, ℬ)`; [RS1] 4.1 for all `c`; regrouping by `c` | `perAB`, `rs41_all`, `final_regroup`, … | P52/Steps | **proved** |
| Proposition 6.3, `f̃_c = f_c` | `ftil_eq_fc` = `P63.ftil_eq_fc` | Distinct, P63/Main | **proved** |
| expansion of the integrand of `f_c` | `fcIntegrand_expand`, `sum_sOf` | P63/Expand | **proved** |
| Fourier inversion in the block variables, `c ≥ 1` | `blockFourier_pos`, `integrable_Fq_pos` | P63/FourierPos | **proved** |
| the same for `c = 0` | `blockFourier_zero`, `integrable_Fq_zero` | P63/FourierZero | **proved** |
| Theorem 1.2 (i), (ii), (iii) | `partI`, `partII`, `partIII` | Distinct | **proved** |
| [RS1] Lemma 3.1 | `RS_Lemma3_1` = `RS31.lemma31` | RudnickSarnak, RS31/Main | **proved** |
| Stirling for `Γ_ℝ'/Γ_ℝ` and its first two derivatives | `norm_gammaR_le`, `norm_deriv_gammaR_le`, `norm_deriv2_gammaR_le` | RS31/Gamma | **proved** |
| `μ''(τ) ≪ (1 + \|τ\|)⁻²`, from `ψ''(z) = -2Σ(z+n)⁻³` | `mu_deriv2_bound` | RS31/Mu2 | **proved** |
| derivatives of `h` are `≪ (1 + \|r\|)⁻²` | `contDiff_hOf`, `norm_iteratedDeriv_hOf_le` | RS31/Hfun | **proved** |
| integration by parts in `∫ F(r) e^{-irx} dr`; the `L¹` bound | `fourier_ibp`, `sq_mul_norm_integral_le`, `L1_of_bounds` | RS31/Tools | **proved** |
| the integrals giving `log T` and `T` | `weighted_log`, `weighted_one`, `weighted_two` | RS31/Weighted | **proved** |
| [RS1] Lemma 3.6 | `RS_Lemma3_6` | RS36/Main | **proved** |
| [RS1] (3.45), (3.46), (3.48) assembled | `lemma3_6_of_asymp` | RS36/Main | **proved** |
| [RS1] (3.46): `∫_{Σy=0} ∏ f_j = (1/2π) ∫ ∏ f̂_j` | `intDelta_prod_eq` | RS36/Fourier | **proved** |
| the Fourier transforms of `g` and `g_T` | `fourier_g`, `fourier_gT` | RS36/FourierGT | **proved** |
| [RS1] (3.48): `∫ ∏ h_j · Γ_ℝ'/Γ_ℝ(T·)^k = k(𝐡)(log T)^k + O((log T)^{k-1})` | `gamma_power_integral` | RS36/Asymp | **proved** |
| [RS1] Lemma 3.8 | `RS_Lemma3_8` = `RSNT.rs38` | RudnickSarnak, RSNT/Final | **proved** |
| [RS1] Lemma 3.9, (2apr.3) | `RS_Lemma3_9` = `RSNT.rs39` | RudnickSarnak, RSNT/Final | **proved** |
| the factors of [RS1] (3.59) | `Gsum_one_le`, `Gbad_one_le`, `Gsum_le` | RSNT/Basic | **proved** |
| collecting the entries that are powers of one prime | `Fsum_le_rec`, `Fbad_le_rec` | RSNT/Rec | **proved** |
| the bounds by induction on the number of entries | `Fsum_bound`, `Fbad_bound` | RSNT/Induct | **proved** |
| [RS1] Theorem 4.1 | `RS_Theorem4_1` = `RS41.theorem41` | RudnickSarnak, RS41/Main | **proved** |
| [RS1] Lemma 4.1 / (4.13), one partition at a time | `MP_one_pushF` | RS41/Pairs | **proved** |
| [RS1] Proposition 4.1, (4.25) | `regroupL` | RS41/RegroupL | **proved** |
| [RS1] Proposition 4.2, up to Lemma 4.2 | `rhs_expand` | RS41/Fourier | **proved** |
| [RS1] Lemmas 4.2, 4.3 | `J_eq_subInt` | RS41/Cycles | **proved** |
| [RS1] Proposition 4.2, regrouping by cycles | `regroupR` | RS41/RegroupR | **proved** |
| [RS1] Proposition 4.3, with (4.35) | `Yloc_eq_Xloc` | RS41/Kac | **proved** |
| facts about `U_G` | `bsum_embG`, `integrable_subInt`, `subInt_congr` | RS41/Basic | **proved** |
| absolute convergence of `C_n^{(q)}` | `summable_unr` | Sec2/Unr | **proved** |
| `Convergence` (part of the frozen theorem) | `convergence` | Convergence | **proved** |

### Corollaries 1.3 and 1.4

| Paper | Lean name | File | Status |
|---|---|---|---|
| Corollary 1.3 [cor:Smallab] | `corollary13` | Cor/Main | **proved** |
| Corollary 1.4 [cor:absquarefree] | `corollary14` | Cor/Main | **proved** |
| `CorConvergence` (part of the frozen corollaries) | `corConvergence` | Cor/Integrable | **proved** |
| the main term of Theorem 1.2 (i) as a combination of `Φ_c(χ) = ∫ f̂_χ W_c δ` | `decomp` | Cor/Decomp | **proved** |
| linearity of `Φ_c` | `phi_sum`, `phi_const_mul`, `phi_sub` | Cor/PhiLin | **proved** |
| `\|Φ_c(χ)\| ≪ sup \|χ\|` for `supp χ ⊆ K(σ)`, `σ < 2`, from [RS1] Theorem 4.1 | `phi_bound` | Cor/PhiBound | **proved** |
| the phases in `Λ_y` and `q^{(z)}` replaced by `1` | `fiberInt_shift_le`, `fiberInt_bound` | Cor/Shift | **proved** |
| only `ω(a)` blocks survive; `Λ₀^{*ω(a)}(a) = (-1/log T)^{ω(a)} ω(a)! ∏ log p` | `sum_coef_eq_zero`, `sum_coef_eq`, `sum_norm_coef_le` | Cor/Conv | **proved** |
| the main term up to a relative error `≪ log(ab)/log T` | `approx13` | Cor/Approx | **proved** |
| `(𝒜, ℬ, F_𝒜, F_ℬ)` ↦ ordered tuples of blocks (`μ(F_𝒜)μ(F_ℬ) = μ(G)`) | `regroup` | Cor/Regroup | **proved** |
| for symmetric `φ` the term depends only on `c` and the block sizes | `chiS_tuple_eq_std` | Cor/Sym | **proved** |
| counting the choices of `𝒞` and of the blocks with given sizes | `count_tuples` | Cor/Count | **proved** |
| back to `x`-space: the integrals of `I_n^{(r)}` | `phi_std`, `fOf_chiS_std` | Cor/Phys | **proved** |
| `ω(a)! ω(b)! · (sum above) = (-1)^r I_n^{(r)}` | `comb13` | Cor/Comb | **proved** |
| Corollary 1.4: one block, `μ = (-1)^{n-c-1}(n-c-1)!`, phase `e(-cLy/n)`, `binom(n,c)` choices of `𝒞` | `reduce14`, `glue14` | Cor/Reduce14, Cor/Main | **proved** |

## Where the formal proof departs from the paper

1. **Uniformity in the test function.**  From (30mar.3) on, the paper works with
   `φ^{(q)}`, which moves with `T` and `q`, and in Section 6 it applies
   Proposition 5.2 to `φ_F^{(q)}` with `ν` variables.  The constants must therefore
   not depend on the particular translate.  The estimates of Sections 2–5 are stated
   for any function `ψ` in place of `φ^{(q)}`, with constants depending only on a
   bound `M` for `|ψ|` and its Lipschitz constant (`Tame M ψ`).  This makes explicit
   what the paper uses implicitly; the arguments are the same.

2. **Bounds for `g_T` ([RS1] Lemma 3.1).**  The Lean statement uses
   `|g_T(x)| ≪ log T / |x|`, `|g_T(x)| ≪ T/x²` and `∫|g_T| ≪ (log T)²`, which follow from
   two integrations by parts and Stirling's formula.  These lose a factor `log T`
   against the sharp bounds.  As a result, Lemma 2.2, Lemma 3.4, Lemma 3.5,
   Corollary 3.6 and Proposition 3.8 carry extra powers of
   `log T`, stated explicitly in each.  They are absorbed by the powers of `T` that
   the paper has to spare (from `T^{1-δ/3}` to `T^{1-δ/4}`, and from `T^{1-δ/6}` to
   `T^{1-δ/8}`), so Theorem 1.2 is unchanged.  The proof (`RS31/`) is therefore not RS's,
   who shift the contour in `∫ h(r) Γ_ℝ'/Γ_ℝ(1/2 ± iTr) e^{-irx} dr` past the poles of the
   Γ-factor: with `F(r) = h(r) gammaR(Tr)`, `∫|F| ≪ log T`, `∫|F'| ≪ log T` and
   `∫|F''| ≪ T` follow from `gammaR^{(k)}(t) ≪ log(2+|t|)`, `(1+|t|)⁻¹`, `(1+|t|)⁻²`
   (Stirling; zeta23 proves the first two, the third is added from the series for `ψ''`),
   and two integrations by parts in `x` give the pointwise bounds.

3. **Lemma 3.1** [Lemma3.2] is stated with parts (i) and (ii) only; parts (iii) and (iv) are
   not used later.  **Lemma 3.3** does not need its prime-power hypothesis.

4. **Partitions and matchings.**  The sets of `u` disjoint pairs `i_t < j_t` in
   Proposition 5.2 are encoded as involutions of `{1, …, n}`; the labelled partitions
   `(𝒮₊, 𝒮₋, 𝒮₀)` as maps to a three-element type.  These are encodings, not changes.

5. **[RS1] Theorem 4.1** follows [RS1, Section 4]: both sides are regrouped by the
   partition `G` of `{1, …, c}` into the subspaces `U_G` on which their terms live
   (Propositions 4.1 and 4.2), and compared block by block (Proposition 4.3).  Each
   `U_G` is parametrised by all coordinates except the smallest of each block, and the
   changes of variables between this and the natural parametrisations of the two
   sides are done explicitly.  One step is proved differently: RS deduce (4.41), Kac's
   identity `Σ_θ max(0, s_1(θ), …, s_n(θ)) = Σ_A (|A|-1)!(n-|A|)! max(0, Σ_A u)`, from
   Spitzer's convex-minorant bijection, which needs a genericity and continuity
   argument.  The formal proof uses instead an induction on `n`: since the total is the
   same for every ordering, `M(x) = x₁ + M(x₂, …, x_n)` for all orderings when the
   total is positive, and `M(x) = M(x₁, …, x_{n-1})` for all orderings otherwise,
   which gives the recursion `L(u) = (n-1)! max(0, Σu) + Σ_i L(u without u_i)`
   satisfied by both sides.  Also, `V = M(u) + M(-u)` for a closed walk replaces the
   reversal argument of (4.36)–(4.37).  The statements proved are the same.

6. **Proposition 6.2** [prop:5.2] follows the paper, with one change of order: each main term
   `MP T a b χ_F` is first written as a sum of integrals over affine subspaces (the
   blocks carrying factors of `a`, `b` have prescribed sums, the others are paired),
   and only then regrouped by `(𝒜, ℬ, 𝒞)`.  This avoids renumbering the pair variables
   `y_t`, whose numbering depends on an enumeration of the blocks.  The identity holds
   with no condition on `T`, `a`, `b` beyond the support condition; the hypotheses
   `T > 1`, `a, b ≥ 1`, `(a, b) = 1` of `prop52_identity` are not used.

7. **Proposition 6.3** (`f̃_c = f_c`) follows the paper: the paper's `δ(v) = ∫ e(±yv) dy` is made precise as
   Fourier inversion in the block variables, applied to the density of `φ^{(q)}` with
   respect to the block sums (a compactly supported smooth function).  The hyperplane
   integrals are moved between parametrisations by explicit measure-preserving maps.
   The hypotheses `T > 1` and `(a, b) = 1` of `ftil_eq_fc` are not used.

8. **Section 3.**  The statements are the paper's (with the extra powers of `log T` of
   deviation 2); three steps of the proofs differ.
   * **Proposition 3.7** [Prop3.1++]: the cut-off is `|y_ℓ| ≤ T^{δ'/3}` with `δ' = min(δ, 3/2)` instead of
     `T^{δ/3}`.  With the paper's cut-off, the Taylor error bounded as in the paper
     (pointwise on `V`, then integrated, then summed over the diagonal as for `Σ_diag`)
     is `≪ T^{δ/3}/√(ab)` up to logarithms, which is `O(T^{1-δ/4}/√(ab))` only for
     `δ < 12/7`.  With `δ'`
     both errors, `T^{1-δ'/3}` from Lemma 3.5 and `T^{δ'/3}` from the Taylor expansion,
     are `O(T^{1-δ/4}/√(ab))` for every `δ < 2`, and (K2) with `σ > 0` forces `δ < 2`.  The
     statement of Proposition 3.7 is unchanged.
   * **Lemma 3.5** [Lemma3.1]: the sum over `(M, N)` is split by `bM = aN` or not, instead of by
     `|log(M/qN)| ≶ T^{-1+δ/3}` followed by the remark that the first case forces
     `bM = aN`.  Lemma 3.4 is stated and proved for every `m` in both of its forms, so
     each part uses the bound it needs; the sums `S₁`, `S₂` are the paper's.  The proof
     gives `(log T)^{n+1}`, one power better than stated.
   * **Proposition 3.8** [Prop3.1++Irr], `Σ_near`: the reduced fractions `M'/N'` with `N'` in a dyadic block
     `[H, 2H)` are `> 1/(4H²)` apart (`|uN' - vM'| ≥ 1`, as in the paper), so at most
     `1 + 12qηH²` of them lie within `η` of `q`.  This one count replaces the paper's two
     ranges of `H`.

9. **Section 4.**  Proposition 4.2 [LemmaD1] follows the paper.  Lemma 4.1 [LemmaConvolution] is proved without the
   explicit formula (17nov.1) for `Λ^{*r}(ak)` and the split of the primes by the size of
   their exponents `α_i`: instead, induction on `r` gives
   `Λ^{*r}(N) ≤ (r+1)! ∏_{p | N} log p · (log N)^{r-ω(N)}` for every `N ≥ 1` (and
   `Λ^{*r}(N) = 0` if `ω(N) > r`), which is the paper's second bound with `N` for `a`.
   Applied to `N = ak` with `p | k ⇒ p | a` it gives the lemma directly, since
   `log(ak) ≪ log T · (1 + log k)`; the sum over `k` is bounded by
   `Σ k^{-1/2} = ∏_{p | a} (1 - p^{-1/2})^{-1}` as in the paper.

10. **Section 5.**  Proposition 5.2 [Prop4.2] follows the paper.  In Lemma 5.1 [LemmaMT.1]:
   * the prime number theorem is used with von Mangoldt weights,
     `Σ_{n ≤ T} Λ(n)²/n F(log n/log T) = (log T)² ∫₀¹ y F(y) dy + O(log T)` (prime powers
     contribute `O(1)`), from zeta23's `Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x)`, and for `F`
     Lipschitz rather than `C¹`, since the lemma is stated uniformly over Lipschitz `ψ`
     (`Tame`): partial summation in unit steps of `n`.  The `u`-variable version is proved by
     induction on `u` (Fubini on `[0,1]^u`);
   * the condition `(m_j, ab) = 1` is removed after the reduction to distinct primes (each
     prime dividing `ab` costs `O((log T)^{2u-2})`, and there are `≤ n` of them) instead of
     before it.

11. **[RS1] Lemmas 3.6, 3.8, 3.9.**
   * **Lemma 3.6** follows [RS1]: the cut-off is removed (3.45), the hyperplane integral is
     written with Fourier transforms (3.46), and Stirling's formula gives the main term (3.48).
     Step (3.46), which [RS1] call Parseval, is proved as Fourier inversion at `0` for the
     convolution `H(s) = ∫_{Σy=s} ∏ f_j`.  The truncation error is bounded with the weaker
     bounds for `g_T` of deviation 2, so it is `≪ T^{-δ/3} (log T)^{2n}`, which is still
     `o((log T)^{k-1})`.  It is stated in `RS36/Main.lean` rather than in
     `RudnickSarnak.lean`, because its proof uses the hyperplane bounds of `Sec3/Hyper`.
   * **Lemmas 3.8, 3.9**: [RS1] collect, in each pair of tuples, the entries that are powers of
     the same prime, for all primes at once, and bound the resulting product over distinct
     primes of the factors (3.59).  The formal proof collects one prime at a time (the prime of
     the first entry) and inducts on the number of entries:
     `F(r, s) ≤ Σ_{I ∋ 1, J} G(|I|, |J|) · F(r - |I|, s - |J|)`.  The factors `G` are bounded as
     in [RS1]: only `|I| = |J| = 1` with exponent `1` gives `Σ_p (log p)²/p ≪ (log Y)²`, the
     others are `O(1)`.  For `ζ` these bounds are elementary (the `T_p ≤ 4 log p/√p` bound and
     Mertens).  The statements are those of the paper.

12. **Corollaries 1.3 and 1.4.**  The steps are the paper's; where they are carried out differs.
   * **Where the phases are removed.**  The paper removes the phases of `Λ_y` and `q^{(z)}` in
     the `x`-space form of the main term (with `f` and `δ((x₁+⋯+x_c)/c)`).  The formal proof
     removes them in the Fourier-side form `f̃_c` of Proposition 6.2, where the main term is a
     combination of `Φ_c(χ) = ∫ f̂_χ W_c δ` with `χ` an integral of `φ^{(q)}` over the fibres of
     the block sums.  There the phases are the block sums `t = log m/log T` and the shift of `φ`
     by `L/n`; removing them changes `χ` by `O(Σ|t| + |L|) = O(log(ab)/log T)` in sup norm
     (`φ` is Lipschitz with compact support).  `|Φ_c(χ)| ≪ sup|χ|` for `supp χ ⊆ K(σ)`, `σ < 2`,
     follows from [RS1] Theorem 4.1, which writes `Φ_c(χ)` as a combination of integrals of
     `χ` over bounded sets.  This avoids decay estimates for `f`.  Only the phase-free terms are
     taken back to `x`-space, by the Fourier inversion of `f̃_c = f_c` (`P63`).
   * **Only `ω(a)` blocks survive.**  Instead of the paper's bound for splitting `p^α` over `k`
     blocks, the proof uses `Λ^{*m}(a) = 0` for `m < ω(a)`, `Λ^{*ω(a)}(a) = ω(a)! ∏_{p|a} log p`,
     and for `m > ω(a)` the bound `Λ^{*m}(a) ≤ (m+1)! ∏ log p (log a)^{m-ω(a)}` of deviation 9.
   * **Counting.**  The paper's "`G` arises `binom(r, ω(a))` times" and "counting the choices of
     `𝒞` and `G` with assigned sizes" become one count over ordered tuples of blocks: the
     quadruples `(𝒜, ℬ, F_𝒜, F_ℬ)`, weighted by `ω(a)! ω(b)!`, are the ordered tuples of `r`
     blocks, and those with sizes `(n₁, …, n_r)` and `|𝒞| = c` number `n!/(c! ∏ n_i!)`.
     Symmetry of `φ` is used on the Fourier side: a permutation increasing on each block and on
     `𝒞` moves any tuple to consecutive blocks.
   * **Corollary 1.4** is an exact identity: for `q = p` the main term of Theorem 1.2 (i) equals
     `N(T) k(𝐡)/√p · (log p/log T) · cor14Sum` with no error, so the error is that of
     Theorem 1.2 (i).
   * As for the main theorem, the frozen statement also asserts that the integrals in
     `I_n^{(r)}` and in Corollary 1.4 converge (`CorConvergence`).

## External sources

`zeta23/` (Anthropic's formal-math, Apache-2.0) supplies the explicit formula used in
Lemma 2.1, Stirling's formula for the Gamma factor and the prime sums; see
`Zeta23/PORTED.md`.
