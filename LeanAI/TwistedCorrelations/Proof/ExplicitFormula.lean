/-
  Section 2 of the paper: the explicit formula, the integral representation
  (30mar.3) and the polar terms.
-/
import LeanAI.TwistedCorrelations.Proof.RudnickSarnak
import Zeta23.WeilEF.Main
import Zeta23.WeilEF.GammaRBracket

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

/-! ### Lemma 2.1 -/

/-- The function to which the explicit formula of `zeta23` is applied:
`k(u) = T g(Tu + ξ T log T)`, whose transform is `z ↦ h(z/T) T^{-izξ}`. -/
def kEF (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) (u : ℝ) : ℂ :=
  (T : ℂ) * g (T * u + ξ * T * Real.log T)

theorem kEF_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (T ξ : ℝ) :
    ContDiff ℝ 2 (kEF T g ξ) := by
  have h : ContDiff ℝ ∞ (kEF T g ξ) := contDiff_const.mul (hg.comp (by fun_prop))
  exact contDiff_infty.1 h 2

theorem kEF_hasCompactSupport {g : ℝ → ℂ} (hgc : HasCompactSupport g) {T : ℝ} (hT : 0 < T)
    (ξ : ℝ) : HasCompactSupport (kEF T g ξ) := by
  have h : HasCompactSupport fun u : ℝ => g (T * u + ξ * T * Real.log T) :=
    hgc.comp_homeomorph
      ((Homeomorph.mulLeft₀ T hT.ne').trans (Homeomorph.addRight (ξ * T * Real.log T)))
  exact h.mul_left (f := fun _ => (T : ℂ))

/-- The transform of `kEF`: `∫ k(u) e^{izu} du = h(z/T) T^{-izξ}`. -/
theorem paperFT_kEF {g : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (ξ : ℝ) (z : ℂ) :
    Zeta23.paperFT (kEF T g ξ) z =
      hOf g (z / T) * Complex.exp (-(Complex.I * z * ((ξ * Real.log T : ℝ) : ℂ))) := by
  set c : ℝ := ξ * T * Real.log T with hc
  set F : ℝ → ℂ := fun v => g v * Complex.exp (Complex.I * (z / T) * v) *
    Complex.exp (-(Complex.I * z * ((ξ * Real.log T : ℝ) : ℂ))) with hF
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  have key : ∀ u : ℝ, kEF T g ξ u * Complex.exp (Complex.I * z * u) = (T : ℂ) * F (T * u + c) := by
    intro u
    simp only [kEF, hF]
    rw [mul_assoc (g _), ← Complex.exp_add]
    have e : Complex.I * (z / T) * ((T * u + c : ℝ) : ℂ) +
        -(Complex.I * z * ((ξ * Real.log T : ℝ) : ℂ)) = Complex.I * z * u := by
      rw [hc]; push_cast; field_simp; ring
    rw [e]; ring
  unfold Zeta23.paperFT
  simp_rw [key]
  rw [integral_const_mul]
  have h1 : ∫ u : ℝ, F (T * u + c) = |T⁻¹| • ∫ v : ℝ, F v := by
    rw [Measure.integral_comp_mul_left (fun w => F (w + c)) T, integral_add_right_eq_self F c]
  rw [h1, abs_of_pos (inv_pos.2 hT), Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
    mul_inv_cancel₀ hT', one_mul]
  simp only [hF]
  rw [integral_mul_const]
  rfl

/-- `∫ (r : ℝ), T * f r = T * ∫ f`: the substitution `r = Ts` in the Gamma-factor integral. -/
theorem integral_comp_mul_pos {F : ℝ → ℂ} {T : ℝ} (hT : 0 < T) :
    ∫ r : ℝ, F r = (T : ℂ) * ∫ s : ℝ, F (T * s) := by
  rw [Measure.integral_comp_mul_left F T, abs_of_pos (inv_pos.2 hT), Complex.real_smul,
    ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hT.ne'), one_mul]

/-- The Gamma factor term of `zeta23` is that of the paper. -/
theorem gammaR_eq (t : ℝ) : gammaR t = (Zeta23.EF.gammaBracket t : ℂ) := by
  rw [gammaR, Zeta23.WeilEF.gammaR_bracket]
  unfold Zeta23.EF.gammaBracket
  congr 4
  ring

/-- `n ↦ Λ(n)/√n · G(T log n)` has finite support when `G` has compact support. -/
theorem summable_vM_comp {G : ℝ → ℂ} (hG : HasCompactSupport G) {T : ℝ} (hT : 0 < T) :
    Summable fun n : ℕ => ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * G (T * Real.log n) := by
  obtain ⟨R, hR⟩ := hG.isCompact.isBounded.subset_closedBall 0
  apply summable_of_hasFiniteSupport
  refine (Finset.range (⌊Real.exp (R / T)⌋₊ + 1)).finite_toSet.subset ?_
  intro n hn
  simp only [Function.mem_support, ne_eq] at hn
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  push Not at hlt
  apply hn
  have hexp : Real.exp (R / T) < n := Nat.lt_of_floor_lt (by omega)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hRT : R < T * Real.log n := by
    have h := Real.log_lt_log (Real.exp_pos _) hexp
    rw [Real.log_exp, div_lt_iff₀ hT] at h
    linarith
  have hG0 : G (T * Real.log n) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h' := hR h
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hT.le (Real.log_nonneg hn1))] at h'
    linarith
  rw [hG0, mul_zero]

/-- Sums over the list of zeros: an entry for each zero and each unit of its multiplicity. -/
theorem zeroIndex_sum {a : nontrivialZeros → ℂ}
    (h : Summable fun ρ : nontrivialZeros => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * a ρ) :
    Summable (fun z : ZeroIndex => a z.1) ∧
      ∑' z : ZeroIndex, a z.1 =
        ∑' ρ : nontrivialZeros, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * a ρ := by
  have hn : Summable fun ρ : nontrivialZeros =>
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖a ρ‖ := by
    have := summable_norm_iff.2 h
    simpa [norm_mul] using this
  have hs : Summable fun z : (Σ ρ : nontrivialZeros, Fin (analyticOrderNatAt riemannZeta ρ)) =>
      ‖a z.1‖ := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun ρ => (hasSum_fintype _).summable, ?_⟩
    simpa [tsum_fintype] using hn
  have hs' : Summable fun z : (Σ ρ : nontrivialZeros, Fin (analyticOrderNatAt riemannZeta ρ)) =>
      a z.1 := hs.of_norm
  refine ⟨hs', ?_⟩
  change ∑' z : (Σ ρ : nontrivialZeros, Fin (analyticOrderNatAt riemannZeta ρ)), a z.1 = _
  rw [Summable.tsum_sigma' (fun ρ => (hasSum_fintype _).summable) hs']
  congr 1
  funext ρ
  simp [tsum_fintype]

/-- The right-hand side of `zeta23`'s explicit formula for `kEF` is that of Lemma 2.1. -/
theorem literatureRHS_kEF {g : ℝ → ℂ} (hgc : HasCompactSupport g) {T : ℝ} (hT : 1 < T)
    (ξ : ℝ) : Zeta23.EF.literatureRHS (kEF T g ξ) = EF T g ξ := by
  have hT0 : 0 < T := by linarith
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT0.ne'
  set c : ℝ := ξ * T * Real.log T with hc
  -- the polar terms
  have hP : Zeta23.paperFT (kEF T g ξ) (Complex.I / 2) +
      Zeta23.paperFT (kEF T g ξ) (-Complex.I / 2) = Pol T g ξ := by
    rw [paperFT_kEF hT0, paperFT_kEF hT0]
    unfold Pol
    have e1 : Complex.I / 2 / (T : ℂ) = Complex.I / (2 * T) := by ring
    have e2 : -Complex.I / 2 / (T : ℂ) = -Complex.I / (2 * T) := by ring
    have e3 : Complex.exp (-(Complex.I * (Complex.I / 2) * ((ξ * Real.log T : ℝ) : ℂ))) =
        ((T ^ (ξ / 2) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hT0, Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (-((ξ : ℂ) * (Real.log T : ℂ)) / 2) * Complex.I_mul_I
    have e4 : Complex.exp (-(Complex.I * (-Complex.I / 2) * ((ξ * Real.log T : ℝ) : ℂ))) =
        ((T ^ (-ξ / 2) : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos hT0, Complex.ofReal_exp]
      congr 1
      push_cast
      linear_combination (((ξ : ℂ) * (Real.log T : ℂ)) / 2) * Complex.I_mul_I
    rw [e1, e2, e3, e4]
    ring
  -- the prime sums
  have hplus : Summable fun n : ℕ => ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      g (c + T * Real.log n) := by
    have hG : HasCompactSupport fun x : ℝ => g (c + x) :=
      hgc.comp_homeomorph (Homeomorph.addLeft c)
    simpa using summable_vM_comp hG hT0
  have hminus : Summable fun n : ℕ => ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      g (c - T * Real.log n) := by
    have hG : HasCompactSupport fun x : ℝ => g (c - x) :=
      hgc.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft c))
    have := summable_vM_comp hG hT0
    simpa [sub_eq_add_neg] using this
  have hS : -∑' n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (kEF T g ξ (Real.log n) + kEF T g ξ (-Real.log n)) =
      T * Splus T g ξ + T * Sminus T g ξ := by
    have hk : ∀ n : ℕ, ((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (kEF T g ξ (Real.log n) + kEF T g ξ (-Real.log n)) =
        T * (((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * g (c + T * Real.log n)) +
        T * (((vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * g (c - T * Real.log n)) := by
      intro n
      unfold kEF
      rw [show T * Real.log n + ξ * T * Real.log T = c + T * Real.log n by rw [hc]; ring,
        show T * -Real.log n + ξ * T * Real.log T = c - T * Real.log n by rw [hc]; ring]
      ring
    simp_rw [hk]
    rw [(hplus.mul_left _).tsum_add (hminus.mul_left _), tsum_mul_left, tsum_mul_left]
    unfold Splus Sminus
    rw [← hc]
    ring
  -- the Gamma factor
  have hG : (1 / (2 * Real.pi) : ℂ) *
      ∫ r : ℝ, Zeta23.paperFT (kEF T g ξ) r * (Zeta23.EF.gammaBracket r : ℂ) =
      T * gT T g c := by
    simp_rw [paperFT_kEF hT0]
    unfold gT
    rw [integral_comp_mul_pos hT0]
    have h2 : ∀ s : ℝ, hOf g (((T * s : ℝ) : ℂ) / T) *
        Complex.exp (-(Complex.I * ((T * s : ℝ) : ℂ) * ((ξ * Real.log T : ℝ) : ℂ))) *
        (Zeta23.EF.gammaBracket (T * s) : ℂ) =
        hOf g s * gammaR (T * s) * Complex.exp (-(Complex.I * s * (c : ℂ))) := by
      intro s
      have e1 : ((T * s : ℝ) : ℂ) / T = s := by push_cast; field_simp
      have e2 : -(Complex.I * ((T * s : ℝ) : ℂ) * ((ξ * Real.log T : ℝ) : ℂ)) =
          -(Complex.I * s * (c : ℂ)) := by rw [hc]; push_cast; ring
      rw [e1, e2, ← gammaR_eq]
      ring
    simp_rw [h2]
    ring
  unfold Zeta23.EF.literatureRHS EF
  rw [← hc] at *
  linear_combination hP + hS + hG

/-- **Lemma 2.1** (explicit formula) [ExplicitFormula]: for `g ∈ C_c^∞(ℝ)` and `T > 1` the sum
over the zeros converges absolutely, and
`Σ_γ h(γ/T) T^{-iγξ} = T g_T(ξ T log T) + T S⁺(ξ) + T S⁻(ξ) + P(ξ)`.
It is deduced from the explicit formula of `zeta23` applied to `u ↦ T g(T u + ξ T log T)`. -/
theorem explicitFormula {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 1 < T) (ξ : ℝ) :
    Summable (fun z : ZeroIndex =>
        hOf g (z.γ / T) * Complex.exp (-(Complex.I * z.γ * ((ξ * Real.log T : ℝ) : ℂ)))) ∧
      Zsum T g ξ = EF T g ξ := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hsum, heq⟩ := Zeta23.WeilEF.EF_lit_zetaZeroConfig (kEF T g ξ) (kEF_contDiff hg T ξ)
    (kEF_hasCompactSupport hgc hT0 ξ)
  simp only [paperFT_kEF hT0] at hsum heq
  obtain ⟨hs, ht⟩ := zeroIndex_sum (a := fun ρ =>
    hOf g ((((ρ : ℂ) - 1 / 2) / Complex.I) / T) *
      Complex.exp (-(Complex.I * (((ρ : ℂ) - 1 / 2) / Complex.I) * ((ξ * Real.log T : ℝ) : ℂ))))
    hsum
  refine ⟨hs, ?_⟩
  unfold Zsum
  rw [← literatureRHS_kEF hgc hT ξ, ← heq]
  exact ht

end TwistedCorrelations.Proof
