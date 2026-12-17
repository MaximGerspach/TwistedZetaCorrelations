/-
  [RS1] Lemma 3.6: the Fourier transform of `g_T`.

  `g_T(x) = (1/2π) ∫ F(r) e^{-irx} dr` with `F(r) = h(r) gammaR(Tr)` continuous and integrable,
  and `g_T` is integrable (`RS_Lemma3_1`), so by Fourier inversion
  `∫ g_T(y) e^{iry} dy = F(r)` (`Continuous.fourierInv_fourier_eq`, after the change
  of variables `r = 2πξ`).  For `g` itself this is the definition of `h = hOf g`.
-/
import LeanAI.TwistedCorrelations.Proof.RudnickSarnak
import LeanAI.TwistedCorrelations.Proof.Sec2.Expand

open scoped ContDiff FourierTransform
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS36

/-- `ĝ(r) = h(r)`, by definition. -/
theorem fourier_g (g : ℝ → ℂ) (r : ℝ) :
    ∫ y, g y * Complex.exp (Complex.I * r * y) = hOf g r := by
  rfl

namespace FourierGTAux

/-- `F(r) = h(r) gammaR(Tr)` is integrable: `|F(r)| ≪ log(2 + T|r|)/(1 + |r|)²`. -/
lemma integrable_F {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 2 ≤ T) : Integrable (fun r : ℝ => hOf g r * gammaR (T * r)) := by
  obtain ⟨Ch0, hCh0, bh0⟩ := RS31.norm_iteratedDeriv_hOf_le hg hgc 0
  simp only [iteratedDeriv_zero] at bh0
  obtain ⟨Cg0, hCg0, bg0⟩ := RS31.norm_gammaR_le
  obtain ⟨Cl, hl⟩ := RS31.weighted_log
  obtain ⟨il, -⟩ := hl T hT
  have hT0 : 0 < T := by linarith
  refine (il.const_mul (Ch0 * Cg0)).mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
  · exact ((RS31.contDiff_hOf hg hgc).continuous.mul
      (RS31.contDiff_gammaR.continuous.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · have h1 := bh0 r
    have h2 := bg0 (T * r)
    rw [abs_mul, abs_of_pos hT0] at h2
    rw [norm_mul]
    calc ‖hOf g r‖ * ‖gammaR (T * r)‖
        ≤ Ch0 / (1 + |r|) ^ 2 * (Cg0 * Real.log (2 + T * |r|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

end FourierGTAux

open FourierGTAux

/-- `ĝ_T(r) = h(r) gammaR(Tr)`.  With `c = 2π` and `G(ξ) = F(cξ)`, `g_T = 𝓕 G`
(change of variables `r = cξ`), so `𝓕⁻ g_T = G` by Fourier inversion, and
`∫ g_T(y) e^{iry} dy = 𝓕⁻ g_T (r/c) = F(r)`. -/
theorem fourier_gT {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 2 ≤ T) (r : ℝ) :
    ∫ y, gT T g y * Complex.exp (Complex.I * r * y) = hOf g r * gammaR (T * r) := by
  set F : ℝ → ℂ := fun r : ℝ => hOf g r * gammaR (T * r) with hF
  have hFc : Continuous F := (RS31.contDiff_hOf hg hgc).continuous.mul
      (RS31.contDiff_gammaR.continuous.comp (continuous_const.mul continuous_id))
  have hFi : Integrable F := integrable_F hg hgc hT
  set c : ℝ := 2 * Real.pi with hc_def
  have hc : 0 < c := by positivity
  set G : ℝ → ℂ := fun ξ => F (c * ξ) with hG
  have hGc : Continuous G := hFc.comp (continuous_const.mul continuous_id)
  have hGi : Integrable G := hFi.comp_mul_left' hc.ne'
  have hgT : 𝓕 G = gT T g := by
    funext x
    rw [Real.fourier_real_eq_integral_exp_smul, gT]
    have := MeasureTheory.Measure.integral_comp_mul_left
      (fun r : ℝ => F r * Complex.exp (-(Complex.I * r * x))) c
    rw [← one_div, abs_of_pos (by positivity : (0:ℝ) < 1 / c), Complex.real_smul] at this
    rw [hc_def] at this
    push_cast at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [hG, smul_eq_mul, hc_def]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  obtain ⟨C, hC⟩ := RS_Lemma3_1 hg hgc
  have hgTi : Integrable (gT T g) := (hC T hT).2.2.2.1
  have hinv : 𝓕⁻ (gT T g) = G := by
    rw [← hgT]; exact hGc.fourierInv_fourier_eq hGi (hgT ▸ hgTi)
  have key := congrFun hinv (r / c)
  rw [Real.fourierInv_eq'] at key
  simp only [hG] at key
  rw [mul_div_cancel₀ _ hc.ne'] at key
  change _ = F r
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, Real.inner_apply, hc_def]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

end TwistedCorrelations.Proof.RS36

