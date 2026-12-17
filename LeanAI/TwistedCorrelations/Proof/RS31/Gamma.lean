/-
  [RS1] Lemma 3.1, the Γ-factor `gammaR(t) = Γ_ℝ'/Γ_ℝ(1/2 + it) + Γ_ℝ'/Γ_ℝ(1/2 - it)`:
  it is smooth, `gammaR(t) ≪ log(2 + |t|)`, `gammaR'(t) ≪ (1 + |t|)⁻¹` and
  `gammaR''(t) ≪ (1 + |t|)⁻²`.

  `gammaR = 2π μ` with zeta23's `μ` (`Zeta23.WeilEF.gammaR_bracket`).  The bounds for
  `|t| ≥ 1` are Stirling's formula for `μ` (`Zeta23.StirlingVert.mu_stirling`),
  `Zeta23.MuFields.mu_deriv_bound` and `mu_deriv2_bound`; for `|t| ≤ 1` they hold by
  continuity (`Zeta23.mu_smooth`).
-/
import LeanAI.TwistedCorrelations.Proof.Defs
import LeanAI.TwistedCorrelations.Proof.RS31.Mu2
import Zeta23.WeilEF.GammaRBracket

open scoped ContDiff

noncomputable section

namespace TwistedCorrelations.Proof.RS31

/-- `gammaR = 2π μ`. -/
theorem gammaR_eq_mu (t : ℝ) : gammaR t = ((2 * Real.pi * Zeta23.mu t : ℝ) : ℂ) := by
  unfold gammaR
  rw [Zeta23.WeilEF.gammaR_bracket]
  congr 1
  unfold Zeta23.mu
  have hw : (1 / 4 + (t : ℂ) / 2 * Complex.I) = 1 / 4 + Complex.I * t / 2 := by ring
  rw [hw]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

namespace GammaAux

theorem gammaR_eq_fun : gammaR = fun t : ℝ => ((2 * Real.pi * Zeta23.mu t : ℝ) : ℂ) :=
  funext gammaR_eq_mu

/-- `d/dt ((c f(t) : ℝ) : ℂ) = ((c f'(t) : ℝ) : ℂ)`. -/
theorem deriv_ofReal_const_mul (c : ℝ) {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun t : ℝ => ((c * f t : ℝ) : ℂ)) = fun t => ((c * deriv f t : ℝ) : ℂ) := by
  funext t
  exact (((hf t).hasDerivAt).const_mul c).ofReal_comp.deriv

theorem mu_differentiable : Differentiable ℝ Zeta23.mu :=
  Zeta23.mu_smooth.differentiable (by simp)

theorem deriv_mu_contDiff : ContDiff ℝ ∞ (deriv Zeta23.mu) := by
  simpa using Zeta23.mu_smooth.iterate_deriv 1

theorem deriv_gammaR_eq :
    deriv gammaR = fun t : ℝ => ((2 * Real.pi * deriv Zeta23.mu t : ℝ) : ℂ) := by
  rw [gammaR_eq_fun, deriv_ofReal_const_mul _ mu_differentiable]

theorem deriv2_gammaR_eq :
    deriv (deriv gammaR) = fun t : ℝ => ((2 * Real.pi * deriv (deriv Zeta23.mu) t : ℝ) : ℂ) := by
  rw [deriv_gammaR_eq, deriv_ofReal_const_mul _ (deriv_mu_contDiff.differentiable (by simp))]

theorem norm_ofReal_two_pi_mul (x : ℝ) : ‖((2 * Real.pi * x : ℝ) : ℂ)‖ = 2 * Real.pi * |x| := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]

/-- A continuous real function is bounded on `[-1, 1]`. -/
theorem exists_bound_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 → |f t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun t ht => ?_⟩
  have := hM t (abs_le.mp ht)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

end GammaAux

open GammaAux

theorem contDiff_gammaR : ContDiff ℝ ∞ gammaR := by
  rw [gammaR_eq_fun]
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Zeta23.mu_smooth)

/-- Stirling: `gammaR(t) ≪ log(2 + |t|)`. -/
theorem norm_gammaR_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖gammaR t‖ ≤ C * Real.log (2 + |t|) := by
  obtain ⟨A, hA⟩ := Zeta23.StirlingVert.mu_stirling
  obtain ⟨M, hM0, hM⟩ := exists_bound_Icc (f := Zeta23.mu) Zeta23.mu_smooth.continuous
  have hπ := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2π : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  set K : ℝ := Real.log (2 * Real.pi) + 2 * Real.pi * |A| with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 + K / Real.log 2 + 2 * Real.pi * M / Real.log 2, by positivity, fun t => ?_⟩
  rw [gammaR_eq_mu, norm_ofReal_two_pi_mul]
  have hlog2t : Real.log 2 ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlogpos : 0 < Real.log (2 + |t|) := hl2.trans_le hlog2t
  have hKle : K ≤ K / Real.log 2 * Real.log (2 + |t|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlog2t hK0
  have hMle : 2 * Real.pi * M ≤ 2 * Real.pi * M / Real.log 2 * Real.log (2 + |t|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hlog2t (by positivity)
  have hKt : 0 ≤ K / Real.log 2 * Real.log (2 + |t|) := by positivity
  have hMt : 0 ≤ 2 * Real.pi * M / Real.log 2 * Real.log (2 + |t|) := by positivity
  rcases le_or_gt |t| 1 with ht | ht
  · have := hM t ht
    have h1 : 2 * Real.pi * |Zeta23.mu t| ≤ 2 * Real.pi * M :=
      mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  · have hAt := hA t ht.le
    have ht0 : 0 < |t| := by linarith
    have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    -- |μ t| ≤ (1/2π) |log(|t|/2π)| + |A|
    have hAt' : |A| / t ^ 2 ≤ |A| := div_le_self (abs_nonneg A) hsq
    have hAt'' : A / t ^ 2 ≤ |A| / t ^ 2 :=
      div_le_div_of_nonneg_right (le_abs_self A) (by positivity)
    have hlog : |Real.log (|t| / (2 * Real.pi))| ≤ Real.log (2 + |t|) + Real.log (2 * Real.pi) := by
      rw [Real.log_div ht0.ne' (by positivity)]
      have h1 : 0 ≤ Real.log |t| := Real.log_nonneg ht.le
      have h2 : Real.log |t| ≤ Real.log (2 + |t|) := Real.log_le_log ht0 (by linarith)
      rw [abs_le]; constructor <;> linarith
    have hmu : |Zeta23.mu t| ≤ (1 / (2 * Real.pi)) * |Real.log (|t| / (2 * Real.pi))| + |A| := by
      have := abs_sub_abs_le_abs_sub (Zeta23.mu t)
        ((1 / (2 * Real.pi)) * Real.log (|t| / (2 * Real.pi)))
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))] at this
      linarith
    have h2 : 2 * Real.pi * |Zeta23.mu t| ≤ |Real.log (|t| / (2 * Real.pi))| + 2 * Real.pi * |A| := by
      have := mul_le_mul_of_nonneg_left hmu (by positivity : (0:ℝ) ≤ 2 * Real.pi)
      rw [mul_add, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      exact this
    nlinarith

/-- `gammaR'(t) ≪ (1 + |t|)⁻¹`. -/
theorem norm_deriv_gammaR_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv gammaR t‖ ≤ C / (1 + |t|) := by
  obtain ⟨A, hA⟩ := Zeta23.MuFields.mu_deriv_bound
  obtain ⟨M, hM0, hM⟩ := exists_bound_Icc deriv_mu_contDiff.continuous
  have hπ := Real.pi_pos
  refine ⟨2 * Real.pi * (2 * |A| + 2 * M), by positivity, fun t => ?_⟩
  rw [deriv_gammaR_eq, norm_ofReal_two_pi_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : 0 < 1 + |t| := by positivity
  rw [le_div_iff₀ h1]
  rcases le_or_gt |t| 1 with ht | ht
  · have := hM t ht
    have h2 : |deriv Zeta23.mu t| * (1 + |t|) ≤ M * 2 :=
      mul_le_mul this (by linarith) h1.le hM0
    nlinarith [abs_nonneg A]
  · have ht0 : 0 < |t| := by linarith
    have h2 : |deriv Zeta23.mu t| * |t| ≤ |A| := by
      rw [← le_div_iff₀ ht0]
      exact (hA t ht.le).trans (div_le_div_of_nonneg_right (le_abs_self A) ht0.le)
    have h3 : |deriv Zeta23.mu t| * (1 + |t|) ≤ |deriv Zeta23.mu t| * (2 * |t|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    nlinarith [abs_nonneg A]

/-- `gammaR''(t) ≪ (1 + |t|)⁻²`. -/
theorem norm_deriv2_gammaR_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv (deriv gammaR) t‖ ≤ C / (1 + |t|) ^ 2 := by
  obtain ⟨A, hA⟩ := mu_deriv2_bound
  have hπ := Real.pi_pos
  refine ⟨2 * Real.pi * |A|, by positivity, fun t => ?_⟩
  rw [deriv2_gammaR_eq, norm_ofReal_two_pi_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (hA t).trans (div_le_div_of_nonneg_right (le_abs_self A) (by positivity))

end TwistedCorrelations.Proof.RS31
