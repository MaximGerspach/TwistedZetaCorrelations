/-
  [RS1] Lemma 3.1, two general facts.

  * Integration by parts in `∫ F(r) e^{-irx} dr`: `x ∫ F(r) e^{-irx} dr = -i ∫ F'(r) e^{-irx} dr`
    for `F` and `F'` integrable, so `|x| |∫ F e^{-irx}| ≤ ∫ |F'|` and
    `x² |∫ F e^{-irx}| ≤ ∫ |F''|`.
  * The `L¹` bound from the three pointwise bounds: if `|f(x)| ≤ A log T`,
    `|x f(x)| ≤ A log T` and `x² |f(x)| ≤ A T`, then
    `∫ |f| ≤ ∫_{|x| ≤ 1} A log T + ∫_{1 ≤ |x| ≤ T} A log T/|x| + ∫_{|x| ≥ T} A T/x² ≪ A (log T)²`.
-/
import Mathlib

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS31

namespace ToolsAux

lemma norm_exp_neg_I (r x : ℝ) : ‖Complex.exp (-(Complex.I * r * x))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma hasDerivAt_exp_neg_I (x r : ℝ) :
    HasDerivAt (fun r : ℝ => Complex.exp (-(Complex.I * r * x)))
      (-(Complex.I * x) * Complex.exp (-(Complex.I * r * x))) r := by
  have h0 : HasDerivAt (fun r : ℝ => ((r : ℝ) : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have h : HasDerivAt (fun r : ℝ => (-(Complex.I * r * x) : ℂ)) (-(Complex.I * x)) r := by
    have := ((h0.const_mul Complex.I).mul_const (x : ℂ)).neg
    rw [mul_one] at this
    exact this
  simpa [mul_comm] using h.cexp

end ToolsAux

/-- One integration by parts: `x ∫ F(r) e^{-irx} dr = -i ∫ F'(r) e^{-irx} dr`. -/
theorem fourier_ibp {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hi : Integrable F)
    (hi' : Integrable (deriv F)) (x : ℝ) :
    (x : ℂ) * ∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x)) =
      -Complex.I * ∫ r : ℝ, deriv F r * Complex.exp (-(Complex.I * r * x)) := by
  set e : ℝ → ℂ := fun r => Complex.exp (-(Complex.I * r * x)) with he_def
  have he : ∀ r, HasDerivAt e (-(Complex.I * x) * e r) r :=
    fun r => ToolsAux.hasDerivAt_exp_neg_I x r
  have hFd : ∀ r, HasDerivAt F (deriv F r) r :=
    fun r => ((hF.differentiable one_ne_zero) r).hasDerivAt
  have hcont : Continuous e := by rw [he_def]; fun_prop
  have hbound : ∀ r, ‖e r‖ ≤ 1 := fun r => (ToolsAux.norm_exp_neg_I r x).le
  have h1 : Integrable (e * deriv F) :=
    hi'.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ hbound)
  have h2 : Integrable ((fun r => -(Complex.I * x) * e r) * F) :=
    hi.bdd_mul (f := fun r => -(Complex.I * x) * e r) (c := ‖-(Complex.I * x)‖ * 1)
      ((continuous_const.mul hcont).aestronglyMeasurable)
      (ae_of_all _ fun r => by rw [norm_mul]; gcongr; exact hbound r)
  have h3 : Integrable (e * F) :=
    hi.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ hbound)
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (fun r _ => he r) (fun r _ => hFd r)
    h1 h2 h3
  have e1 : ∫ r, deriv F r * e r = ∫ r, e r * deriv F r := by
    congr 1; ext r; ring
  have e2 : ∫ r, (-(Complex.I * x) * e r) * F r = -(Complex.I * x) * ∫ r, F r * e r := by
    rw [← integral_const_mul]; congr 1; ext r; ring
  rw [e1, key, e2]
  generalize ∫ r, F r * e r = J
  linear_combination ((x : ℂ) * J) * Complex.I_sq

namespace ToolsAux

lemma abs_mul_norm_integral_eq {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hi : Integrable F)
    (hi' : Integrable (deriv F)) (x : ℝ) :
    |x| * ‖∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x))‖ =
      ‖∫ r : ℝ, deriv F r * Complex.exp (-(Complex.I * r * x))‖ := by
  have h := congrArg norm (fourier_ibp hF hi hi' x)
  rw [norm_mul, norm_mul, Complex.norm_real, norm_neg, Complex.norm_I, one_mul,
    Real.norm_eq_abs] at h
  exact h

end ToolsAux

theorem abs_mul_norm_integral_le {F : ℝ → ℂ} (hF : ContDiff ℝ 1 F) (hi : Integrable F)
    (hi' : Integrable (deriv F)) (x : ℝ) :
    |x| * ‖∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x))‖ ≤ ∫ r : ℝ, ‖deriv F r‖ := by
  rw [ToolsAux.abs_mul_norm_integral_eq hF hi hi' x]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext r; rw [norm_mul, ToolsAux.norm_exp_neg_I, mul_one]

theorem sq_mul_norm_integral_le {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F) (hi : Integrable F)
    (hi' : Integrable (deriv F)) (hi'' : Integrable (deriv (deriv F))) (x : ℝ) :
    x ^ 2 * ‖∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x))‖ ≤
      ∫ r : ℝ, ‖deriv (deriv F) r‖ := by
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hF' : ContDiff ℝ 1 (deriv F) := hF.deriv'
  rw [← sq_abs, sq, mul_assoc, ToolsAux.abs_mul_norm_integral_eq hF1 hi hi' x]
  exact abs_mul_norm_integral_le hF' hi' hi'' x

namespace ToolsAux

open Set

/-- The majorant on `[0, ∞)`: `A log T` on `[0, 1]`, `A log T / t` on `[1, T]`,
`A T / t²` on `(T, ∞)`. -/
def maj (A T : ℝ) (t : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun _ => A * Real.log T) t +
    (Icc 1 T).indicator (fun t => A * Real.log T * t⁻¹) t +
    (Ioi T).indicator (fun t => A * T * t ^ (-2 : ℝ)) t

lemma maj_nonneg {A T : ℝ} (hA : 0 ≤ A) (hT : 1 ≤ T) (t : ℝ) : 0 ≤ maj A T t := by
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  unfold maj
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact indicator_nonneg (fun _ _ => mul_nonneg hA hL) _
  · refine indicator_nonneg (fun s hs => ?_) _
    have : 0 ≤ s := zero_le_one.trans hs.1
    positivity
  · refine indicator_nonneg (fun s hs => ?_) _
    have : 0 ≤ s := (zero_le_one.trans hT).trans (le_of_lt hs)
    have : 0 ≤ T := zero_le_one.trans hT
    positivity

lemma maj_pieces_integrable {A T : ℝ} (hT : 1 ≤ T) :
    Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => A * Real.log T)) ∧
      Integrable ((Icc (1 : ℝ) T).indicator (fun t => A * Real.log T * t⁻¹)) ∧
      Integrable ((Ioi T).indicator (fun t => A * T * t ^ (-2 : ℝ))) := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  refine ⟨(continuousOn_const.integrableOn_Icc).integrable_indicator measurableSet_Icc, ?_, ?_⟩
  · refine ContinuousOn.integrableOn_Icc ?_ |>.integrable_indicator measurableSet_Icc
    refine continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => ?_)
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ne_of_gt (zero_lt_one.trans_le ht.1)
  · refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi
    exact Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) hT0) _

lemma maj_integrable {A T : ℝ} (hT : 1 ≤ T) : Integrable (maj A T) := by
  obtain ⟨i1, i2, i3⟩ := maj_pieces_integrable (A := A) hT
  exact (i1.add i2).add i3

lemma maj_integral {A T : ℝ} (hT : 1 ≤ T) :
    ∫ t, maj A T t = A * Real.log T + A * Real.log T * Real.log T + A := by
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  obtain ⟨i1, i2, i3⟩ := maj_pieces_integrable (A := A) hT
  unfold maj
  rw [integral_add (by exact i1.add i2) i3, integral_add i1 i2,
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Ioi]
  have e1 : ∫ t in Icc (0 : ℝ) 1, A * Real.log T = A * Real.log T := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le zero_le_one]; simp
  have e2 : ∫ t in Icc (1 : ℝ) T, A * Real.log T * t⁻¹ = A * Real.log T * Real.log T := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hT0, div_one]
  have e3 : ∫ t in Ioi T, A * T * t ^ (-2 : ℝ) = A := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT0]
    norm_num
    rw [Real.rpow_neg_one]; field_simp
  rw [e1, e2, e3]

lemma norm_le_maj {f : ℝ → ℂ} {A T : ℝ} (hA : 0 ≤ A) (hT : 1 ≤ T)
    (h1 : ∀ x, ‖f x‖ ≤ A * Real.log T) (h2 : ∀ x, ‖f x‖ * |x| ≤ A * Real.log T)
    (h3 : ∀ x, ‖f x‖ * x ^ 2 ≤ A * T) (x : ℝ) : ‖f x‖ ≤ maj A T |x| := by
  have hL : 0 ≤ Real.log T := Real.log_nonneg hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have t0 : 0 ≤ |x| := abs_nonneg x
  have n1 : 0 ≤ (Icc (0 : ℝ) 1).indicator (fun _ => A * Real.log T) |x| :=
    indicator_nonneg (fun _ _ => mul_nonneg hA hL) _
  have n2 : 0 ≤ (Icc 1 T).indicator (fun t => A * Real.log T * t⁻¹) |x| := by
    refine indicator_nonneg (fun s hs => ?_) _
    have : 0 ≤ s := zero_le_one.trans hs.1
    positivity
  have n3 : 0 ≤ (Ioi T).indicator (fun t => A * T * t ^ (-2 : ℝ)) |x| := by
    refine indicator_nonneg (fun s hs => ?_) _
    have : 0 ≤ s := hT0.le.trans (le_of_lt hs)
    positivity
  unfold maj
  rcases le_or_gt |x| 1 with h | h
  · rw [indicator_of_mem (show |x| ∈ Icc (0 : ℝ) 1 from ⟨t0, h⟩)]
    linarith [h1 x]
  rcases le_or_gt |x| T with h' | h'
  · rw [indicator_of_mem (show |x| ∈ Icc 1 T from ⟨h.le, h'⟩)]
    have : ‖f x‖ ≤ A * Real.log T * |x|⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]; exact h2 x
    linarith
  · rw [indicator_of_mem (show |x| ∈ Ioi T from h')]
    have : ‖f x‖ ≤ A * T * |x| ^ (-2 : ℝ) := by
      rw [Real.rpow_neg t0, Real.rpow_two, sq_abs, ← div_eq_mul_inv,
        le_div_iff₀ (by rw [← sq_abs]; exact pow_pos (hT0.trans h') 2)]
      exact h3 x
    linarith

end ToolsAux

/-- The `L¹` bound from the bounds `A log T`, `A log T/|x|` and `A T/x²`. -/
theorem L1_of_bounds : ∃ C : ℝ, ∀ (f : ℝ → ℂ) (A T : ℝ), AEStronglyMeasurable f → 2 ≤ T →
    0 ≤ A → (∀ x, ‖f x‖ ≤ A * Real.log T) → (∀ x, ‖f x‖ * |x| ≤ A * Real.log T) →
    (∀ x, ‖f x‖ * x ^ 2 ≤ A * T) →
    Integrable f ∧ ∫ x, ‖f x‖ ≤ C * A * Real.log T ^ 2 := by
  refine ⟨14, fun f A T hmeas hT hA h1 h2 h3 => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hmi := ToolsAux.maj_integrable (A := A) hT1
  -- the even majorant `G x = maj |x|`, written as `maj x + maj (-x)`
  set G : ℝ → ℝ := fun x => ToolsAux.maj A T x + ToolsAux.maj A T (-x) with hG
  have hGi : Integrable G := hmi.add hmi.comp_neg
  have hb : ∀ x, ‖f x‖ ≤ G x := by
    intro x
    have := ToolsAux.norm_le_maj hA hT1 h1 h2 h3 x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at this; linarith [ToolsAux.maj_nonneg hA hT1 (-x)]
    · rw [abs_of_neg hx] at this; linarith [ToolsAux.maj_nonneg hA hT1 x]
  have hfi : Integrable f := hGi.mono' hmeas (ae_of_all _ hb)
  refine ⟨hfi, ?_⟩
  have hGint : ∫ x, G x = 2 * (A * Real.log T + A * Real.log T * Real.log T + A) := by
    rw [hG, integral_add hmi hmi.comp_neg, integral_neg_eq_self, ToolsAux.maj_integral hT1]
    ring
  have hL : 1 / 2 < Real.log T := by
    have := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have k1 : 0 ≤ A * Real.log T * (2 * Real.log T - 1) :=
    mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)
  have k2 : 0 ≤ A * (2 * Real.log T - 1) * (2 * Real.log T + 1) :=
    mul_nonneg (mul_nonneg hA (by linarith)) (by linarith)
  calc ∫ x, ‖f x‖ ≤ ∫ x, G x := integral_mono hfi.norm hGi hb
    _ = 2 * (A * Real.log T + A * Real.log T * Real.log T + A) := hGint
    _ ≤ 14 * A * Real.log T ^ 2 := by nlinarith

end TwistedCorrelations.Proof.RS31
