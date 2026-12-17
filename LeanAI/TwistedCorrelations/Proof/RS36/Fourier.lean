/-
  [RS1] Lemma 3.6, first step: the integral of a product over the hyperplane `Σ y = 0` in terms
  of Fourier transforms, `∫_{Σy=0} ∏ f_j(y_j) dy = (1/2π) ∫ ∏ f̂_j(r) dr` with
  `f̂(r) = ∫ f(y) e^{iry} dy` ([RS1, (3.46)], "Parseval").

  Proof.  `H(s) = ∫_{Σy = s} ∏ f_j(y_j) dy` is the convolution `f₁ ∗ ⋯ ∗ f_n` (as `intDelta n (-s)`).
  It is integrable, and continuous since the `f_j` are bounded, continuous and integrable.  By
  Fubini (`∏ f_j(y_j)` is integrable on `ℝⁿ`), `∫ H(s) e^{irs} ds = ∏_j f̂_j(r)`, which is integrable
  by hypothesis.  Fourier inversion at `s = 0` gives `H(0) = (1/2π) ∫ ∏ f̂_j`.  (Mathlib's Fourier
  transform is `𝓕 f(ξ) = ∫ e^{-2πiξx} f(x) dx`; rescale `r = -2πξ`.)
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped BigOperators FourierTransform
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS36

namespace FourierAux

variable {k : ℕ} (f : Fin (k + 1) → ℝ → ℂ)

/-- The product of the last `k` factors. -/
def P (u : Fin k → ℝ) : ℂ := ∏ j, f j.succ (u j)

/-- `H(s) = ∫_{Σy = s} ∏ f_j(y_j) dy`. -/
def H (s : ℝ) : ℂ := ∫ u : Fin k → ℝ, f 0 (s - ∑ i, u i) * P f u

lemma integrable_P (hi : ∀ j, Integrable (f j)) : Integrable (P f) :=
  Integrable.fintype_prod (fun j => hi j.succ)

lemma continuous_P (hc : ∀ j, Continuous (f j)) : Continuous (P f) := by
  unfold P
  exact continuous_finsetProd _ fun j _ => (hc j.succ).comp (continuous_apply j)

lemma norm_exp_I (r s : ℝ) : ‖Complex.exp (Complex.I * r * s)‖ = 1 := by
  simp [Complex.norm_exp]

lemma integrable_prod (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Integrable (f j)) (r : ℝ) :
    Integrable (fun p : ℝ × (Fin k → ℝ) =>
      f 0 (p.1 - ∑ i, p.2 i) * P f p.2 * Complex.exp (Complex.I * r * p.1))
      (volume.prod volume) := by
  have hP := continuous_P f hc
  have h0 := hc 0
  have hcont : Continuous (fun p : ℝ × (Fin k → ℝ) =>
      f 0 (p.1 - ∑ i, p.2 i) * P f p.2 * Complex.exp (Complex.I * r * p.1)) := by
    fun_prop
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  constructor
  · filter_upwards with u
    have h1 : Integrable (fun s => f 0 (s - ∑ i, u i) * P f u) :=
      ((hi 0).comp_sub_right _).mul_const _
    refine h1.mul_bdd (c := 1) (by fun_prop) ?_
    filter_upwards with s
    exact (norm_exp_I r s).le
  · have : (fun u : Fin k → ℝ => ∫ s, ‖f 0 (s - ∑ i, u i) * P f u *
        Complex.exp (Complex.I * r * s)‖) = fun u => (∫ s, ‖f 0 s‖) * ‖P f u‖ := by
      funext u
      simp_rw [norm_mul, norm_exp_I, mul_one]
      rw [integral_mul_const, integral_sub_right_eq_self (fun s => ‖f 0 s‖)]
    rw [this]
    exact (integrable_P f hi).norm.const_mul _

lemma fourier_H (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Integrable (f j)) (r : ℝ) :
    ∫ s : ℝ, H f s * Complex.exp (Complex.I * r * s) =
      ∏ j, ∫ y : ℝ, f j y * Complex.exp (Complex.I * r * y) := by
  unfold H
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap (f := fun (s : ℝ) (u : Fin k → ℝ) =>
    f 0 (s - ∑ i, u i) * P f u * Complex.exp (Complex.I * r * s)) (integrable_prod f hc hi r)]
  have hin : ∀ u : Fin k → ℝ, ∫ s : ℝ, f 0 (s - ∑ i, u i) * P f u *
      Complex.exp (Complex.I * r * s) = (∫ y : ℝ, f 0 y * Complex.exp (Complex.I * r * y)) *
        ∏ j, (f j.succ (u j) * Complex.exp (Complex.I * r * u j)) := by
    intro u
    have := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun t => f 0 t * P f u * Complex.exp (Complex.I * r * ((t + ∑ i, u i : ℝ) : ℂ)))
      (∑ i, u i)
    simp only [sub_add_cancel] at this
    rw [this]
    have he : ∀ t : ℝ, Complex.exp (Complex.I * r * ((t + ∑ i, u i : ℝ) : ℂ)) =
        Complex.exp (Complex.I * r * t) * ∏ j, Complex.exp (Complex.I * r * u j) := by
      intro t
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      rw [mul_add, Finset.mul_sum]
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    unfold P
    rw [← integral_mul_const]
    congr 1
    funext t
    ring
  simp_rw [hin]
  rw [integral_const_mul, Fin.prod_univ_succ]
  congr 1
  exact integral_fintype_prod_eq_prod
    (fun (j : Fin k) (y : ℝ) => f j.succ y * Complex.exp (Complex.I * r * y))

lemma continuous_H (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Integrable (f j))
    (hb : ∀ j, ∃ B, ∀ y, ‖f j y‖ ≤ B) : Continuous (H f) := by
  obtain ⟨B, hB⟩ := hb 0
  have hP := continuous_P f hc
  have h0 := hc 0
  refine continuous_of_dominated (bound := fun u => B * ‖P f u‖) ?_ ?_
    ((integrable_P f hi).norm.const_mul B) ?_
  · intro s
    exact (by fun_prop : Continuous fun u : Fin k → ℝ =>
      f 0 (s - ∑ i, u i) * P f u).aestronglyMeasurable
  · intro s
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · filter_upwards with u
    fun_prop

lemma integrable_H (hc : ∀ j, Continuous (f j)) (hi : ∀ j, Integrable (f j)) :
    Integrable (H f) := by
  have := (integrable_prod f hc hi 0).integral_prod_left
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at this
  exact this

end FourierAux

open FourierAux in
/-- `∫_{Σy=0} ∏ f_j(y_j) dy = (1/2π) ∫ ∏_j f̂_j(r) dr`. -/
theorem intDelta_prod_eq {k : ℕ} (f : Fin (k + 1) → ℝ → ℂ) (hc : ∀ j, Continuous (f j))
    (hi : ∀ j, Integrable (f j)) (hb : ∀ j, ∃ B, ∀ y, ‖f j y‖ ≤ B)
    (hF : Integrable fun r : ℝ => ∏ j, ∫ y, f j y * Complex.exp (Complex.I * r * y)) :
    intDelta (k + 1) 0 (fun y => ∏ j, f j (y j)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, ∏ j, ∫ y, f j y * Complex.exp (Complex.I * r * y) := by
  set G : ℝ → ℂ := fun r : ℝ => ∏ j, ∫ y, f j y * Complex.exp (Complex.I * r * y) with hG
  have hlhs : intDelta (k + 1) 0 (fun y => ∏ j, f j (y j)) = H f 0 := by
    simp only [intDelta, H, P, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_zero]
  have h𝓕 : 𝓕 (H f) = fun w => G (-(2 * Real.pi) * w) := by
    funext w
    rw [Real.fourier_real_eq_integral_exp_smul, hG]
    simp only
    rw [← fourier_H f hc hi]
    congr 1
    funext v
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hinv := (integrable_H f hc hi).fourierInv_fourier_eq
    (h𝓕 ▸ hF.comp_mul_left' (neg_ne_zero.mpr (by positivity)))
    (continuous_H f hc hi hb).continuousAt (v := 0)
  rw [hlhs, ← hinv, Real.fourierInv_eq', h𝓕]
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul]
  rw [Measure.integral_comp_mul_left, Complex.real_smul, abs_inv, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  push_cast
  ring

end TwistedCorrelations.Proof.RS36
