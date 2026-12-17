/-
  [RS1] Lemma 3.1, three integrals against the weight `(1 + |r|)⁻²`, for `T ≥ 2`:
  * `∫ log(2 + T|r|) (1 + |r|)⁻² dr ≪ log T`, since `log(2 + T|r|) ≤ log T + log(2 + |r|)`;
  * `∫ T (1 + T|r|)⁻¹ (1 + |r|)⁻² dr ≪ log T`, from `∫_{|r| ≤ 1} T/(1 + T|r|) dr = 2 log(1 + T)`;
  * `∫ T² (1 + T|r|)⁻² (1 + |r|)⁻² dr ≪ T`, from `∫ T²/(1 + T|r|)² dr = 2T`.

  Proof route (all three): the integrand is `φ |r|` with `0 ≤ φ`; by evenness
  (`integral_comp_abs`) the integral is `2 ∫_{(0,∞)} φ`, and on `(0, ∞)` we bound `φ ≤ G'` for an
  explicit antiderivative `G` with a limit at `∞` (FTC on `(0, ∞)`):
  * `log(2 + Tx) ≤ 2 log T + log(1 + x)`, `G = -(2 log T + log(1 + x) + 1)/(1 + x)`,
    value `2 log T + 1`;
  * `T/((1 + Tx)(1 + x)²) ≤ 2(T/(1 + Tx) - 1/(1 + x))`, `G = 2 log((1 + Tx)/(1 + x)) → 2 log T`;
  * `T²/((1 + Tx)²(1 + x)²) ≤ T²/(1 + Tx)²`, `G = -T/(1 + Tx)`, value `T`.
-/
import Mathlib

open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS31

namespace WeightedAux

open Set Filter Topology

/-- An even function `φ ∘ |·|` is integrable on `ℝ` as soon as `φ` is integrable on `(0, ∞)`. -/
lemma integrable_comp_abs_of_integrableOn {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Ioi 0)) :
    Integrable (fun x => φ |x|) := by
  have hf : IntegrableOn (fun x => φ |x|) (Ioi 0) :=
    hφ.congr_fun (fun x hx => by rw [abs_of_pos (show (0:ℝ) < x from hx)]) measurableSet_Ioi
  have int_Iic : IntegrableOn (fun x ↦ φ |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  have := int_Iic.union hf
  rwa [Iic_union_Ioi, integrableOn_univ] at this

/-- Comparison with the derivative `ψ = G'` of a function with a limit at infinity. -/
lemma integrable_and_integral_le {φ ψ G : ℝ → ℝ} {l : ℝ} (hφm : Measurable φ)
    (hderiv : ∀ x ∈ Ici (0:ℝ), HasDerivAt G (ψ x) x)
    (hφ0 : ∀ x ∈ Ioi (0:ℝ), 0 ≤ φ x) (hle : ∀ x ∈ Ioi (0:ℝ), φ x ≤ ψ x)
    (hG : Tendsto G atTop (𝓝 l)) :
    Integrable (fun x => φ |x|) ∧ ∫ x, φ |x| ≤ 2 * (l - G 0) := by
  have hψ0 : ∀ x ∈ Ioi (0:ℝ), 0 ≤ ψ x := fun x hx => (hφ0 x hx).trans (hle x hx)
  have hψi : IntegrableOn ψ (Ioi 0) := integrableOn_Ioi_deriv_of_nonneg' hderiv hψ0 hG
  have hψv : ∫ x in Ioi 0, ψ x = l - G 0 := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hψ0 hG
  have hφi : IntegrableOn φ (Ioi 0) := by
    refine hψi.mono' hφm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 x hx)]
    exact hle x hx
  refine ⟨integrable_comp_abs_of_integrableOn hφi, ?_⟩
  rw [integral_comp_abs, ← hψv]
  gcongr 2 * ?_
  exact setIntegral_mono_on hφi hψi measurableSet_Ioi hle

end WeightedAux

open Set Filter Topology WeightedAux

theorem weighted_log : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Integrable (fun r : ℝ => Real.log (2 + T * |r|) / (1 + |r|) ^ 2) ∧
      ∫ r : ℝ, Real.log (2 + T * |r|) / (1 + |r|) ^ 2 ≤ C * Real.log T := by
  refine ⟨8, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 1 / 2 ≤ Real.log T := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) hT
    linarith
  have key := integrable_and_integral_le
    (φ := fun x => Real.log (2 + T * x) / (1 + x) ^ 2)
    (ψ := fun x => (2 * Real.log T + Real.log (1 + x)) / (1 + x) ^ 2)
    (G := fun y => -(2 * Real.log T + Real.log (1 + y) + 1) * (1 + y)⁻¹) (l := 0)
    (by fun_prop)
    (fun x hx => by
      have hx' : (0:ℝ) ≤ x := hx
      have hne' : 1 + x ≠ 0 := by positivity
      have h2 : HasDerivAt (fun y => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      have h3 : HasDerivAt (fun y => -(2 * Real.log T + Real.log (1 + y) + 1) * (1 + y)⁻¹)
          (-(1 / (1 + x)) * (1 + x)⁻¹
            + -(2 * Real.log T + Real.log (1 + x) + 1) * (-1 / (1 + x) ^ 2)) x :=
        (((h2.log hne').const_add (2 * Real.log T)).add_const 1).neg.mul (h2.inv hne')
      refine h3.congr_deriv ?_
      field_simp
      ring)
    (fun x hx => by
      have hx' : (0:ℝ) < x := hx
      have : 0 ≤ Real.log (2 + T * x) := Real.log_nonneg (by nlinarith)
      positivity)
    (fun x hx => by
      have hx' : (0:ℝ) < x := hx
      gcongr
      rw [show 2 * Real.log T = Real.log (T ^ 2) by rw [Real.log_pow]; norm_num,
        ← Real.log_mul (by positivity) (by positivity)]
      gcongr
      nlinarith [mul_pos hT0 hx',
        mul_nonneg (mul_nonneg hT0.le hx'.le) (by linarith : (0:ℝ) ≤ T - 1)])
    (by
      have h2 : Tendsto (fun y : ℝ => 1 + y) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_id
      have h4 : Tendsto (fun y : ℝ => Real.log (1 + y) / (1 + y)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using
          (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp h2
      have h5 := ((tendsto_inv_atTop_zero.comp h2).const_mul (2 * Real.log T + 1)).add h4
      simp only [mul_zero, add_zero] at h5
      have h6 := h5.neg
      simp only [neg_zero] at h6
      refine h6.congr fun y => ?_
      simp only [Function.comp_apply]
      ring)
  refine ⟨key.1, key.2.trans ?_⟩
  simp
  linarith

theorem weighted_one : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Integrable (fun r : ℝ => T / ((1 + T * |r|) * (1 + |r|) ^ 2)) ∧
      ∫ r : ℝ, T / ((1 + T * |r|) * (1 + |r|) ^ 2) ≤ C * Real.log T := by
  refine ⟨4, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have key := integrable_and_integral_le
    (φ := fun x => T / ((1 + T * x) * (1 + x) ^ 2))
    (ψ := fun x => 2 * (T / (1 + T * x) - 1 / (1 + x)))
    (G := fun y => 2 * (Real.log (1 + T * y) - Real.log (1 + y))) (l := 2 * Real.log T)
    (by fun_prop)
    (fun x hx => by
      have hx' : (0:ℝ) ≤ x := hx
      have hne : 1 + T * x ≠ 0 := by positivity
      have hne' : 1 + x ≠ 0 := by positivity
      have h1 : HasDerivAt (fun y => 1 + T * y) T x := by
        simpa using ((hasDerivAt_id x).const_mul T).const_add 1
      have h2 : HasDerivAt (fun y => 1 + y) 1 x := by
        simpa using (hasDerivAt_id x).const_add 1
      exact ((h1.log hne).sub (h2.log hne')).const_mul 2)
    (fun x hx => by
      have hx' : (0:ℝ) < x := hx
      positivity)
    (fun x hx => by
      have hx' : (0:ℝ) < x := hx
      rw [show 2 * (T / (1 + T * x) - 1 / (1 + x)) = 2 * (T - 1) / ((1 + T * x) * (1 + x)) by
        field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ T * x := by positivity
      nlinarith [mul_nonneg this hx'.le, mul_nonneg (mul_nonneg this hx'.le) hx'.le])
    (by
      have h1 : Tendsto (fun y : ℝ => T - (T - 1) * (1 + y)⁻¹) atTop (𝓝 T) := by
        have h2 : Tendsto (fun y : ℝ => 1 + y) atTop atTop :=
          tendsto_atTop_add_const_left _ _ tendsto_id
        simpa using (tendsto_inv_atTop_zero.comp h2).const_mul (T - 1) |>.const_sub T
      have h3 := ((Real.continuousAt_log hT0.ne').tendsto.comp h1).const_mul 2
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
      have hne : 1 + T * y ≠ 0 := by positivity
      have hne' : 1 + y ≠ 0 := by positivity
      simp only [Function.comp_apply]
      rw [← Real.log_div hne hne']
      congr 2
      field_simp
      ring)
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  simp
  ring

theorem weighted_two : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    Integrable (fun r : ℝ => T ^ 2 / ((1 + T * |r|) ^ 2 * (1 + |r|) ^ 2)) ∧
      ∫ r : ℝ, T ^ 2 / ((1 + T * |r|) ^ 2 * (1 + |r|) ^ 2) ≤ C * T := by
  refine ⟨2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have key := integrable_and_integral_le
    (φ := fun x => T ^ 2 / ((1 + T * x) ^ 2 * (1 + x) ^ 2))
    (ψ := fun x => T ^ 2 / (1 + T * x) ^ 2) (G := fun y => -T * (1 + T * y)⁻¹) (l := 0)
    (by fun_prop)
    (fun x hx => by
      have hx' : (0:ℝ) ≤ x := hx
      have hne : 1 + T * x ≠ 0 := by positivity
      have h1 : HasDerivAt (fun y => 1 + T * y) T x := by
        simpa using ((hasDerivAt_id x).const_mul T).const_add 1
      exact ((h1.inv hne).const_mul (-T)).congr_deriv (by ring))
    (fun x hx => by
      have hx' : (0:ℝ) < x := hx
      positivity)
    (fun x hx => by
      have hx' : (0:ℝ) < x := hx
      rw [div_le_div_iff_of_pos_left (by positivity) (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 + T * x), sq_nonneg x])
    (by
      have h1 : Tendsto (fun y : ℝ => 1 + T * y) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hT0)
      simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (-T))
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  simp

end TwistedCorrelations.Proof.RS31
