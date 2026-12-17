/-
  Section 3: two facts about integrals over the hyperplane `ξ₁ + ⋯ + ξₙ = -L`
  (`intDelta`, which eliminates `ξ₁`).

  * `intDelta_affine`: the change of variables `ξ = c y + d` with `c > 0` and `Σ d = -L`
    moves the hyperplane `Σ ξ = -L` to `Σ y = 0`, with Jacobian `c^{n-1}`.  This is the
    substitution `y_i = ξ_i T log T ± T log m_i` of (1apr.3).
  * `norm_intDelta_le_sum`: if `|F(ξ)| ≤ Σ_i B_i ∏_{j ≠ p_i} G_{ij}(ξ_j)` on the hyperplane,
    then `|∫ F| ≤ Σ_i B_i ∏_{j ≠ p_i} ∫ G_{ij}`.  The coordinate `p_i` is the one eliminated
    by the `δ`-function and the others separate (`Polar.lintegral_hyperplane`).  This is how
    [RS1] bound such integrals in Lemmas 3.4 and 3.6: one factor by its sup norm, the others
    by their `L¹` norms.
-/
import LeanAI.TwistedCorrelations.Proof.Sec2.Polar
import LeanAI.TwistedCorrelations.Proof.Sec2.Expand

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec3

/-- The change of variables `ξ = c y + d`, `Σ d = -L`. -/
theorem intDelta_affine {k : ℕ} (L c : ℝ) (hc : 0 < c) (d : Fin (k + 1) → ℝ)
    (hd : ∑ j, d j = -L) (F : (Fin (k + 1) → ℝ) → ℂ) :
    intDelta (k + 1) L F =
      ((c ^ k : ℝ) : ℂ) * intDelta (k + 1) 0 (fun y => F (fun j => c * y j + d j)) := by
  set dt : Fin k → ℝ := fun i => d i.succ with hdt
  have key : ∀ v : Fin k → ℝ,
      (Fin.cons (-L - ∑ i, (c • v + dt) i) (c • v + dt) : Fin (k + 1) → ℝ) =
        fun j => c * (Fin.cons (-0 - ∑ i, v i) v : Fin (k + 1) → ℝ) j + d j := by
    intro v
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.sum_univ_succ] at hd
      simp only [Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hdt]
      linarith
    · simp [hdt]
  change ∫ u : Fin k → ℝ, F (Fin.cons (-L - ∑ i, u i) u) =
    _ * ∫ v : Fin k → ℝ, F (fun j => c * (Fin.cons (-0 - ∑ i, v i) v : Fin (k + 1) → ℝ) j + d j)
  simp_rw [← key]
  set f : (Fin k → ℝ) → ℂ := fun u => F (Fin.cons (-L - ∑ i, u i) u) with hf
  change ∫ u, f u = _ * ∫ v, f (c • v + dt)
  rw [Measure.integral_comp_smul (μ := volume) (fun w => f (w + dt)) c,
    integral_add_right_eq_self f dt, Module.finrank_fin_fun, Complex.real_smul,
    abs_of_pos (inv_pos.2 (pow_pos hc k)), ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_pos hc k).ne', Complex.ofReal_one, one_mul]

/-- Bounding an integral over the hyperplane by eliminating one coordinate in each term. -/
theorem norm_intDelta_le_sum {k : ℕ} {L : ℝ} {F : (Fin (k + 1) → ℝ) → ℂ} {ι : Type*}
    (s : Finset ι) (p : ι → Fin (k + 1)) (B : ι → ℝ) (G : ι → Fin (k + 1) → ℝ → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hG0 : ∀ i j x, 0 ≤ G i j x) (hGm : ∀ i j, Measurable (G i j))
    (hGi : ∀ i j, Integrable (G i j))
    (hF : ∀ ξ : Fin (k + 1) → ℝ, ∑ j, ξ j = -L →
      ‖F ξ‖ ≤ ∑ i ∈ s, B i * ∏ j ∈ Finset.univ.erase (p i), G i j (ξ j)) :
    ‖intDelta (k + 1) L F‖ ≤ ∑ i ∈ s, B i * ∏ j ∈ Finset.univ.erase (p i), ∫ x, G i j x := by
  have hRHS : 0 ≤ ∑ i ∈ s, B i * ∏ j ∈ Finset.univ.erase (p i), ∫ x, G i j x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hB i)
      (Finset.prod_nonneg fun j _ => integral_nonneg (hG0 i j))
  change ‖∫ u : Fin k → ℝ, F (Polar.Φ L u)‖ ≤ _
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hRHS ?_)
  have hΦm : ∀ j, Measurable fun u : Fin k → ℝ => Polar.Φ L u j := fun j =>
    (continuous_apply j).measurable.comp (Polar.continuous_Φ L k).measurable
  have hmeas : ∀ i, Measurable fun u : Fin k → ℝ => ∏ j ∈ Finset.univ.erase (p i),
      ENNReal.ofReal (G i j (Polar.Φ L u j)) := fun i =>
    Finset.measurable_prod _ fun j _ => ((hGm i j).comp (hΦm j)).ennreal_ofReal
  calc ∫⁻ u : Fin k → ℝ, ENNReal.ofReal ‖F (Polar.Φ L u)‖
      ≤ ∫⁻ u : Fin k → ℝ, ∑ i ∈ s, ENNReal.ofReal (B i) *
          ∏ j ∈ Finset.univ.erase (p i), ENNReal.ofReal (G i j (Polar.Φ L u j)) := by
        refine lintegral_mono fun u => ?_
        have hsum : ∑ j, Polar.Φ L u j = -L := by
          simp only [Polar.Φ, Fin.sum_cons]; ring
        refine (ENNReal.ofReal_le_ofReal (hF _ hsum)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hB i)
          (Finset.prod_nonneg fun j _ => hG0 i j _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (hB i), ENNReal.ofReal_prod_of_nonneg fun j _ => hG0 i j _]
    _ = ∑ i ∈ s, ENNReal.ofReal (B i) *
          ∏ j ∈ Finset.univ.erase (p i), ∫⁻ x, ENNReal.ofReal (G i j x) := by
        rw [lintegral_finsetSum _ fun i _ => (hmeas i).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_const_mul _ (hmeas i),
          Polar.lintegral_hyperplane L (p i) (fun j x => ENNReal.ofReal (G i j x))
            fun j => (hGm i j).ennreal_ofReal]
    _ = ENNReal.ofReal (∑ i ∈ s, B i * ∏ j ∈ Finset.univ.erase (p i), ∫ x, G i j x) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hB i)
          (Finset.prod_nonneg fun j _ => integral_nonneg (hG0 i j))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_mul (hB i),
          ENNReal.ofReal_prod_of_nonneg fun j _ => integral_nonneg (hG0 i j)]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hGi i j)
          (Filter.Eventually.of_forall (hG0 i j))]

end TwistedCorrelations.Proof.Sec3
