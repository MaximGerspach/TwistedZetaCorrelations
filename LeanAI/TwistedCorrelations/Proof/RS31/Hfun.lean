/-
  [RS1] Lemma 3.1, the weight `h`: for `g ∈ C_c^∞(ℝ)`, `r ↦ h(r) = ∫ g(u) e^{iru} du` is
  smooth on the real line and each of its derivatives is `≪ (1 + |r|)⁻²`.

  On the real line `h(r) = ĝ(-r/2π)` (`Checks.hOf_eq_fourier`), and `ĝ` is a Schwartz
  function (`HasCompactSupport.toSchwartzMap`, `SchwartzMap.fourier_coe`).
-/
import LeanAI.TwistedCorrelations.Proof.Defs
import LeanAI.TwistedCorrelations.Checks

open scoped ContDiff FourierTransform

noncomputable section

namespace TwistedCorrelations.Proof.RS31

namespace HfunAux

theorem hOf_eq_schwartz {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (fun r : ℝ => hOf g r) =
      fun r : ℝ => (𝓕 (hgc.toSchwartzMap hg)) (-(1 / (2 * Real.pi)) * r) := by
  funext r
  rw [Checks.hOf_eq_fourier, SchwartzMap.fourier_coe]
  rfl

end HfunAux

theorem contDiff_hOf {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ContDiff ℝ ∞ fun r : ℝ => hOf g r := by
  rw [HfunAux.hOf_eq_schwartz hg hgc]
  exact ((𝓕 (hgc.toSchwartzMap hg)).smooth ⊤).comp (contDiff_const.mul contDiff_id)

/-- Every derivative of `h` is `≪ (1 + |r|)⁻²` on the real line. -/
theorem norm_iteratedDeriv_hOf_le {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      ‖iteratedDeriv k (fun r : ℝ => hOf g r) r‖ ≤ C / (1 + |r|) ^ 2 := by
  set s := 𝓕 (hgc.toSchwartzMap hg)
  set c : ℝ := -(1 / (2 * Real.pi)) with hc
  rw [HfunAux.hOf_eq_schwartz hg hgc,
    iteratedDeriv_comp_const_smul ((s.smooth ⊤).of_le (by exact_mod_cast le_top)) c]
  set M := 2 ^ 2 * (Finset.Iic (2, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) s
  have hM : ∀ y : ℝ, (1 + |y|) ^ 2 * ‖iteratedDeriv k s y‖ ≤ M := by
    intro y
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2, k)) le_rfl le_rfl s y
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at this
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨|c| ^ k * (2 * Real.pi) ^ 2 * M, by positivity, fun r => ?_⟩
  rw [norm_smul, norm_pow, Real.norm_eq_abs, le_div_iff₀ (by positivity)]
  have h1 : 1 + |r| ≤ 2 * Real.pi * (1 + |c * r|) := by
    have hpi0 : 0 < Real.pi := Real.pi_pos
    rw [abs_mul, hc, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
    rw [mul_add, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    linarith
  calc |c| ^ k * ‖iteratedDeriv k s (c * r)‖ * (1 + |r|) ^ 2
      ≤ |c| ^ k * ‖iteratedDeriv k s (c * r)‖ * (2 * Real.pi * (1 + |c * r|)) ^ 2 := by
        gcongr
    _ = |c| ^ k * (2 * Real.pi) ^ 2 * ((1 + |c * r|) ^ 2 * ‖iteratedDeriv k s (c * r)‖) := by
        ring
    _ ≤ |c| ^ k * (2 * Real.pi) ^ 2 * M := by gcongr; exact hM _

end TwistedCorrelations.Proof.RS31
