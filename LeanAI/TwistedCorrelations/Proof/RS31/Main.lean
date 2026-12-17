/-
  [RS1] Lemma 3.1, in the form used here (`RS_Lemma3_1`).

  Proof.  `2π g_T(x) = ∫ F(r) e^{-irx} dr` with `F(r) = h(r) gammaR(Tr)`.  With
  `|h^{(k)}(r)| ≪ (1 + |r|)⁻²` (`norm_iteratedDeriv_hOf_le`) and Stirling's bounds
  `gammaR(t) ≪ log(2 + |t|)`, `gammaR'(t) ≪ (1 + |t|)⁻¹`, `gammaR''(t) ≪ (1 + |t|)⁻²`:
  * `∫ |F| ≪ ∫ log(2 + T|r|) (1 + |r|)⁻² ≪ log T` (`weighted_log`), so `|g_T(x)| ≪ log T`;
  * `F' = h' gammaR(T·) + T h gammaR'(T·)`, `∫ |F'| ≪ log T` (`weighted_log`, `weighted_one`),
    and one integration by parts gives `|x g_T(x)| ≪ log T`;
  * `F'' = h'' gammaR(T·) + 2T h' gammaR'(T·) + T² h gammaR''(T·)`, `∫ |F''| ≪ T`
    (`weighted_two`), and two integrations by parts give `x² |g_T(x)| ≪ T`;
  * `∫ |g_T| ≪ (log T)²` (`L1_of_bounds`).

  Deviation from [RS1], who shift the contour in `∫ h(r) gammaR(Tr) e^{-irx} dr` past the
  poles of the Γ-factor: integration by parts gives bounds weaker by a factor `log T`
  (BLUEPRINT, deviation 2).
-/
import LeanAI.TwistedCorrelations.Proof.RS31.Gamma
import LeanAI.TwistedCorrelations.Proof.RS31.Hfun
import LeanAI.TwistedCorrelations.Proof.RS31.Tools
import LeanAI.TwistedCorrelations.Proof.RS31.Weighted

open scoped ContDiff
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS31

namespace MainAux

lemma norm_mul_le_of {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B :=
  (norm_mul_le a b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- A continuous function dominated by an integrable majorant. -/
lemma integrable_and_le {F : ℝ → ℂ} {w : ℝ → ℝ} (hc : Continuous F) (hw : Integrable w)
    (hb : ∀ r, ‖F r‖ ≤ w r) : Integrable F ∧ ∫ r, ‖F r‖ ≤ ∫ r, w r := by
  have hi : Integrable F := hw.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  exact ⟨hi, integral_mono hi.norm hw hb⟩

lemma norm_exp_neg (r x : ℝ) : ‖Complex.exp (-(Complex.I * r * x))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma nonneg_of_mul {C a : ℝ} (ha : 0 < a) (h : 0 ≤ C * a) : 0 ≤ C :=
  (mul_nonneg_iff_of_pos_right ha).1 h

lemma norm_const_le : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
  have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  simp only [Complex.norm_ofNat]
  exact (div_le_one (by positivity)).2 this

end MainAux

open MainAux

/-- **[RS1, Lemma 3.1]**, as stated in `RS_Lemma3_1`. -/
theorem lemma31 {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      (∀ x, ‖gT T g x‖ ≤ C * Real.log T) ∧
      (∀ x, ‖gT T g x‖ * |x| ≤ C * Real.log T) ∧
      (∀ x, ‖gT T g x‖ * x ^ 2 ≤ C * T) ∧
      Integrable (gT T g) ∧ ∫ x, ‖gT T g x‖ ≤ C * Real.log T ^ 2 := by
  obtain ⟨Ch0, hCh0, bh0⟩ := norm_iteratedDeriv_hOf_le hg hgc 0
  obtain ⟨Ch1, hCh1, bh1⟩ := norm_iteratedDeriv_hOf_le hg hgc 1
  obtain ⟨Ch2, hCh2, bh2⟩ := norm_iteratedDeriv_hOf_le hg hgc 2
  simp only [iteratedDeriv_zero] at bh0
  simp only [iteratedDeriv_one] at bh1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at bh2
  have hh : ContDiff ℝ ∞ fun r : ℝ => hOf g r := contDiff_hOf hg hgc
  set h : ℝ → ℂ := fun r : ℝ => hOf g r with hh_def
  obtain ⟨Cg0, hCg0, bg0⟩ := norm_gammaR_le
  obtain ⟨Cg1, hCg1, bg1⟩ := norm_deriv_gammaR_le
  obtain ⟨Cg2, hCg2, bg2⟩ := norm_deriv2_gammaR_le
  obtain ⟨Cl, hl⟩ := weighted_log
  obtain ⟨C1, h1⟩ := weighted_one
  obtain ⟨C2, h2⟩ := weighted_two
  obtain ⟨CL, hL⟩ := L1_of_bounds
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCl : 0 ≤ Cl := by
    refine nonneg_of_mul hlog2 (le_trans (integral_nonneg fun r => ?_) (hl 2 le_rfl).2)
    have : 0 ≤ Real.log (2 + 2 * |r|) := Real.log_nonneg (by linarith [abs_nonneg r])
    positivity
  have hC1 : 0 ≤ C1 := by
    refine nonneg_of_mul hlog2 (le_trans (integral_nonneg fun r => ?_) (h1 2 le_rfl).2)
    positivity
  have hC2 : 0 ≤ C2 := by
    refine nonneg_of_mul two_pos (le_trans (integral_nonneg fun r => ?_) (h2 2 le_rfl).2)
    positivity
  set K0 := Ch0 * Cg0 * Cl with hK0
  set K1 := Ch1 * Cg0 * Cl + Ch0 * Cg1 * C1 with hK1
  set K2 := Ch2 * Cg0 * Cl + 2 * (Ch1 * Cg1) * C1 + Ch0 * Cg2 * C2 with hK2
  have hK0n : 0 ≤ K0 := by positivity
  have hK1n : 0 ≤ K1 := by positivity
  have hK2n : 0 ≤ K2 := by positivity
  set A := K0 + K1 + K2 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max A (CL * A), fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogT_le : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0).trans (by linarith)
  have habs : ∀ r : ℝ, |T * r| = T * |r| := fun r => by rw [abs_mul, abs_of_pos hT0]
  obtain ⟨il, Il⟩ := hl T hT
  obtain ⟨i1, I1⟩ := h1 T hT
  obtain ⟨i2, I2⟩ := h2 T hT
  set wl : ℝ → ℝ := fun r => Real.log (2 + T * |r|) / (1 + |r|) ^ 2 with hwl
  set w1 : ℝ → ℝ := fun r => T / ((1 + T * |r|) * (1 + |r|) ^ 2) with hw1
  set w2 : ℝ → ℝ := fun r => T ^ 2 / ((1 + T * |r|) ^ 2 * (1 + |r|) ^ 2) with hw2
  set G : ℝ → ℂ := fun r => gammaR (T * r) with hG_def
  set F : ℝ → ℂ := fun r => h r * G r with hF_def
  have hGc : ContDiff ℝ ∞ G := contDiff_gammaR.comp (contDiff_const.mul contDiff_id)
  have hFc : ContDiff ℝ ∞ F := hh.mul hGc
  obtain ⟨hhd, hh'⟩ := contDiff_infty_iff_deriv.mp hh
  obtain ⟨hhd', -⟩ := contDiff_infty_iff_deriv.mp hh'
  obtain ⟨hGd, hG'⟩ := contDiff_infty_iff_deriv.mp hGc
  obtain ⟨hGd', -⟩ := contDiff_infty_iff_deriv.mp hG'
  obtain ⟨-, hF'⟩ := contDiff_infty_iff_deriv.mp hFc
  -- the derivatives of `G = gammaR (T ·)` and of `F`
  have dG : ∀ r, deriv G r = T • deriv gammaR (T * r) := fun r =>
    deriv_comp_mul_left T gammaR r
  have ddG : ∀ r, deriv (deriv G) r = T • (T • deriv (deriv gammaR) (T * r)) := by
    intro r
    rw [show deriv G = fun r => T • deriv gammaR (T * r) from funext dG,
      deriv_fun_const_smul_field, deriv_comp_mul_left]
  have dF : deriv F = fun r => deriv h r * G r + h r * deriv G r := by
    funext r; exact deriv_mul (hhd r) (hGd r)
  have ddF : ∀ r, deriv (deriv F) r = deriv (deriv h) r * G r + deriv h r * deriv G r +
      (deriv h r * deriv G r + h r * deriv (deriv G) r) := by
    intro r
    rw [dF]
    exact (((hhd' r).hasDerivAt.mul (hGd r).hasDerivAt).add
      ((hhd r).hasDerivAt.mul (hGd' r).hasDerivAt)).deriv
  -- pointwise bounds
  have bG : ∀ r, ‖G r‖ ≤ Cg0 * Real.log (2 + T * |r|) := fun r => by
    rw [← habs]; exact bg0 (T * r)
  have bdG : ∀ r, ‖deriv G r‖ ≤ T * (Cg1 / (1 + T * |r|)) := fun r => by
    rw [dG, norm_smul, Real.norm_of_nonneg hT0.le, ← habs]
    exact mul_le_mul_of_nonneg_left (bg1 _) hT0.le
  have bddG : ∀ r, ‖deriv (deriv G) r‖ ≤ T * (T * (Cg2 / (1 + T * |r|) ^ 2)) := fun r => by
    rw [ddG, norm_smul, norm_smul, Real.norm_of_nonneg hT0.le, ← habs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bg2 _) hT0.le) hT0.le
  have bF : ∀ r, ‖F r‖ ≤ Ch0 * Cg0 * wl r := fun r => by
    refine (norm_mul_le_of (bh0 r) (bG r)).trans_eq ?_
    simp only [hwl]
    generalize 1 + |r| = a
    ring
  have bF' : ∀ r, ‖deriv F r‖ ≤ Ch1 * Cg0 * wl r + Ch0 * Cg1 * w1 r := fun r => by
    rw [dF]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le_of (bh1 r) (bG r))
      (norm_mul_le_of (bh0 r) (bdG r))).trans_eq ?_)
    simp only [hwl, hw1]
    generalize 1 + |r| = a
    generalize 1 + T * |r| = b
    ring
  have bF'' : ∀ r, ‖deriv (deriv F) r‖ ≤
      Ch2 * Cg0 * wl r + 2 * (Ch1 * Cg1) * w1 r + Ch0 * Cg2 * w2 r := fun r => by
    rw [ddF]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le_of (bh2 r) (bG r)) (norm_mul_le_of (bh1 r) (bdG r))))
      ((norm_add_le _ _).trans (add_le_add (norm_mul_le_of (bh1 r) (bdG r))
        (norm_mul_le_of (bh0 r) (bddG r))))).trans_eq ?_)
    simp only [hwl, hw1, hw2]
    generalize 1 + |r| = a
    generalize 1 + T * |r| = b
    ring
  -- integrability and the `L¹` norms of `F`, `F'`, `F''`
  obtain ⟨hFi, IF⟩ := integrable_and_le hFc.continuous (il.const_mul (Ch0 * Cg0)) bF
  have m1 : Integrable (fun r => Ch1 * Cg0 * wl r + Ch0 * Cg1 * w1 r) :=
    (il.const_mul _).add (i1.const_mul _)
  have m2 : Integrable
      (fun r => Ch2 * Cg0 * wl r + 2 * (Ch1 * Cg1) * w1 r + Ch0 * Cg2 * w2 r) :=
    ((il.const_mul _).add (i1.const_mul _)).add (i2.const_mul _)
  obtain ⟨hF'i, IF'⟩ := integrable_and_le (hFc.continuous_deriv (by simp)) m1 bF'
  obtain ⟨hF''i, IF''⟩ := integrable_and_le (hF'.continuous_deriv (by simp)) m2 bF''
  have JF : ∫ r, ‖F r‖ ≤ K0 * Real.log T := by
    refine IF.trans ?_
    rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left Il (by positivity : 0 ≤ Ch0 * Cg0)
    rw [hK0]; linarith
  have JF' : ∫ r, ‖deriv F r‖ ≤ K1 * Real.log T := by
    refine IF'.trans ?_
    rw [integral_add (il.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
    have e1 := mul_le_mul_of_nonneg_left Il (by positivity : 0 ≤ Ch1 * Cg0)
    have e2 := mul_le_mul_of_nonneg_left I1 (by positivity : 0 ≤ Ch0 * Cg1)
    rw [hK1]; linarith
  have JF'' : ∫ r, ‖deriv (deriv F) r‖ ≤ K2 * T := by
    refine IF''.trans ?_
    have m12 : Integrable (fun r => Ch2 * Cg0 * wl r + 2 * (Ch1 * Cg1) * w1 r) :=
      (il.const_mul _).add (i1.const_mul _)
    rw [integral_add m12 (i2.const_mul _), integral_add (il.const_mul _) (i1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have e1 := mul_le_mul_of_nonneg_left Il (by positivity : 0 ≤ Ch2 * Cg0)
    have e2 := mul_le_mul_of_nonneg_left I1 (by positivity : 0 ≤ 2 * (Ch1 * Cg1))
    have e3 := mul_le_mul_of_nonneg_left I2 (by positivity : 0 ≤ Ch0 * Cg2)
    have f1 := mul_le_mul_of_nonneg_left hlogT_le (by positivity : 0 ≤ Ch2 * Cg0 * Cl)
    have f2 := mul_le_mul_of_nonneg_left hlogT_le (by positivity : 0 ≤ 2 * (Ch1 * Cg1) * C1)
    rw [hK2]; nlinarith
  -- the pointwise bounds for `g_T`
  have hgT : ∀ x : ℝ, gT T g x =
      (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x)) :=
    fun x => rfl
  have hI0 : ∀ x : ℝ, ‖∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x))‖ ≤ ∫ r, ‖F r‖ :=
    fun x => (norm_integral_le_integral_norm _).trans_eq
      (by congr 1; funext r; rw [norm_mul, norm_exp_neg, mul_one])
  have hI1 := abs_mul_norm_integral_le (hFc.of_le (by simp)) hFi hF'i
  have hI2 := sq_mul_norm_integral_le (hFc.of_le (by simp)) hFi hF'i hF''i
  have b0 : ∀ x, ‖gT T g x‖ ≤ A * Real.log T := fun x => by
    rw [hgT, norm_mul]
    calc _ ≤ 1 * (K0 * Real.log T) :=
          mul_le_mul norm_const_le ((hI0 x).trans JF) (norm_nonneg _) zero_le_one
      _ ≤ A * Real.log T := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hlogT.le
  have b1 : ∀ x, ‖gT T g x‖ * |x| ≤ A * Real.log T := fun x => by
    rw [hgT, norm_mul, mul_assoc, mul_comm _ |x|]
    calc _ ≤ 1 * (K1 * Real.log T) :=
          mul_le_mul norm_const_le ((hI1 x).trans JF') (by positivity) zero_le_one
      _ ≤ A * Real.log T := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hlogT.le
  have b2 : ∀ x, ‖gT T g x‖ * x ^ 2 ≤ A * T := fun x => by
    rw [hgT, norm_mul, mul_assoc, mul_comm _ (x ^ 2)]
    calc _ ≤ 1 * (K2 * T) :=
          mul_le_mul norm_const_le ((hI2 x).trans JF'') (by positivity) zero_le_one
      _ ≤ A * T := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hT0.le
  -- `g_T` is continuous
  have hcont : Continuous (gT T g) := by
    have : Continuous fun x : ℝ => ∫ r : ℝ, F r * Complex.exp (-(Complex.I * r * x)) :=
      continuous_of_dominated
        (fun x => (hFc.continuous.mul (by fun_prop)).aestronglyMeasurable)
        (fun x => Filter.Eventually.of_forall fun r => by
          rw [norm_mul, norm_exp_neg, mul_one])
        hFi.norm (Filter.Eventually.of_forall fun r => by fun_prop)
    exact continuous_const.mul this
  obtain ⟨hint, hL1⟩ := hL (gT T g) A T hcont.aestronglyMeasurable hT hA0 b0 b1 b2
  refine ⟨fun x => (b0 x).trans ?_, fun x => (b1 x).trans ?_, fun x => (b2 x).trans ?_, hint,
    hL1.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlogT.le
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hlogT.le
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TwistedCorrelations.Proof.RS31
