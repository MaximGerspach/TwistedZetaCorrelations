/-
  [RS1] Lemma 3.1, the Γ-factor: the bound `μ''(τ) ≪ (1 + |τ|)⁻²` for zeta23's
  `μ(τ) = (1/2π) Re ψ(1/4 + iτ/2) - log π/(2π)`.

  zeta23 proves `μ ∈ C^∞` (`Zeta23.mu_smooth`), Stirling's formula for `μ`
  (`Zeta23.StirlingVert.mu_stirling`) and `μ'(τ) ≪ 1/|τ|` (`Zeta23.MuFields.mu_deriv_bound`,
  from the trigamma series `ψ'(z) = Σ_{n ≥ 0} (z + n)⁻²`, `Zeta23.Stirling.hasSum_trigamma`).
  This file adds the second derivative, from `ψ''(z) = -2 Σ_{n ≥ 0} (z + n)⁻³` and
  `Σ_n |1/4 + iτ/2 + n|⁻³ ≪ (1 + |τ|)⁻²`.
-/
import Zeta23.GammaFacts
import Zeta23.GammaFacts.Mu
import Zeta23.GammaFacts.StirlingVert

open scoped ContDiff

noncomputable section

namespace TwistedCorrelations.Proof.RS31

namespace Mu2Aux

open Complex Filter Topology

/-- The inner affine map `x ↦ 1/4 + i x/2`. -/
def g (x : ℝ) : ℂ := (1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ)

lemma g_eq (x : ℝ) : g x = ((1 / 4 : ℝ) : ℂ) + Complex.I * ((x / 2 : ℝ) : ℂ) := by
  unfold g
  push_cast
  ring

lemma g_mem (x : ℝ) : g x ∈ Complex.integerComplement := by
  rw [g_eq]
  exact Zeta23.MuFields.abscissa_mem (by norm_num) (by norm_num) (x / 2)

lemma hasDerivAt_g (x : ℝ) : HasDerivAt g (Complex.I / 2) x := by
  have h1 : HasDerivAt (fun x : ℝ => ((x : ℝ) : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 := (h1.const_mul (Complex.I / 2)).const_add ((1 / 4 : ℂ))
  have hg : g = fun x : ℝ => (1 / 4 : ℂ) + (Complex.I / 2) * (x : ℂ) := rfl
  rw [hg]
  simpa using h2

/-- Chain rule for `x ↦ Re G(1/4 + i x/2)`. -/
lemma hasDerivAt_re_comp {G : ℂ → ℂ} {G' : ℂ} {x : ℝ} (hG : HasDerivAt G G' (g x)) :
    HasDerivAt (fun y : ℝ => (G (g y)).re) (((Complex.I / 2) • G').re) x := by
  have h3 : HasDerivAt (G ∘ g) ((Complex.I / 2) • G') x := HasDerivAt.scomp x hG (hasDerivAt_g x)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h3

lemma analyticAt_digamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    AnalyticAt ℂ Complex.digamma z :=
  DifferentiableOn.analyticAt
    (fun _ hw => (Zeta23.Stirling.differentiableAt_digamma hw).differentiableWithinAt)
    (isOpen_compl_range_intCast.mem_nhds hz)

lemma deriv_mu_eq : deriv Zeta23.mu = fun x : ℝ =>
    1 / (2 * Real.pi) * ((Complex.I / 2) • deriv Complex.digamma (g x)).re := by
  funext x
  have h1 := hasDerivAt_re_comp (G := Complex.digamma)
    (Zeta23.Stirling.differentiableAt_digamma (g_mem x)).hasDerivAt
  have h2 := (h1.const_mul (1 / (2 * Real.pi))).sub_const (Real.log Real.pi / (2 * Real.pi))
  have h5 : Zeta23.mu = fun y : ℝ =>
      1 / (2 * Real.pi) * (Complex.digamma (g y)).re - Real.log Real.pi / (2 * Real.pi) := by
    funext y
    unfold Zeta23.mu g
    rw [show ((1 / 4 : ℂ) + Complex.I * (y : ℂ) / 2)
        = (1 / 4 : ℂ) + (Complex.I / 2) * (y : ℂ) from by ring]
  rw [h5]
  exact h2.deriv

lemma deriv2_mu_eq (x : ℝ) : deriv (deriv Zeta23.mu) x =
    1 / (2 * Real.pi) *
      ((Complex.I / 2) • ((Complex.I / 2) • deriv (deriv Complex.digamma) (g x))).re := by
  rw [deriv_mu_eq]
  have hd : DifferentiableAt ℂ (deriv Complex.digamma) (g x) :=
    (analyticAt_digamma (g_mem x)).deriv.differentiableAt
  have h1 := hasDerivAt_re_comp (G := fun w => (Complex.I / 2) • deriv Complex.digamma w)
    (hd.hasDerivAt.const_smul (Complex.I / 2))
  exact (h1.const_mul (1 / (2 * Real.pi))).deriv

/-- `ψ''(z) = Σ_n d/dz (z + n)⁻²` on the line `Re z = 1/4`. -/
lemma hasSum_deriv2 (x : ℝ) :
    HasSum (fun n : ℕ => deriv (fun w : ℂ => ((w + n) ^ 2)⁻¹) (g x))
      (deriv (deriv Complex.digamma) (g x)) := by
  set z := g x with hz
  have hzre : z.re = 1 / 4 := by rw [hz, g_eq]; simp
  set U : Set ℂ := Metric.ball z (1 / 8) with hU
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hzU : z ∈ U := Metric.mem_ball_self (by norm_num)
  have hre : ∀ w ∈ U, 1 / 8 < w.re ∧ w.re < 3 / 8 := by
    intro w hw
    have h1 : |(w - z).re| ≤ ‖w - z‖ := Complex.abs_re_le_norm _
    have h2 : ‖w - z‖ < 1 / 8 := by rw [← dist_eq_norm]; exact hw
    rw [Complex.sub_re, hzre] at h1
    have h3 := abs_lt.mp (lt_of_le_of_lt h1 h2)
    constructor <;> linarith [h3.1, h3.2]
  have hmem : ∀ w ∈ U, w ∈ Complex.integerComplement := by
    intro w hw
    have e : w = (w.re : ℂ) + Complex.I * (w.im : ℂ) := by
      rw [mul_comm]; exact (Complex.re_add_im w).symm
    rw [e]
    exact Zeta23.MuFields.abscissa_mem (by linarith [(hre w hw).1]) (by linarith [(hre w hw).2])
      w.im
  have hnorm_low : ∀ w ∈ U, ∀ n : ℕ, (1 / 2) * ((1 / 4 : ℝ) + n) ≤ ‖w + n‖ := by
    intro w hw n
    have h1 : (w + n).re ≤ ‖w + n‖ := Complex.re_le_norm _
    have h2 : (w + n).re = w.re + n := by simp
    have := (hre w hw).1
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hne : ∀ w ∈ U, ∀ n : ℕ, w + n ≠ 0 := by
    intro w hw n h
    have h1 := hnorm_low w hw n
    rw [h, norm_zero] at h1
    have : (0 : ℝ) < (1 / 2) * ((1 / 4 : ℝ) + n) := by positivity
    linarith
  set F : ℕ → ℂ → ℂ := fun n w => ((w + n) ^ 2)⁻¹ with hF
  set u : ℕ → ℝ := fun n => 4 * (((1 / 4 : ℝ) + n) ^ 2 + (0 : ℝ) ^ 2)⁻¹ with hu
  have husum : Summable u := (Zeta23.MuFields.summable_quarter_line 0).mul_left 4
  have hFle : ∀ (n : ℕ) (w : ℂ), w ∈ U → ‖F n w‖ ≤ u n := by
    intro n w hw
    have h1 := hnorm_low w hw n
    have hpos : (0 : ℝ) < (1 / 2) * ((1 / 4 : ℝ) + n) := by positivity
    simp only [hF, hu, norm_inv, norm_pow]
    rw [zero_pow two_ne_zero, add_zero]
    calc (‖w + n‖ ^ 2)⁻¹ ≤ (((1 / 2) * ((1 / 4 : ℝ) + n)) ^ 2)⁻¹ := by gcongr
      _ = 4 * (((1 / 4 : ℝ) + n) ^ 2)⁻¹ := by field_simp; ring
  have hFdiff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := by
    intro n w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((differentiableAt_id.add_const _).pow 2).inv (pow_ne_zero _ (hne w hw n))
  have hkey := hasSum_deriv_of_summable_norm husum hFdiff hUopen hFle hzU
  have hsum_eq : (fun w : ℂ => ∑' n : ℕ, F n w) =ᶠ[𝓝 z] deriv Complex.digamma := by
    filter_upwards [hUopen.mem_nhds hzU] with w hw
    have := (Zeta23.Stirling.hasSum_trigamma (hmem w hw)).tsum_eq
    simpa [hF, one_div] using this
  rw [hsum_eq.deriv_eq] at hkey
  exact hkey

/-- `|ψ''(1/4 + i x/2)| ≤ 96/x²` for `|x| ≥ 1`. -/
lemma norm_deriv2_le {x : ℝ} (hx : 1 ≤ |x|) :
    ‖deriv (deriv Complex.digamma) (g x)‖ ≤ 96 / x ^ 2 := by
  set t : ℝ := x / 2 with htdef
  have htabs : |t| = |x| / 2 := by rw [htdef, abs_div]; norm_num
  have ht : 1 / 2 ≤ |t| := by rw [htabs]; linarith
  have ht0 : 0 < |t| := by linarith
  have hterm : ∀ n : ℕ, ‖deriv (fun w : ℂ => ((w + n) ^ 2)⁻¹) (g x)‖
      ≤ 2 / |t| * (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹ := by
    intro n
    have hre2 : (g x + n).re = (1 / 4 : ℝ) + n := by rw [g_eq]; simp
    have him2 : (g x + n).im = t := by rw [g_eq, htdef]; simp
    have hsq : ‖g x + n‖ ^ 2 = ((1 / 4 : ℝ) + n) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre2, him2]; ring
    have hge : |t| ≤ ‖g x + n‖ := by rw [← him2]; exact Complex.abs_im_le_norm _
    have hne : g x + n ≠ 0 := by
      intro h
      rw [h, norm_zero] at hge
      linarith
    have hc : HasDerivAt (fun w : ℂ => (w + n) ^ 2) (2 * (g x + n)) (g x) := by
      have := ((hasDerivAt_id (g x)).add_const (n : ℂ)).fun_pow 2
      simpa using this
    have hd := hc.fun_inv (pow_ne_zero 2 hne)
    rw [hd.deriv, ← hsq]
    have hr : 0 < ‖g x + n‖ := lt_of_lt_of_le ht0 hge
    rw [norm_div, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_two]
    rw [show 2 * ‖g x + n‖ / (‖g x + n‖ ^ 2) ^ 2 = 2 / ‖g x + n‖ * (‖g x + n‖ ^ 2)⁻¹ by
      field_simp]
    gcongr
  have hg : HasSum (fun n : ℕ => 2 / |t| * (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹)
      (2 / |t| * ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) :=
    (Zeta23.MuFields.summable_quarter_line t).hasSum.mul_left _
  rw [← (hasSum_deriv2 x).tsum_eq]
  refine (tsum_of_norm_bounded hg hterm).trans ?_
  have h12 := Zeta23.MuFields.trigamma_tail_le ht
  have hx0 : 0 < |x| := by linarith
  calc 2 / |t| * ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹ ≤ 2 / |t| * (12 / |t|) := by
        gcongr
    _ = 96 / x ^ 2 := by
        rw [htabs, ← sq_abs x]
        field_simp
        ring

/-- `|μ''(x)| ≤ |ψ''(1/4 + i x/2)| / (8π)`. -/
lemma abs_deriv2_mu_le (x : ℝ) :
    |deriv (deriv Zeta23.mu) x| ≤ ‖deriv (deriv Complex.digamma) (g x)‖ / (8 * Real.pi) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  rw [deriv2_mu_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by
    rw [norm_div, Complex.norm_I, Complex.norm_two]
  have h1 := Complex.abs_re_le_norm
    ((Complex.I / 2) • ((Complex.I / 2) • deriv (deriv Complex.digamma) (g x)))
  rw [norm_smul, norm_smul, hI] at h1
  calc 1 / (2 * Real.pi) *
        |((Complex.I / 2) • ((Complex.I / 2) • deriv (deriv Complex.digamma) (g x))).re|
      ≤ 1 / (2 * Real.pi) * (1 / 2 * (1 / 2 * ‖deriv (deriv Complex.digamma) (g x)‖)) := by
        gcongr
    _ = ‖deriv (deriv Complex.digamma) (g x)‖ / (8 * Real.pi) := by
        field_simp
        ring

end Mu2Aux

/-- `μ''(τ) ≪ (1 + |τ|)⁻²`. -/
theorem mu_deriv2_bound : ∃ C : ℝ, ∀ τ : ℝ, |deriv (deriv Zeta23.mu) τ| ≤ C / (1 + |τ|) ^ 2 := by
  have hcont : Continuous (deriv (deriv Zeta23.mu)) :=
    (ContDiff.iterate_deriv 2 Zeta23.mu_smooth).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨4 * |M| + 16, fun τ => ?_⟩
  have hpos : 0 < (1 + |τ|) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  have hA0 := abs_nonneg (deriv (deriv Zeta23.mu) τ)
  rcases le_or_gt |τ| 1 with hτ | hτ
  · have h1 := hM τ (by rw [Set.mem_Icc]; exact abs_le.mp hτ)
    rw [Real.norm_eq_abs] at h1
    have h2 : (1 + |τ|) ^ 2 ≤ 4 := by nlinarith [abs_nonneg τ]
    have h3 : |deriv (deriv Zeta23.mu) τ| ≤ |M| := h1.trans (le_abs_self M)
    nlinarith [abs_nonneg M]
  · have hb := Mu2Aux.norm_deriv2_le hτ.le
    have ha := Mu2Aux.abs_deriv2_mu_le τ
    have hπ : 3 < Real.pi := Real.pi_gt_three
    have hτ2 : 0 < τ ^ 2 := by
      have := sq_abs τ
      nlinarith
    set P := ‖deriv (deriv Complex.digamma) (Mu2Aux.g τ)‖ with hP
    have hP0 : 0 ≤ P := norm_nonneg _
    have hPb : P * τ ^ 2 ≤ 96 := by
      rw [le_div_iff₀ hτ2] at hb
      exact hb
    have hAb : |deriv (deriv Zeta23.mu) τ| * (8 * Real.pi) ≤ P := by
      rw [le_div_iff₀ (by positivity)] at ha
      exact ha
    have hA : |deriv (deriv Zeta23.mu) τ| * τ ^ 2 ≤ 4 := by
      nlinarith
    have h4 : (1 + |τ|) ^ 2 ≤ 4 * τ ^ 2 := by
      have := sq_abs τ
      nlinarith
    nlinarith [abs_nonneg M]

end TwistedCorrelations.Proof.RS31
