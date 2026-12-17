/-
  [RS1] Lemma 3.6, (3.48): `∫ h₁(r) ⋯ h_n(r) gammaR(Tr)^k dr = k(𝐡) (log T)^k + O((log T)^{k-1})`.

  By Stirling's formula (`Zeta23.StirlingVert.mu_stirling`, with `gammaR = 2π μ`,
  `RS31.gammaR_eq_mu`), `|gammaR(t) - log|t|| ≤ C` for `|t| ≥ 1`, and `gammaR` is bounded on
  `|t| ≤ 1` (`RS31.norm_gammaR_le`).  Hence `|gammaR(Tr) - log T| ≤ C (1 + |log|r||)` for all
  `r ≠ 0` and `T ≥ 2`, and `|gammaR(Tr)| ≤ log T + C (1 + |log|r||)`; so
  `|gammaR(Tr)^k - (log T)^k| ≤ C' (log T)^{k-1} (1 + |log|r||)^k`.  With
  `|h_j(r)| ≤ C/(1+|r|)²` (`RS31.norm_iteratedDeriv_hOf_le`) and
  `∫ (1 + |log|r||)^k (1+|r|)^{-2} dr < ∞`, this gives the claim.
-/
import LeanAI.TwistedCorrelations.Proof.RS31.Gamma
import LeanAI.TwistedCorrelations.Proof.RS31.Hfun
import Zeta23.GammaFacts.StirlingVert

open scoped ContDiff BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS36.AsympAux

/-- `(1 + y)^n ≤ 2^n n! e · e^{y/2}` for `y ≥ 0`. -/
theorem one_add_pow_le_exp (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ n ≤ 2 ^ n * n.factorial * Real.exp 1 * Real.exp (y / 2) := by
  have h := Real.pow_div_factorial_le_exp (x := (1 + y) / 2) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf, div_pow] at h
  have he : Real.exp ((1 + y) / 2) ≤ Real.exp 1 * Real.exp (y / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have := mul_le_mul_of_nonneg_right he (le_of_lt hf)
  calc (1 + y) ^ n = 2 ^ n * ((1 + y) ^ n / 2 ^ n) := by field_simp
    _ ≤ 2 ^ n * (Real.exp ((1 + y) / 2) * n.factorial) := by gcongr
    _ ≤ 2 ^ n * (Real.exp 1 * Real.exp (y / 2) * n.factorial) := by gcongr
    _ = 2 ^ n * n.factorial * Real.exp 1 * Real.exp (y / 2) := by ring

/-- The weight `B(r) = (1 + |log r|)^n / (1 + |r|)^2`. -/
def wB (n : ℕ) (r : ℝ) : ℝ := (1 + |Real.log r|) ^ n / (1 + |r|) ^ 2

theorem wB_neg (n : ℕ) (r : ℝ) : wB n (-r) = wB n r := by
  simp [wB, Real.log_neg_eq_log]

theorem wB_nonneg (n : ℕ) (r : ℝ) : 0 ≤ wB n r := by
  unfold wB; positivity

theorem measurable_wB (n : ℕ) : Measurable (wB n) := by
  unfold wB; fun_prop

/-- An even function integrable on `(0, ∞)` is integrable. -/
theorem integrable_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x)
    (h : IntegrableOn f (Set.Ioi 0)) : Integrable f := by
  have h1 : IntegrableOn f (Set.Iio 0) := by
    have h' : IntegrableOn f (Set.Ioi (-(0:ℝ))) := by rwa [neg_zero]
    have := h'.comp_neg_Iio
    simpa only [hf] using this
  have h2 : IntegrableOn f (Set.Iic 0) := (integrableOn_Iic_iff_integrableOn_Iio (by simp)).mpr h1
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h

theorem integrable_wB (n : ℕ) : Integrable (wB n) := by
  refine integrable_of_even (wB_neg n) ?_
  set c : ℝ := 2 ^ n * n.factorial * Real.exp 1 with hc
  have hc0 : 0 ≤ c := by positivity
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hi : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine (hi.const_mul c).mono' (measurable_wB n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (wB_nonneg n x)]
    have h1 := one_add_pow_le_exp n (abs_nonneg (Real.log x))
    rw [abs_of_nonpos hlog] at h1
    have h2 : Real.exp (-Real.log x / 2) = x ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    unfold wB
    rw [abs_of_nonpos hlog]
    have h3 : (1 : ℝ) ≤ (1 + |x|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg x])
    calc (1 + -Real.log x) ^ n / (1 + |x|) ^ 2 ≤ (1 + -Real.log x) ^ n :=
          div_le_self (by have : 0 ≤ -Real.log x := by linarith
                          positivity) h3
      _ ≤ c * Real.exp (-Real.log x / 2) := h1
      _ = c * x ^ (-(1 / 2 : ℝ)) := by rw [h2]
  · have hi : IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine (hi.const_mul c).mono' (measurable_wB n).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 < x := hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (wB_nonneg n x)]
    have h1 := one_add_pow_le_exp n (abs_nonneg (Real.log x))
    rw [abs_of_nonneg hlog] at h1
    unfold wB
    rw [abs_of_nonneg hlog, abs_of_pos hx0]
    have h2 : Real.exp (Real.log x / 2) / x ^ 2 = x ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hx0]
      have : x ^ 2 = Real.exp (2 * Real.log x) := by
        rw [show (2:ℝ) * Real.log x = Real.log x + Real.log x by ring, Real.exp_add,
          Real.exp_log hx0]; ring
      rw [this, ← Real.exp_sub]; congr 1; ring
    have h3 : x ^ 2 ≤ (1 + x) ^ 2 := by gcongr; linarith
    calc (1 + Real.log x) ^ n / (1 + x) ^ 2 ≤ (1 + Real.log x) ^ n / x ^ 2 := by
          gcongr
      _ ≤ c * Real.exp (Real.log x / 2) / x ^ 2 := by gcongr
      _ = c * x ^ (-(3 / 2 : ℝ)) := by rw [mul_div_assoc, h2]

/-- Stirling: `|gammaR(Tr) - log T| ≤ C₁ (1 + |log r|)` for `T ≥ 3`, `r ≠ 0`. -/
theorem gamma_close : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ T : ℝ, 3 ≤ T → ∀ r : ℝ, r ≠ 0 →
    ‖gammaR (T * r) - (Real.log T : ℂ)‖ ≤ C₁ * (1 + |Real.log r|) := by
  obtain ⟨A, hA⟩ := Zeta23.StirlingVert.mu_stirling
  obtain ⟨M, hM0, hM⟩ := RS31.GammaAux.exists_bound_Icc (f := Zeta23.mu)
    Zeta23.mu_smooth.continuous
  have hπ := Real.pi_pos
  have hl2π : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
  set K : ℝ := 2 * Real.pi * |A| + Real.log (2 * Real.pi) + 2 * Real.pi * M with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K + 1, by linarith, fun T hT r hr => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set t := T * r with ht
  have htabs : |t| = T * |r| := by rw [ht, abs_mul, abs_of_pos hT0]
  have hlogt : Real.log |t| = Real.log T + Real.log r := by
    rw [Real.log_abs, ht, Real.log_mul hT0.ne' hr]
  rw [RS31.gammaR_eq_mu, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  suffices h : |2 * Real.pi * Zeta23.mu t - Real.log T| ≤ K + |Real.log r| by
    have : 0 ≤ |Real.log r| := abs_nonneg _
    nlinarith
  rcases le_or_gt |t| 1 with h1 | h1
  · have hmu := hM t h1
    have hle : Real.log T ≤ |Real.log r| := by
      have h0 : Real.log |t| ≤ 0 := Real.log_nonpos (abs_nonneg _) h1
      rw [hlogt] at h0
      have := neg_abs_le (Real.log r)
      linarith
    have h2 : |2 * Real.pi * Zeta23.mu t| ≤ 2 * Real.pi * M := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hmu (by positivity)
    calc |2 * Real.pi * Zeta23.mu t - Real.log T|
        ≤ |2 * Real.pi * Zeta23.mu t| + |Real.log T| := abs_sub _ _
      _ ≤ 2 * Real.pi * M + |Real.log r| := by rw [abs_of_nonneg hlogT]; linarith
      _ ≤ K + |Real.log r| := by rw [hK]; nlinarith [abs_nonneg A]
  · have hAt := hA t h1.le
    have ht0 : 0 < |t| := by linarith
    have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have hAt' : A / t ^ 2 ≤ |A| := by
      calc A / t ^ 2 ≤ |A| / t ^ 2 := div_le_div_of_nonneg_right (le_abs_self A) (by positivity)
        _ ≤ |A| := div_le_self (abs_nonneg A) hsq
    have hdiv : Real.log (|t| / (2 * Real.pi)) = Real.log T + Real.log r - Real.log (2 * Real.pi) := by
      rw [Real.log_div ht0.ne' (by positivity), hlogt]
    rw [hdiv] at hAt
    have h2 : |2 * Real.pi * Zeta23.mu t - (Real.log T + Real.log r - Real.log (2 * Real.pi))|
        ≤ 2 * Real.pi * |A| := by
      have : 2 * Real.pi * Zeta23.mu t - (Real.log T + Real.log r - Real.log (2 * Real.pi)) =
          (2 * Real.pi) * (Zeta23.mu t - 1 / (2 * Real.pi) *
            (Real.log T + Real.log r - Real.log (2 * Real.pi))) := by
        field_simp
      rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left (hAt.trans hAt') (by positivity)
    have h3 := abs_sub_abs_le_abs_sub (2 * Real.pi * Zeta23.mu t - Real.log T)
      (Real.log r - Real.log (2 * Real.pi))
    have h4 : |Real.log r - Real.log (2 * Real.pi)| ≤ |Real.log r| + Real.log (2 * Real.pi) := by
      have := abs_sub (Real.log r) (Real.log (2 * Real.pi))
      rwa [abs_of_pos hl2π] at this
    have h5 : 2 * Real.pi * Zeta23.mu t - Real.log T - (Real.log r - Real.log (2 * Real.pi)) =
        2 * Real.pi * Zeta23.mu t - (Real.log T + Real.log r - Real.log (2 * Real.pi)) := by ring
    rw [h5] at h3
    rw [hK]
    nlinarith

/-- `‖a^{m+1} - b^{m+1}‖ ≤ (m+1) δ R^m`. -/
theorem norm_pow_succ_sub_le {a b : ℂ} {δ R : ℝ} (hab : ‖a - b‖ ≤ δ) (ha : ‖a‖ ≤ R)
    (hb : ‖b‖ ≤ R) (m : ℕ) : ‖a ^ (m + 1) - b ^ (m + 1)‖ ≤ (m + 1) * δ * R ^ m := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hab
  induction m with
  | zero => simpa using hab
  | succ m ih =>
    have he : a ^ (m + 1 + 1) - b ^ (m + 1 + 1) = a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1) := by
      ring
    rw [he]
    calc ‖a * (a ^ (m + 1) - b ^ (m + 1)) + (a - b) * b ^ (m + 1)‖
        ≤ ‖a‖ * ‖a ^ (m + 1) - b ^ (m + 1)‖ + ‖a - b‖ * ‖b‖ ^ (m + 1) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ R * ((m + 1) * δ * R ^ m) + δ * R ^ (m + 1) := by
          gcongr
      _ = ((m + 1 : ℕ) + 1 : ℝ) * δ * R ^ (m + 1) := by push_cast; ring

/-- `|gammaR(Tr)^k - (log T)^k| ≤ K (log T)^{k-1} (1 + |log r|)^n` for `k ≤ n`. -/
theorem gamma_pow_close (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 3 ≤ T → ∀ r : ℝ, r ≠ 0 →
    ∀ k : ℕ, k ≤ n → ‖gammaR (T * r) ^ k - (Real.log T : ℂ) ^ k‖ ≤
      K * (Real.log T ^ k / Real.log T) * (1 + |Real.log r|) ^ n := by
  obtain ⟨C₁, hC₁, hC⟩ := gamma_close
  refine ⟨n * C₁ * (2 * C₁) ^ n, by positivity, fun T hT r hr k hk => ?_⟩
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set L := Real.log T with hL
  set w := 1 + |Real.log r| with hw
  have hw1 : 1 ≤ w := by rw [hw]; linarith [abs_nonneg (Real.log r)]
  rcases k with _ | m
  · simp only [pow_zero, sub_self, norm_zero]
    have : 0 ≤ L := by linarith
    positivity
  · have hab := hC T hT r hr
    have hb : ‖(L : ℂ)‖ = L := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have h1 : 1 ≤ C₁ * w := one_le_mul_of_one_le_of_one_le hC₁ hw1
    have hbR : ‖(L : ℂ)‖ ≤ 2 * C₁ * L * w := by
      rw [hb]; nlinarith
    have haR : ‖gammaR (T * r)‖ ≤ 2 * C₁ * L * w := by
      have := norm_le_norm_add_norm_sub' (gammaR (T * r)) (L : ℂ)
      rw [hb] at this
      nlinarith
    have hmain := norm_pow_succ_sub_le hab haR hbR m
    have hm : m + 1 ≤ n := hk
    have hLm : L ^ (m + 1) / L = L ^ m := by
      rw [pow_succ, mul_div_assoc, div_self (by linarith), mul_one]
    rw [hLm]
    refine hmain.trans ?_
    have h2C : 1 ≤ 2 * C₁ := by linarith
    have hm' : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
    have hp1 : (2 * C₁) ^ m ≤ (2 * C₁) ^ n := pow_le_pow_right₀ h2C (by omega)
    have hp2 : w ^ (m + 1) ≤ w ^ n := pow_le_pow_right₀ hw1 hm
    have hL0 : 0 ≤ L := by linarith
    calc ((m : ℝ) + 1) * (C₁ * w) * (2 * C₁ * L * w) ^ m
        = ((m + 1 : ℕ) : ℝ) * C₁ * (2 * C₁) ^ m * L ^ m * w ^ (m + 1) := by
          push_cast; rw [mul_pow, mul_pow, pow_succ]; ring
      _ ≤ (n : ℝ) * C₁ * (2 * C₁) ^ n * L ^ m * w ^ n := by gcongr

/-- `‖∫ (f - c)‖ ≤ ‖∫ f - c‖` on `ℝ` (if `c ≠ 0`, `f - c` is not integrable). -/
theorem norm_integral_sub_const_le {f : ℝ → ℂ} (hf : Integrable f) (c : ℂ) :
    ‖∫ x, (f x - c)‖ ≤ ‖(∫ x, f x) - c‖ := by
  by_cases hc : c = 0
  · simp [hc]
  · have hni : ¬ Integrable (fun x => f x - c) := by
      intro h
      have h1 : Integrable (fun _ : ℝ => c) := by
        refine (hf.sub h).congr (ae_of_all _ fun x => ?_)
        simp
      have h2 := (integrable_const_iff_isFiniteMeasure hc).mp h1
      have h3 := measure_lt_top (volume : Measure ℝ) Set.univ
      rw [Real.volume_univ] at h3
      exact lt_irrefl _ h3
    rw [integral_undef hni, norm_zero]
    exact norm_nonneg _

/-- `|∏ h_j(r)| ≤ D (1 + |r|)⁻²`. -/
theorem prod_hOf_bound {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r : ℝ, ‖∏ j, hOf (g j) r‖ ≤ D / (1 + |r|) ^ 2 := by
  choose C hC0 hC using fun j => RS31.norm_iteratedDeriv_hOf_le (hg j).1 (hg j).2 0
  simp only [iteratedDeriv_zero] at hC
  refine ⟨∏ j, C j, Finset.prod_nonneg fun j _ => hC0 j, fun r => ?_⟩
  have hpos : (0 : ℝ) < (1 + |r|) ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ (1 + |r|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg r])
  rw [norm_prod]
  calc ∏ j, ‖hOf (g j) r‖ ≤ ∏ j : Fin n, C j / (1 + |r|) ^ 2 :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hC j r)
    _ = (∏ j, C j) / ((1 + |r|) ^ 2) ^ n := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (∏ j, C j) / (1 + |r|) ^ 2 :=
        div_le_div_of_nonneg_left (Finset.prod_nonneg fun j _ => hC0 j) hpos
          (le_self_pow₀ h1 hn.ne')

/-- (3.48) with the subtraction outside the integral:
`‖∫ ∏ h_j(r) gammaR(Tr)^k dr - (log T)^k k(𝐡)‖ ≤ C (log T)^{k-1}`. -/
theorem gamma_power_integral' {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ k : ℕ, k ≤ n →
      Integrable (fun r : ℝ => (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) ∧
      ‖(∫ r : ℝ, (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) - (Real.log T : ℂ) ^ k * kOf g‖ ≤
        C * Real.log T ^ k / Real.log T := by
  obtain ⟨D, hD0, hD⟩ := prod_hOf_bound hn hg
  obtain ⟨K, hK0, hK⟩ := gamma_pow_close n
  refine ⟨K * D * ∫ r, wB n r, 3, fun T hT k hk => ?_⟩
  set L := Real.log T with hL
  set P : ℝ → ℂ := fun r => ∏ j, hOf (g j) r with hP
  have hPc : Continuous P :=
    continuous_finsetProd _ fun j _ => (RS31.contDiff_hOf (hg j).1 (hg j).2).continuous
  have hγc : Continuous fun r : ℝ => gammaR (T * r) :=
    RS31.contDiff_gammaR.continuous.comp (continuous_const.mul continuous_id)
  have hPint : Integrable P := by
    refine ((integrable_wB n).const_mul D).mono' hPc.aestronglyMeasurable (ae_of_all _ fun r => ?_)
    refine (hD r).trans ?_
    unfold wB
    have h1 : (1 : ℝ) ≤ (1 + |Real.log r|) ^ n := one_le_pow₀ (by linarith [abs_nonneg (Real.log r)])
    rw [mul_div_assoc']
    gcongr
    nlinarith
  set E : ℝ → ℂ := fun r => P r * (gammaR (T * r) ^ k - (L : ℂ) ^ k) with hE
  have hEbound : ∀ᵐ r ∂volume, ‖E r‖ ≤ (K * D * (L ^ k / L)) * wB n r := by
    filter_upwards [Measure.ae_ne volume 0] with r hr
    rw [hE, norm_mul]
    have h1 := hK T hT r hr k hk
    have h2 := hD r
    calc ‖P r‖ * ‖gammaR (T * r) ^ k - (L : ℂ) ^ k‖
        ≤ (D / (1 + |r|) ^ 2) * (K * (L ^ k / L) * (1 + |Real.log r|) ^ n) := by
          gcongr
      _ = (K * D * (L ^ k / L)) * wB n r := by unfold wB; ring
  have hEint : Integrable E :=
    ((integrable_wB n).const_mul _).mono'
      (hPc.mul ((hγc.pow k).sub continuous_const)).aestronglyMeasurable hEbound
  have hsplit : (fun r : ℝ => (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) =
      fun r => E r + (L : ℂ) ^ k * P r := by
    funext r; simp only [hE, hP]; ring
  have hkOf : kOf g = ∫ r, P r := rfl
  have hint : Integrable (fun r : ℝ => (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) := by
    rw [hsplit]; exact hEint.add (hPint.const_mul _)
  refine ⟨hint, ?_⟩
  rw [hsplit, integral_add hEint (hPint.const_mul _), integral_const_mul, hkOf,
    add_sub_cancel_right]
  calc ‖∫ r, E r‖ ≤ ∫ r, (K * D * (L ^ k / L)) * wB n r :=
        norm_integral_le_of_norm_le ((integrable_wB n).const_mul _) hEbound
    _ = (K * D * (L ^ k / L)) * ∫ r, wB n r := integral_const_mul _ _
    _ = K * D * (∫ r, wB n r) * L ^ k / L := by ring

end TwistedCorrelations.Proof.RS36.AsympAux

namespace TwistedCorrelations.Proof.RS36

/-- (3.48): `∫ ∏ h_j(r) gammaR(Tr)^k dr = (log T)^k k(𝐡) + O((log T)^{k-1})`, for `k ≤ n`. -/
theorem gamma_power_integral {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ k : ℕ, k ≤ n →
      Integrable (fun r : ℝ => (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) ∧
      ‖(∫ r : ℝ, (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) - (Real.log T : ℂ) ^ k * kOf g‖ ≤
        C * Real.log T ^ k / Real.log T :=
  AsympAux.gamma_power_integral' hn hg

end TwistedCorrelations.Proof.RS36
