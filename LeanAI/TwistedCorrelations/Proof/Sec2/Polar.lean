/-
  Section 2 of the paper: Lemma 2.2, the polar terms.
-/
import LeanAI.TwistedCorrelations.Proof.ExplicitFormula
import Zeta23.Chebyshev

open scoped ContDiff BigOperators ENNReal
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Polar

/-! ### Measurability of the terms of the explicit formula -/

theorem measurable_Gammaℝ : Measurable Complex.Gammaℝ := by
  have h : Measurable fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹ :=
    Complex.differentiable_Gammaℝ_inv.continuous.measurable.inv
  simpa only [inv_inv] using h

theorem measurable_gammaR : Measurable gammaR := by
  have hL : Measurable (logDeriv Complex.Gammaℝ) :=
    (measurable_deriv Complex.Gammaℝ).div measurable_Gammaℝ
  have h1 : Measurable fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I := by fun_prop
  have h2 : Measurable fun t : ℝ => (1 / 2 : ℂ) - (t : ℂ) * Complex.I := by fun_prop
  exact (hL.comp h1).add (hL.comp h2)

theorem measurable_hOf {g : ℝ → ℂ} (hg : Continuous g) : Measurable fun r : ℝ => hOf g r := by
  have h : StronglyMeasurable fun p : ℝ × ℝ =>
      g p.2 * Complex.exp (Complex.I * (p.1 : ℂ) * (p.2 : ℂ)) := by
    apply Continuous.stronglyMeasurable
    fun_prop
  exact (h.integral_prod_right' (ν := volume)).measurable

theorem measurable_gT {g : ℝ → ℂ} (hg : Continuous g) (T : ℝ) : Measurable (gT T g) := by
  have hh := measurable_hOf hg
  have h : StronglyMeasurable fun p : ℝ × ℝ =>
      hOf g (p.2 : ℂ) * gammaR (T * p.2) * Complex.exp (-(Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) := by
    apply Measurable.stronglyMeasurable
    refine ((hh.comp measurable_snd).mul
      (measurable_gammaR.comp (measurable_const.mul measurable_snd))).mul ?_
    exact Continuous.measurable (by fun_prop)
  exact (h.integral_prod_right' (ν := volume)).measurable.const_mul _

theorem measurable_tsum_nat {G : ℕ → ℝ → ℂ} (hG : ∀ m, Measurable (G m))
    (hs : ∀ x, Summable fun m => G m x) : Measurable fun x => ∑' m, G m x := by
  refine measurable_of_tendsto_metrizable (f := fun N x => ∑ m ∈ Finset.range N, G m x)
    (fun N => Finset.measurable_sum _ fun m _ => hG m) ?_
  exact tendsto_pi_nhds.2 fun x => (hs x).hasSum.tendsto_sum_nat

theorem measurable_Splus {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 0 < T) : Measurable (Splus T g) := by
  unfold Splus
  refine (measurable_tsum_nat (fun m => Continuous.measurable (by fun_prop)) fun ξ => ?_).neg
  have hG : HasCompactSupport fun x : ℝ => g (ξ * T * Real.log T + x) :=
    hgc.comp_homeomorph (Homeomorph.addLeft (ξ * T * Real.log T))
  simpa using summable_vM_comp hG hT

theorem measurable_Sminus {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 0 < T) : Measurable (Sminus T g) := by
  unfold Sminus
  refine (measurable_tsum_nat (fun m => Continuous.measurable (by fun_prop)) fun ξ => ?_).neg
  have hG : HasCompactSupport fun x : ℝ => g (ξ * T * Real.log T - x) :=
    hgc.comp_homeomorph ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (ξ * T * Real.log T)))
  have := summable_vM_comp hG hT
  simpa [sub_eq_add_neg] using this

theorem measurable_Pol (T : ℝ) (g : ℝ → ℂ) : Measurable (Pol T g) := by
  unfold Pol
  fun_prop

/-- The non-polar part `T (g_T(ξ T log T) + S⁺(ξ) + S⁻(ξ))` of the explicit formula. -/
def aF (T : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  T * (gT T g (x * T * Real.log T) + Splus T g x + Sminus T g x)

theorem measurable_aF {g : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 0 < T) : Measurable (aF T g) := by
  unfold aF
  refine measurable_const.mul (((measurable_gT hg T).comp ?_).add
    (measurable_Splus hg hgc hT) |>.add (measurable_Sminus hg hgc hT))
  fun_prop

theorem zsum_eq {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) {T : ℝ}
    (hT : 1 < T) (x : ℝ) : Zsum T g x = aF T g x + Pol T g x := by
  rw [(explicitFormula hg hgc hT x).2, EF, aF]
  ring

/-! ### Integrals over the hyperplane `Σ ξ = -L` -/

/-- `(a, b) ↦ (-L - a - Σ b, b)`, an involution. -/
def reflE (L : ℝ) (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × (Fin m → ℝ)) where
  toFun p := (-L - p.1 - ∑ i, p.2 i, p.2)
  invFun p := (-L - p.1 - ∑ i, p.2 i, p.2)
  left_inv p := by ext <;> simp; ring
  right_inv p := by ext <;> simp; ring
  measurable_toFun := by
    change Measurable fun p : ℝ × (Fin m → ℝ) => (-L - p.1 - ∑ i, p.2 i, p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun p : ℝ × (Fin m → ℝ) => (-L - p.1 - ∑ i, p.2 i, p.2)
    fun_prop

theorem reflE_apply (L : ℝ) {m : ℕ} (p : ℝ × (Fin m → ℝ)) :
    reflE L m p = (-L - p.1 - ∑ i, p.2 i, p.2) := rfl

theorem measurePreserving_reflE (L : ℝ) (m : ℕ) : MeasurePreserving (reflE L m) := by
  show MeasurePreserving (reflE L m) (volume.prod volume) (volume.prod volume)
  have h := MeasurePreserving.skew_product (μa := (volume : Measure (Fin m → ℝ)))
    (μb := (volume : Measure (Fin m → ℝ))) (μc := (volume : Measure ℝ))
    (μd := (volume : Measure ℝ)) (f := id) (MeasurePreserving.id _)
    (g := fun u a => (-L - ∑ i, u i) - a) (by fun_prop)
    (Filter.Eventually.of_forall fun u => (Measure.measurePreserving_sub_left volume _).map_eq)
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
    (ν := (volume : Measure ℝ))).comp (h.comp Measure.measurePreserving_swap)
  convert hs using 1
  funext p
  simp only [reflE_apply, Function.comp_apply, Prod.swap_prod_mk, id_eq, Prod.fst_swap,
    Prod.snd_swap, Prod.mk.injEq, and_true]
  ring

/-- The hyperplane integral (as a lower Lebesgue integral) may eliminate any coordinate `j`
instead of the first one. -/
theorem lintegral_cons_eq_insertNth {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ≥0∞) (L : ℝ)
    (j : Fin (m + 1)) :
    ∫⁻ u : Fin m → ℝ, F (Fin.cons (-L - ∑ i, u i) u) =
      ∫⁻ u : Fin m → ℝ, F (j.insertNth (-L - ∑ i, u i) u) := by
  induction j using Fin.cases with
  | zero => simp only [Fin.insertNth_zero']
  | succ k =>
    cases m with
    | zero => exact k.elim0
    | succ m =>
      have e₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
      have e₀ := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have hR := measurePreserving_reflE L m
      rw [← e₁.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _),
        ← e₀.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      rw [← hR.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      refine lintegral_congr fun p => ?_
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        reflE_apply, Fin.sum_insertNth, Fin.insertNth_zero', Fin.sum_cons]
      have h1 : -L - (-L - p.1 - ∑ i, p.2 i + ∑ i, p.2 i) = p.1 := by ring
      have h2 : -L - (p.1 + ∑ i, p.2 i) = -L - p.1 - ∑ i, p.2 i := by ring
      rw [h1, h2]
      change F (Fin.cons p.1 (k.insertNth (-L - p.1 - ∑ i, p.2 i) p.2)) =
        F (k.succ.insertNth (-L - p.1 - ∑ i, p.2 i) ((0 : Fin (m + 1)).insertNth p.1 p.2))
      rw [Fin.insertNth_zero', Fin.insertNth_succ_cons]

/-- Tonelli for a product of functions of one variable each. -/
theorem lintegral_fin_prod : ∀ {m : ℕ} (f : Fin m → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    ∫⁻ x : Fin m → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ y, f i y
  | 0, f, _ => by simp [volume_pi]
  | m + 1, f, hf => by
    rw [← ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm).lintegral_comp_emb
      (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.prod_univ_succ, Fin.insertNth_zero', Fin.cons_zero, Fin.cons_succ]
    rw [show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
      lintegral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ => ∏ i, f i.succ (y i))
        (hf 0).aemeasurable
        (Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
      lintegral_fin_prod (fun i => f i.succ) fun i => hf i.succ]

theorem prod_erase_eq_succAbove {M : Type*} [CommMonoid M] {m : ℕ} (f : Fin (m + 1) → M)
    (p : Fin (m + 1)) : ∏ j ∈ Finset.univ.erase p, f j = ∏ i : Fin m, f (p.succAbove i) := by
  rw [Fin.univ_succAbove m p, Finset.erase_cons, Finset.prod_map]
  rfl

/-- The parametrisation `u ↦ (-L - Σ u, u)` of the hyperplane `Σ ξ = -L` used by `intDelta`. -/
def Φ (L : ℝ) {m : ℕ} (u : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (-L - ∑ i, u i) u

theorem continuous_Φ (L : ℝ) (m : ℕ) : Continuous (Φ L (m := m)) :=
  Continuous.finCons (by fun_prop) continuous_id

/-- **Separation of variables on the hyperplane** `ξ₀ = -L - Σ_{i ≥ 1} ξᵢ`: a product of
functions of the coordinates `ξ_j`, `j ≠ p`, integrates to the product of the integrals. -/
theorem lintegral_hyperplane {m : ℕ} (L : ℝ) (p : Fin (m + 1)) (G : Fin (m + 1) → ℝ → ℝ≥0∞)
    (hG : ∀ j, Measurable (G j)) :
    ∫⁻ u : Fin m → ℝ, ∏ j ∈ Finset.univ.erase p, G j (Φ L u j) =
      ∏ j ∈ Finset.univ.erase p, ∫⁻ x, G j x := by
  unfold Φ
  rw [lintegral_cons_eq_insertNth (fun ξ => ∏ j ∈ Finset.univ.erase p, G j (ξ j)) L p]
  simp only [prod_erase_eq_succAbove, Fin.insertNth_apply_succAbove]
  exact lintegral_fin_prod (fun i => G (p.succAbove i)) fun i => hG _

/-! ### Expanding the product -/

theorem norm_prod_add_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a P : ι → ℂ) :
    ‖∏ i ∈ s, (a i + P i) - ∏ i ∈ s, a i‖ ≤
      ∑ p ∈ s, ‖P p‖ * ∏ i ∈ s.erase p, (‖a i‖ + ‖P i‖) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, Finset.erase_insert hk]
    have e : ∀ p ∈ s, ‖P p‖ * ∏ i ∈ (insert k s).erase p, (‖a i‖ + ‖P i‖) =
        (‖a k‖ + ‖P k‖) * (‖P p‖ * ∏ i ∈ s.erase p, (‖a i‖ + ‖P i‖)) := by
      intro p hp
      rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hp hk).symm,
        Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hB : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, (‖a i‖ + ‖P i‖) := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => le_add_of_nonneg_right (norm_nonneg _))
    calc ‖(a k + P k) * ∏ i ∈ s, (a i + P i) - a k * ∏ i ∈ s, a i‖
        = ‖(a k + P k) * (∏ i ∈ s, (a i + P i) - ∏ i ∈ s, a i) + P k * ∏ i ∈ s, a i‖ := by
          congr 1; ring
      _ ≤ (‖a k‖ + ‖P k‖) * ‖∏ i ∈ s, (a i + P i) - ∏ i ∈ s, a i‖ +
          ‖P k‖ * ‖∏ i ∈ s, a i‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
          · rw [norm_mul]
      _ ≤ (‖a k‖ + ‖P k‖) * ∑ p ∈ s, ‖P p‖ * ∏ i ∈ s.erase p, (‖a i‖ + ‖P i‖) +
          ‖P k‖ * ∏ i ∈ s, (‖a i‖ + ‖P i‖) := by
          gcongr
      _ = _ := by ring

/-! ### The pointwise bound for the polar terms -/

/-- On the support of `ψ`, `|ψ(ξ)| |∏ (a_j + P_j) - ∏ a_j| ≤ Σ_p M C_P T^{σ/2} ∏_{j ≠ p} h_j(ξ_j)`
with `h_j(x) = 1(|x| ≤ 2) T^{-|x|/2} (|a_j(x)| + |P_j(x)|)`: the polar factor `P_p` is bounded by
`C_P T^{|ξ_p|/2} ≤ C_P T^{σ/2} ∏_{j ≠ p} T^{-|ξ_j|/2}`. -/
theorem pointwise_bound {m : ℕ} {ψ : (Fin (m + 1) → ℝ) → ℂ} {M σ T Cp : ℝ} (hT1 : 1 ≤ T)
    (hσ2 : σ ≤ 2) (hCp : 0 ≤ Cp) (hM : ∀ ξ, ‖ψ ξ‖ ≤ M) (hsupp : SuppIn σ ψ)
    (a P : Fin (m + 1) → ℝ → ℂ) (hP : ∀ j x, ‖P j x‖ ≤ Cp * T ^ (|x| / 2))
    (ξ : Fin (m + 1) → ℝ) :
    ‖ψ ξ * (∏ j, (a j (ξ j) + P j (ξ j)) - ∏ j, a j (ξ j))‖ ≤
      ∑ p, M * Cp * T ^ (σ / 2) * ∏ j ∈ Finset.univ.erase p,
        (if |ξ j| ≤ 2 then T ^ (-(|ξ j| / 2)) * (‖a j (ξ j)‖ + ‖P j (ξ j)‖) else 0) := by
  have hT0 : 0 < T := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ξ)
  have hfac0 : ∀ j, 0 ≤ (if |ξ j| ≤ 2 then T ^ (-(|ξ j| / 2)) * (‖a j (ξ j)‖ + ‖P j (ξ j)‖)
      else 0) := fun j => by
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hT0.le _) (by positivity)
    · exact le_rfl
  by_cases h0 : ψ ξ = 0
  · rw [h0, zero_mul, norm_zero]
    exact Finset.sum_nonneg fun p _ =>
      mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hfac0 j)
  have hs := hsupp ξ h0
  have hξ2 : ∀ j, |ξ j| ≤ 2 := fun j =>
    (Finset.single_le_sum (fun i _ => abs_nonneg (ξ i)) (Finset.mem_univ j)).trans
      (hs.trans hσ2)
  rw [norm_mul]
  calc ‖ψ ξ‖ * ‖∏ j, (a j (ξ j) + P j (ξ j)) - ∏ j, a j (ξ j)‖
      ≤ M * ∑ p, ‖P p (ξ p)‖ * ∏ j ∈ Finset.univ.erase p, (‖a j (ξ j)‖ + ‖P j (ξ j)‖) :=
        mul_le_mul (hM ξ) (norm_prod_add_sub_prod_le _ (fun j => a j (ξ j)) fun j => P j (ξ j))
          (norm_nonneg _) hM0
    _ = ∑ p, M * (‖P p (ξ p)‖ * ∏ j ∈ Finset.univ.erase p, (‖a j (ξ j)‖ + ‖P j (ξ j)‖)) :=
        Finset.mul_sum _ _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [Finset.prod_congr rfl fun j _ => ite_eq_left (hξ2 j), Finset.prod_mul_distrib]
      have hY : T ^ (|ξ p| / 2) ≤
          T ^ (σ / 2) * ∏ j ∈ Finset.univ.erase p, T ^ (-(|ξ j| / 2)) := by
        rw [← Real.rpow_sum_of_pos hT0, ← Real.rpow_add hT0]
        refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
        have := Finset.add_sum_erase Finset.univ (fun j => |ξ j|) (Finset.mem_univ p)
        rw [Finset.sum_neg_distrib, ← Finset.sum_div]
        linarith
      set X := ∏ j ∈ Finset.univ.erase p, (‖a j (ξ j)‖ + ‖P j (ξ j)‖)
      set Y := ∏ j ∈ Finset.univ.erase p, T ^ (-(|ξ j| / 2))
      have hX : 0 ≤ X := Finset.prod_nonneg fun j _ => by positivity
      calc M * (‖P p (ξ p)‖ * X) ≤ M * (Cp * T ^ (|ξ p| / 2) * X) := by
            gcongr
            exact hP p (ξ p)
        _ ≤ M * (Cp * (T ^ (σ / 2) * Y) * X) := by gcongr
        _ = M * Cp * T ^ (σ / 2) * (Y * X) := by ring

/-! ### Bounds for one weight -/

section Weight

variable {g : ℝ → ℂ}

theorem exists_support_radius (hgc : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, g y ≠ 0 → |y| ≤ R := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hR (subset_tsupport g hy)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-- `|h(z)| ≤ e^{R/2} ∫ |g|` for `|z| ≤ 1/2`. -/
theorem norm_hOf_le (hg : Continuous g) (hgc : HasCompactSupport g) {R : ℝ}
    (hR : ∀ y, g y ≠ 0 → |y| ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖hOf g z‖ ≤ Real.exp (R / 2) * ∫ u, ‖g u‖ := by
  have hint : Integrable g := hg.integrable_of_hasCompactSupport hgc
  rw [← integral_const_mul]
  unfold hOf
  refine norm_integral_le_of_norm_le (hint.norm.const_mul _)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [norm_mul, mul_comm]
  by_cases hu : g u = 0
  · simp [hu]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  calc (Complex.I * z * u).re ≤ ‖Complex.I * z * u‖ := Complex.re_le_norm _
    _ = ‖z‖ * |u| := by simp
    _ ≤ (1 / 2) * R := mul_le_mul hz (hR u hu) (abs_nonneg _) (by norm_num)
    _ = R / 2 := by ring

/-- `|P(ξ)| ≪ T^{|ξ|/2}`. -/
theorem norm_Pol_le (hg : Continuous g) (hgc : HasCompactSupport g) {R : ℝ}
    (hR : ∀ y, g y ≠ 0 → |y| ≤ R) {T : ℝ} (hT : 1 ≤ T) (x : ℝ) :
    ‖Pol T g x‖ ≤ 2 * (Real.exp (R / 2) * ∫ u, ‖g u‖) * T ^ (|x| / 2) := by
  have hT0 : 0 < T := by linarith
  set C := Real.exp (R / 2) * ∫ u, ‖g u‖
  have hz : ∀ z : ℂ, ‖z‖ = 1 / (2 * T) → ‖z‖ ≤ 1 / 2 := by
    intro z hz
    rw [hz]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hz1 : ‖-Complex.I / (2 * T)‖ = 1 / (2 * T) := by
    rw [norm_div, norm_neg, Complex.norm_I,
      show (2 * (T : ℂ)) = ((2 * T : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hz2 : ‖Complex.I / (2 * T)‖ = 1 / (2 * T) := by
    rw [norm_div, Complex.norm_I, show (2 * (T : ℂ)) = ((2 * T : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 : T ^ (-x / 2) ≤ T ^ (|x| / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith [neg_abs_le x])
  have h2 : T ^ (x / 2) ≤ T ^ (|x| / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith [le_abs_self x])
  have hC1 := norm_hOf_le hg hgc hR (hz _ hz1)
  have hC2 := norm_hOf_le hg hgc hR (hz _ hz2)
  unfold Pol
  calc _ ≤ ‖hOf g (-Complex.I / (2 * T))‖ * T ^ (-x / 2) +
        ‖hOf g (Complex.I / (2 * T))‖ * T ^ (x / 2) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hT0.le _)]
    _ ≤ C * T ^ (|x| / 2) + C * T ^ (|x| / 2) := by
        gcongr
    _ = 2 * C * T ^ (|x| / 2) := by ring

/-- Substitution `y = c x + b` in a lower Lebesgue integral over `ℝ`. -/
theorem lintegral_comp_affine {f : ℝ → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 < c)
    (b : ℝ) : ∫⁻ x, f (x * c + b) = ENNReal.ofReal c⁻¹ * ∫⁻ y, f y := by
  have h1 : ∫⁻ x, f (x * c + b) = ∫⁻ y, f (y + b) ∂(Measure.map (c * ·) volume) := by
    rw [lintegral_map (f := fun y => f (y + b)) (hf.comp (measurable_add_const b))
      (measurable_const_mul c)]
    simp only [mul_comm c]
  rw [h1, Real.map_volume_mul_left hc.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hc),
    lintegral_add_right_eq_self (fun y => f y) b, smul_eq_mul]

theorem one_le_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT

/-- The `Γ`-factor term: `∫ T |g_T(ξ T log T)| dξ = (1/log T) ∫ |g_T| ≪ log T`. -/
theorem lintegral_gT_le {C T : ℝ} (hT : 3 ≤ T) (hmeas : Measurable (gT T g))
    (hint : Integrable (gT T g)) (hC : ∫ x, ‖gT T g x‖ ≤ C * Real.log T ^ 2) :
    ∫⁻ x, ENNReal.ofReal (T * ‖gT T g (x * T * Real.log T)‖) ≤
      ENNReal.ofReal (C * Real.log T) := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hc : 0 < T * Real.log T := mul_pos hT0 hlog
  have e : ∀ x, ENNReal.ofReal (T * ‖gT T g (x * T * Real.log T)‖) =
      ENNReal.ofReal T * ‖gT T g (x * (T * Real.log T) + 0)‖ₑ := by
    intro x
    rw [ENNReal.ofReal_mul hT0.le, ofReal_norm, add_zero, mul_assoc]
  simp_rw [e]
  have hm2 : Measurable fun x : ℝ => ‖gT T g (x * (T * Real.log T) + 0)‖ₑ :=
    (hmeas.comp (by fun_prop)).enorm
  rw [lintegral_const_mul _ hm2,
    lintegral_comp_affine (f := fun y => ‖gT T g y‖ₑ) hmeas.enorm hc,
    ← ofReal_integral_norm_eq_lintegral_enorm hint, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le),
    ← ENNReal.ofReal_mul hT0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc T * ((T * Real.log T)⁻¹ * ∫ x, ‖gT T g x‖) = (Real.log T)⁻¹ * ∫ x, ‖gT T g x‖ := by
        field_simp
    _ ≤ (Real.log T)⁻¹ * (C * Real.log T ^ 2) := by gcongr
    _ = C * Real.log T := by field_simp

/-- Where the `m`-th term of `S^±(ξ)` is non-zero and `|ξ| ≤ 2`: `T^{-|ξ|/2} ≤ e^{R/2}/√m`
and `m ≤ T² e^R`. -/
theorem prime_term_aux {R T x : ℝ} (hR0 : 0 ≤ R) (hT : 1 < T) {m : ℕ} (hm : 1 ≤ m) {b : ℝ}
    (hb : |b| = T * Real.log m) (hx : |x| ≤ 2) (hy : |x * T * Real.log T + b| ≤ R) :
    T ^ (-(|x| / 2)) ≤ Real.exp (R / 2) / Real.sqrt m ∧ (m : ℝ) ≤ T ^ 2 * Real.exp R := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hlogm : Real.log m ≤ R + |x| * Real.log T := by
    have h1 : T * Real.log m ≤ R + |x| * T * Real.log T := by
      rw [← hb]
      calc |b| = |(x * T * Real.log T + b) - x * T * Real.log T| := by ring_nf
        _ ≤ |x * T * Real.log T + b| + |x * T * Real.log T| := abs_sub _ _
        _ ≤ R + |x| * T * Real.log T := by
          rw [abs_mul, abs_mul, abs_of_pos hT0, abs_of_pos hlogT]; linarith
    have h2 : Real.log m ≤ R / T + |x| * Real.log T := by
      rw [div_add' _ _ _ hT0.ne', le_div_iff₀ hT0]; linarith
    have h3 : R / T ≤ R := div_le_self hR0 hT.le
    linarith
  constructor
  · rw [Real.rpow_def_of_pos hT0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hm0, ← Real.exp_sub]
    exact Real.exp_le_exp.2 (by linarith)
  · have : Real.log m ≤ Real.log (T ^ 2 * Real.exp R) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
      push_cast
      nlinarith [abs_nonneg x]
    exact (Real.log_le_log_iff hm0 (by positivity)).1 this

/-- The prime sums: `∫_{|ξ| ≤ 2} T^{1-|ξ|/2} |S^±(ξ)| dξ ≪ 1`, here for the sum
`Σ_m Λ(m)/√m g(ξ T log T + b_m)` with `|b_m| = T log m`. -/
theorem lintegral_S_le (hg : Continuous g) (hgc : HasCompactSupport g) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ y, g y ≠ 0 → |y| ≤ R) {T : ℝ} (hT : 3 ≤ T) (b : ℕ → ℝ)
    (hb : ∀ m, |b m| = T * Real.log m) :
    ∫⁻ x, ENNReal.ofReal (if |x| ≤ 2 then T ^ (-(|x| / 2)) * T else 0) *
        ‖∑' m : ℕ, ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * g (x * T * Real.log T + b m)‖ₑ ≤
      ENNReal.ofReal (Real.exp (R / 2) * (∫ u, ‖g u‖) * (6 + R + Real.log 4)) := by
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog : 1 ≤ Real.log T := one_le_log_of_three_le hT
  have hc : 0 < T * Real.log T := mul_pos hT0 (by linarith)
  have hint : Integrable g := hg.integrable_of_hasCompactSupport hgc
  set N := ⌊T ^ 2 * Real.exp R⌋₊ with hN
  set G1 := ∫ u, ‖g u‖ with hG1
  have hG1 : 0 ≤ G1 := integral_nonneg fun _ => norm_nonneg _
  set w : ℕ → ℝ := fun m => if m ∈ Finset.Ioc 0 N then
    T * Real.exp (R / 2) * (vonMangoldt m / m) else 0 with hw
  have hw0 : ∀ m, 0 ≤ w m := fun m => by
    simp only [hw]
    split_ifs
    · exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    · exact le_rfl
  have key : ∀ x (m : ℕ), ENNReal.ofReal (if |x| ≤ 2 then T ^ (-(|x| / 2)) * T else 0) *
      ‖((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * g (x * T * Real.log T + b m)‖ₑ ≤
      ENNReal.ofReal (w m) * ‖g (x * (T * Real.log T) + b m)‖ₑ := by
    intro x m
    rw [← mul_assoc x, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (by split_ifs <;> positivity), ← ENNReal.ofReal_mul (hw0 m)]
    refine ENNReal.ofReal_le_ofReal ?_
    set y := x * T * Real.log T + b m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))]
    by_cases hgy : g y = 0
    · simp [hgy]
    by_cases hx : |x| ≤ 2
    swap
    · rw [ite_eq_right hx, zero_mul]
      exact mul_nonneg (hw0 m) (norm_nonneg _)
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simpa using mul_nonneg (hw0 0) (norm_nonneg (g y))
    obtain ⟨hA, hmN⟩ := prime_term_aux hR0 hT1 hm (hb m) hx (hR y hgy)
    have hmem : m ∈ Finset.Ioc 0 N := Finset.mem_Ioc.2 ⟨hm, Nat.le_floor hmN⟩
    rw [ite_eq_left hx]
    simp only [hw, ite_eq_left hmem]
    have hsq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have hsq0 : 0 < Real.sqrt m := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hΛ : 0 ≤ vonMangoldt m / Real.sqrt m * ‖g y‖ :=
      mul_nonneg (div_nonneg vonMangoldt_nonneg hsq0.le) (norm_nonneg _)
    calc T ^ (-(|x| / 2)) * T * (vonMangoldt m / Real.sqrt m * ‖g y‖)
        ≤ Real.exp (R / 2) / Real.sqrt m * T * (vonMangoldt m / Real.sqrt m * ‖g y‖) := by
          gcongr
      _ = T * Real.exp (R / 2) * (vonMangoldt m / m) * ‖g y‖ := by
          field_simp
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  have hmeas_g : Measurable fun y => ‖g y‖ₑ := hg.measurable.enorm
  calc ∫⁻ x, ENNReal.ofReal (if |x| ≤ 2 then T ^ (-(|x| / 2)) * T else 0) *
        ‖∑' m : ℕ, ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * g (x * T * Real.log T + b m)‖ₑ
      ≤ ∫⁻ x, ∑' m : ℕ, ENNReal.ofReal (w m) * ‖g (x * (T * Real.log T) + b m)‖ₑ := by
        refine lintegral_mono fun x => ?_
        calc _ ≤ ENNReal.ofReal (if |x| ≤ 2 then T ^ (-(|x| / 2)) * T else 0) *
              ∑' m : ℕ, ‖((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
                g (x * T * Real.log T + b m)‖ₑ := by
              gcongr
              exact enorm_tsum_le_tsum_enorm
          _ ≤ _ := by
              rw [← ENNReal.tsum_mul_left]
              exact ENNReal.tsum_le_tsum fun m => key x m
    _ = ∑' m : ℕ, ∫⁻ x, ENNReal.ofReal (w m) * ‖g (x * (T * Real.log T) + b m)‖ₑ :=
        lintegral_tsum fun m => ((hmeas_g.comp (by fun_prop)).const_mul _).aemeasurable
    _ = ∑' m : ℕ, ENNReal.ofReal (w m * ((T * Real.log T)⁻¹ * G1)) := by
        congr 1
        funext m
        have hmm : Measurable fun x : ℝ => ‖g (x * (T * Real.log T) + b m)‖ₑ :=
          hmeas_g.comp (by fun_prop)
        rw [lintegral_const_mul _ hmm,
          lintegral_comp_affine (f := fun y => ‖g y‖ₑ) hmeas_g hc,
          ← ofReal_integral_norm_eq_lintegral_enorm hint,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ← ENNReal.ofReal_mul (hw0 m)]
    _ = ∑ m ∈ Finset.Ioc 0 N, ENNReal.ofReal (w m * ((T * Real.log T)⁻¹ * G1)) := by
        refine tsum_eq_sum fun m hm => ?_
        rw [show w m = 0 from ite_eq_right hm, zero_mul, ENNReal.ofReal_zero]
    _ = ENNReal.ofReal (∑ m ∈ Finset.Ioc 0 N, w m * ((T * Real.log T)⁻¹ * G1)) :=
        (ENNReal.ofReal_sum_of_nonneg fun m _ => mul_nonneg (hw0 m) (by positivity)).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : ∑ m ∈ Finset.Ioc 0 N, w m * ((T * Real.log T)⁻¹ * G1) =
            Real.exp (R / 2) * G1 * (Real.log T)⁻¹ *
              ∑ m ∈ Finset.Ioc 0 N, vonMangoldt m / (m : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          simp only [hw, ite_eq_left hm]
          field_simp
        have hX : 1 ≤ T ^ 2 * Real.exp R := by
          have h1 : 1 ≤ Real.exp R := Real.one_le_exp hR0
          nlinarith
        have hM := Zeta23.Cheb.mertensFirst hX
        rw [← hN] at hM
        have hl : Real.log (T ^ 2 * Real.exp R) = 2 * Real.log T + R := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
          push_cast
          ring
        have hM' : ∑ m ∈ Finset.Ioc 0 N, vonMangoldt m / (m : ℝ) ≤
            2 * Real.log T + R + (Real.log 4 + 4) := by
          have := (abs_le.1 hM).2
          rw [hl] at this
          linarith
        have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hinv1 : (Real.log T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
        have hinv0 : 0 ≤ (Real.log T)⁻¹ := inv_nonneg.2 (by linarith)
        have hinv : (Real.log T)⁻¹ * (2 * Real.log T + R + (Real.log 4 + 4)) ≤
            6 + R + Real.log 4 := by
          have e : (Real.log T)⁻¹ * (2 * Real.log T + R + (Real.log 4 + 4)) =
              2 + (Real.log T)⁻¹ * (R + Real.log 4 + 4) := by
            field_simp
            ring
          rw [e]
          nlinarith
        rw [hsum]
        calc Real.exp (R / 2) * G1 * (Real.log T)⁻¹ *
              ∑ m ∈ Finset.Ioc 0 N, vonMangoldt m / (m : ℝ)
            ≤ Real.exp (R / 2) * G1 * (Real.log T)⁻¹ *
              (2 * Real.log T + R + (Real.log 4 + 4)) := by gcongr
          _ = Real.exp (R / 2) * G1 *
              ((Real.log T)⁻¹ * (2 * Real.log T + R + (Real.log 4 + 4))) := by ring
          _ ≤ Real.exp (R / 2) * G1 * (6 + R + Real.log 4) := by gcongr

/-- The one-variable majorant of a non-polar or a further polar factor:
`1(|ξ| ≤ 2) T^{-|ξ|/2} (|a(ξ)| + |P(ξ)|)`. -/
def hW (T : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℝ :=
  if |x| ≤ 2 then T ^ (-(|x| / 2)) * (‖aF T g x‖ + ‖Pol T g x‖) else 0

theorem hW_nonneg {T : ℝ} (hT : 0 < T) (g : ℝ → ℂ) (x : ℝ) : 0 ≤ hW T g x := by
  unfold hW
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg hT.le _) (by positivity)
  · exact le_rfl

theorem measurable_hW (hg : Continuous g) (hgc : HasCompactSupport g) {T : ℝ} (hT : 0 < T) :
    Measurable (hW T g) := by
  unfold hW
  refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ measurable_const
  exact (by fun_prop : Measurable fun x : ℝ => T ^ (-(|x| / 2))).mul
    ((measurable_aF hg hgc hT).norm.add (measurable_Pol T g).norm)

/-- **The bounds for one weight**: `|P(ξ)| ≤ C_P T^{|ξ|/2}`, and
`∫_{|ξ| ≤ 2} T^{-|ξ|/2} (|a(ξ)| + |P(ξ)|) dξ ≤ K log T`, where
`a = T (g_T(ξ T log T) + S⁺ + S⁻)`. -/
theorem weight_bounds (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ Cp K : ℝ, 0 ≤ Cp ∧ 0 ≤ K ∧ ∀ T : ℝ, 3 ≤ T →
      (∀ x, ‖Pol T g x‖ ≤ Cp * T ^ (|x| / 2)) ∧
      ∫⁻ x, ENNReal.ofReal (hW T g x) ≤ ENNReal.ofReal (K * Real.log T) := by
  have hgcont := hg.continuous
  obtain ⟨R, hR0, hR⟩ := exists_support_radius hgc
  obtain ⟨CR, hCR⟩ := RS_Lemma3_1 hg hgc
  set G1 := ∫ u, ‖g u‖ with hG1def
  have hG1 : 0 ≤ G1 := integral_nonneg fun _ => norm_nonneg _
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  set Cp := 2 * (Real.exp (R / 2) * G1) with hCp
  set KS := Real.exp (R / 2) * G1 * (6 + R + Real.log 4) with hKS
  have hCp0 : 0 ≤ Cp := by positivity
  have hKS0 : 0 ≤ KS := by positivity
  refine ⟨Cp, |CR| + 2 * KS + 4 * Cp, hCp0, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlog : 1 ≤ Real.log T := one_le_log_of_three_le hT
  obtain ⟨-, -, -, hint, hL1⟩ := hCR T (by linarith)
  have hPol := norm_Pol_le hgcont hgc hR hT1
  refine ⟨hPol, ?_⟩
  set A : ℝ → ℝ := fun x => if |x| ≤ 2 then T ^ (-(|x| / 2)) * T else 0 with hAdef
  have hA0 : ∀ x, 0 ≤ A x := fun x => by
    simp only [hAdef]
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hT0.le _) hT0.le
    · exact le_rfl
  have hAm : Measurable A :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop)
      measurable_const
  have hpt : ∀ x, ENNReal.ofReal (hW T g x) ≤
      ENNReal.ofReal (T * ‖gT T g (x * T * Real.log T)‖) +
        ENNReal.ofReal (A x) * ‖Splus T g x‖ₑ + ENNReal.ofReal (A x) * ‖Sminus T g x‖ₑ +
        Set.indicator {x : ℝ | |x| ≤ 2} (fun _ => ENNReal.ofReal Cp) x := by
    intro x
    unfold hW
    split_ifs with hx
    · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | |x| ≤ 2} from hx), ← ofReal_norm,
        ← ofReal_norm, ← ENNReal.ofReal_mul (hA0 x), ← ENNReal.ofReal_mul (hA0 x),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (hA0 x) (norm_nonneg _)),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (hA0 x) (norm_nonneg _)),
        ← ENNReal.ofReal_add (by positivity) hCp0]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hAdef, ite_eq_left hx]
      set r := T ^ (-(|x| / 2)) with hr
      have hr0 : 0 ≤ r := Real.rpow_nonneg hT0.le _
      have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith [abs_nonneg x])
      have hrP : r * ‖Pol T g x‖ ≤ Cp := by
        calc r * ‖Pol T g x‖ ≤ r * (Cp * T ^ (|x| / 2)) := by gcongr; exact hPol x
          _ = Cp * (r * T ^ (|x| / 2)) := by ring
          _ = Cp := by
            rw [hr, Real.rpow_neg hT0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hT0 _).ne',
              mul_one]
      have ha : ‖aF T g x‖ ≤ T * (‖gT T g (x * T * Real.log T)‖ + ‖Splus T g x‖ +
          ‖Sminus T g x‖) := by
        unfold aF
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT0]
        gcongr
        exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have hra : r * ‖aF T g x‖ ≤ r * (T * (‖gT T g (x * T * Real.log T)‖ + ‖Splus T g x‖ +
          ‖Sminus T g x‖)) := mul_le_mul_of_nonneg_left ha hr0
      have hgT : r * (T * ‖gT T g (x * T * Real.log T)‖) ≤ T * ‖gT T g (x * T * Real.log T)‖ :=
        mul_le_of_le_one_left (by positivity) hr1
      nlinarith
    · rw [ENNReal.ofReal_zero]
      exact zero_le
  have hf2 : Measurable fun x => ENNReal.ofReal (A x) * ‖Splus T g x‖ₑ :=
    hAm.ennreal_ofReal.mul (measurable_Splus hgcont hgc hT0).enorm
  have hf3 : Measurable fun x => ENNReal.ofReal (A x) * ‖Sminus T g x‖ₑ :=
    hAm.ennreal_ofReal.mul (measurable_Sminus hgcont hgc hT0).enorm
  have hset : MeasurableSet {x : ℝ | |x| ≤ 2} := measurableSet_le (by fun_prop) measurable_const
  have hf4 : Measurable (Set.indicator {x : ℝ | |x| ≤ 2} fun _ => ENNReal.ofReal Cp) :=
    measurable_const.indicator hset
  have i1 := lintegral_gT_le hT (measurable_gT hgcont T) hint hL1
  have i2 : ∫⁻ x, ENNReal.ofReal (A x) * ‖Splus T g x‖ₑ ≤ ENNReal.ofReal KS := by
    have e : ∀ x, ‖Splus T g x‖ₑ = ‖∑' m : ℕ, ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        g (x * T * Real.log T + T * Real.log m)‖ₑ := fun x => by
      simp only [Splus, enorm_neg]
    simp_rw [e]
    exact lintegral_S_le hgcont hgc hR0 hR hT (fun m => T * Real.log m)
      (fun m => abs_of_nonneg (mul_nonneg hT0.le (Real.log_natCast_nonneg m)))
  have i3 : ∫⁻ x, ENNReal.ofReal (A x) * ‖Sminus T g x‖ₑ ≤ ENNReal.ofReal KS := by
    have e : ∀ x, ‖Sminus T g x‖ₑ = ‖∑' m : ℕ, ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
        g (x * T * Real.log T + -(T * Real.log m))‖ₑ := fun x => by
      simp only [Sminus, enorm_neg, sub_eq_add_neg]
    simp_rw [e]
    exact lintegral_S_le hgcont hgc hR0 hR hT (fun m => -(T * Real.log m))
      (fun m => by
        rw [abs_neg]
        exact abs_of_nonneg (mul_nonneg hT0.le (Real.log_natCast_nonneg m)))
  have i4 : ∫⁻ x, Set.indicator {x : ℝ | |x| ≤ 2} (fun _ => ENNReal.ofReal Cp) x =
      ENNReal.ofReal (Cp * 4) := by
    rw [lintegral_indicator_const hset, ENNReal.ofReal_mul hCp0]
    congr 1
    have : {x : ℝ | |x| ≤ 2} = Set.Icc (-2) 2 := by
      ext x
      simp [abs_le]
    rw [this, Real.volume_Icc]
    norm_num
  calc ∫⁻ x, ENNReal.ofReal (hW T g x)
      ≤ ∫⁻ x, (ENNReal.ofReal (T * ‖gT T g (x * T * Real.log T)‖) +
        ENNReal.ofReal (A x) * ‖Splus T g x‖ₑ + ENNReal.ofReal (A x) * ‖Sminus T g x‖ₑ +
        Set.indicator {x : ℝ | |x| ≤ 2} (fun _ => ENNReal.ofReal Cp) x) := lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (T * ‖gT T g (x * T * Real.log T)‖)) +
        (∫⁻ x, ENNReal.ofReal (A x) * ‖Splus T g x‖ₑ) +
        (∫⁻ x, ENNReal.ofReal (A x) * ‖Sminus T g x‖ₑ) +
        ∫⁻ x, Set.indicator {x : ℝ | |x| ≤ 2} (fun _ => ENNReal.ofReal Cp) x := by
      rw [lintegral_add_right _ hf4, lintegral_add_right _ hf3, lintegral_add_right _ hf2]
    _ ≤ ENNReal.ofReal (|CR| * Real.log T) + ENNReal.ofReal KS + ENNReal.ofReal KS +
        ENNReal.ofReal (Cp * 4) := by
      rw [i4]
      gcongr
      exact i1.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self CR))
    _ = ENNReal.ofReal (|CR| * Real.log T + KS + KS + Cp * 4) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((|CR| + 2 * KS + 4 * Cp) * Real.log T) := by
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [abs_nonneg CR]

end Weight

end Polar

/-- **Lemma 2.2** (polar terms) [LemmaPolarTerms].

Deviation: the error is `T^{σ/2} (log T)^n` instead of `T^{σ/2}`, because of the weaker
bound for `∫ |g_T|` in `RS_Lemma3_1`. -/
theorem polarTerms {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ q, 1 ≤ q → ∀ σ, 0 < σ → σ ≤ 2 →
      ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ → SuppIn σ ψ →
        ‖Cpsi T q ψ g - Cnopol T q ψ g‖ ≤ C * (T ^ (σ / 2) * Real.log T ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  choose Cp K hCp0 hK0 hbd using fun j => Polar.weight_bounds (hg j).1 (hg j).2
  set Cp' := ∑ j, Cp j with hCp'def
  set K' := ∑ j, K j with hK'def
  have hCp' : ∀ j, Cp j ≤ Cp' := fun j =>
    Finset.single_le_sum (fun i _ => hCp0 i) (Finset.mem_univ j)
  have hK' : ∀ j, K j ≤ K' := fun j =>
    Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_univ j)
  have hCp'0 : 0 ≤ Cp' := Finset.sum_nonneg fun i _ => hCp0 i
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun i _ => hK0 i
  refine ⟨(m + 1) * M * Cp' * K' ^ m, 3, fun T hT q _ σ _ hσ2 ψ hψ hsupp => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT
  have hM : 0 ≤ M := (norm_nonneg _).trans (hψ.1 0)
  have hψc : Continuous ψ := by
    refine (LipschitzWith.of_dist_le_mul (K := M.toNNReal) fun x y => ?_).continuous
    rw [dist_eq_norm]
    exact (hψ.2 x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) dist_nonneg)
  set L := TwistedCorrelations.L T q with hLdef
  have hΦm : Measurable (Polar.Φ L (m := m)) := (Polar.continuous_Φ L m).measurable
  have hcoord : ∀ j, Measurable fun u : Fin m → ℝ => Polar.Φ L u j := fun j =>
    (measurable_pi_apply j).comp hΦm
  -- the two integrals
  have hCpsi : Cpsi T q ψ g = ∫ u : Fin m → ℝ, ψ (Polar.Φ L u) *
      ∏ j, (Polar.aF T (g j) (Polar.Φ L u j) + Pol T (g j) (Polar.Φ L u j)) := by
    show (∫ u : Fin m → ℝ, ψ (Fin.cons (-L - ∑ i, u i) u) *
      ∏ j, Zsum T (g j) ((Fin.cons (-L - ∑ i, u i) u : Fin (m + 1) → ℝ) j)) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Polar.Φ]
    congr 1
    exact Finset.prod_congr rfl fun j _ => Polar.zsum_eq (hg j).1 (hg j).2 hT1 _
  have hCnopol : Cnopol T q ψ g = ∫ u : Fin m → ℝ, ψ (Polar.Φ L u) *
      ∏ j, Polar.aF T (g j) (Polar.Φ L u j) := by
    show (T : ℂ) ^ (m + 1) * (∫ u : Fin m → ℝ, ψ (Fin.cons (-L - ∑ i, u i) u) *
      ∏ j, (gT T (g j) ((Fin.cons (-L - ∑ i, u i) u : Fin (m + 1) → ℝ) j * T * Real.log T) +
        Splus T (g j) ((Fin.cons (-L - ∑ i, u i) u : Fin (m + 1) → ℝ) j) +
        Sminus T (g j) ((Fin.cons (-L - ∑ i, u i) u : Fin (m + 1) → ℝ) j))) = _
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [Polar.Φ, Polar.aF, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  rw [hCpsi, hCnopol]
  set F1 : (Fin m → ℝ) → ℂ := fun u => ψ (Polar.Φ L u) *
      ∏ j, (Polar.aF T (g j) (Polar.Φ L u j) + Pol T (g j) (Polar.Φ L u j)) with hF1
  set G : (Fin m → ℝ) → ℂ := fun u => ψ (Polar.Φ L u) *
      ∏ j, Polar.aF T (g j) (Polar.Φ L u j) with hG
  set D : (Fin m → ℝ) → ℂ := fun u => ψ (Polar.Φ L u) *
      (∏ j, (Polar.aF T (g j) (Polar.Φ L u j) + Pol T (g j) (Polar.Φ L u j)) -
        ∏ j, Polar.aF T (g j) (Polar.Φ L u j)) with hD
  have hFGD : ∀ u, F1 u = D u + G u := fun u => by simp only [hF1, hG, hD]; ring
  -- measurability
  have hDm : Measurable D := by
    have h1 : Measurable fun u => ∏ j, (Polar.aF T (g j) (Polar.Φ L u j) +
        Pol T (g j) (Polar.Φ L u j)) :=
      Finset.measurable_prod _ fun j _ =>
        ((Polar.measurable_aF (hg j).1.continuous (hg j).2 hT0).add
          (Polar.measurable_Pol T (g j))).comp (hcoord j)
    have h2 : Measurable fun u => ∏ j, Polar.aF T (g j) (Polar.Φ L u j) :=
      Finset.measurable_prod _ fun j _ =>
        (Polar.measurable_aF (hg j).1.continuous (hg j).2 hT0).comp (hcoord j)
    exact (hψc.measurable.comp hΦm).mul (h1.sub h2)
  -- the bound for `∫ |D|`
  set c := M * Cp' * T ^ (σ / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hW0 : ∀ j x, 0 ≤ Polar.hW T (g j) x := fun j x => Polar.hW_nonneg hT0 (g j) x
  have hpt : ∀ u, ‖D u‖ₑ ≤ ∑ p, ENNReal.ofReal c *
      ∏ j ∈ Finset.univ.erase p, ENNReal.ofReal (Polar.hW T (g j) (Polar.Φ L u j)) := by
    intro u
    have h := Polar.pointwise_bound (ψ := ψ) (M := M) (σ := σ) hT1.le hσ2 hCp'0 hψ.1 hsupp
      (fun j => Polar.aF T (g j)) (fun j => Pol T (g j))
      (fun j x => ((hbd j T hT).1 x).trans
        (mul_le_mul_of_nonneg_right (hCp' j) (Real.rpow_nonneg hT0.le _))) (Polar.Φ L u)
    have h' : ‖D u‖ ≤ ∑ p, c * ∏ j ∈ Finset.univ.erase p, Polar.hW T (g j) (Polar.Φ L u j) := h
    rw [← ofReal_norm]
    clear h
    refine (ENNReal.ofReal_le_ofReal h').trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun p _ =>
      mul_nonneg hc0 (Finset.prod_nonneg fun j _ => hW0 j _)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_prod_of_nonneg fun j _ => hW0 j _]
  have hWm : ∀ j, Measurable fun x => ENNReal.ofReal (Polar.hW T (g j) x) := fun j =>
    (Polar.measurable_hW (hg j).1.continuous (hg j).2 hT0).ennreal_ofReal
  have hprodm : ∀ p : Fin (m + 1), Measurable fun u : Fin m → ℝ =>
      ∏ j ∈ Finset.univ.erase p, ENNReal.ofReal (Polar.hW T (g j) (Polar.Φ L u j)) :=
    fun p => Finset.measurable_prod _ fun j _ => (hWm j).comp (hcoord j)
  have hbound : ∫⁻ u, ‖D u‖ₑ ≤
      ENNReal.ofReal ((m + 1) * c * (K' * Real.log T) ^ m) := by
    calc ∫⁻ u, ‖D u‖ₑ ≤ ∫⁻ u, ∑ p, ENNReal.ofReal c *
          ∏ j ∈ Finset.univ.erase p, ENNReal.ofReal (Polar.hW T (g j) (Polar.Φ L u j)) :=
          lintegral_mono hpt
      _ = ∑ p : Fin (m + 1), ENNReal.ofReal c * ∫⁻ u, ∏ j ∈ Finset.univ.erase p,
            ENNReal.ofReal (Polar.hW T (g j) (Polar.Φ L u j)) := by
          rw [lintegral_finsetSum _ fun p _ => (hprodm p).const_mul _]
          exact Finset.sum_congr rfl fun p _ => lintegral_const_mul _ (hprodm p)
      _ = ∑ p : Fin (m + 1), ENNReal.ofReal c * ∏ j ∈ Finset.univ.erase p,
            ∫⁻ x, ENNReal.ofReal (Polar.hW T (g j) x) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Polar.lintegral_hyperplane L p (fun j x => ENNReal.ofReal (Polar.hW T (g j) x)) hWm]
      _ ≤ ∑ p : Fin (m + 1), ENNReal.ofReal c * ∏ j ∈ Finset.univ.erase p,
            ENNReal.ofReal (K' * Real.log T) := by
          gcongr with p _ j _
          exact (hbd j T hT).2.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact hK' j))
      _ = ENNReal.ofReal ((m + 1) * c * (K' * Real.log T) ^ m) := by
          have e : ∀ p : Fin (m + 1), ∏ j ∈ Finset.univ.erase p, ENNReal.ofReal (K' * Real.log T)
              = ENNReal.ofReal (K' * Real.log T) ^ m := fun p => by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, Nat.add_sub_cancel]
          rw [Finset.sum_congr rfl fun p _ => by rw [e p], Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (mul_nonneg (by positivity) hc0),
            ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ m + 1),
            ENNReal.ofReal_pow (by positivity),
            show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
          ring
  have hDint : Integrable D := ⟨hDm.aestronglyMeasurable, hbound.trans_lt ENNReal.ofReal_lt_top⟩
  have hfinal : (m + 1) * c * (K' * Real.log T) ^ m ≤
      (m + 1) * M * Cp' * K' ^ m * (T ^ (σ / 2) * Real.log T ^ (m + 1)) := by
    have hl : Real.log T ^ m ≤ Real.log T ^ (m + 1) := pow_le_pow_right₀ hlog (Nat.le_succ m)
    rw [hc, mul_pow]
    calc (m + 1) * (M * Cp' * T ^ (σ / 2)) * (K' ^ m * Real.log T ^ m)
        = (m + 1) * M * Cp' * K' ^ m * T ^ (σ / 2) * Real.log T ^ m := by ring
      _ ≤ (m + 1) * M * Cp' * K' ^ m * T ^ (σ / 2) * Real.log T ^ (m + 1) := by gcongr
      _ = _ := by ring
  by_cases hGi : Integrable G
  · have hF : ∫ u, F1 u = (∫ u, D u) + ∫ u, G u := by
      rw [← integral_add hDint hGi]
      exact integral_congr_ae (Filter.Eventually.of_forall hFGD)
    rw [hF, add_sub_cancel_right]
    have h1 : ‖∫ u, D u‖ₑ ≤ ENNReal.ofReal ((m + 1) * c * (K' * Real.log T) ^ m) :=
      (enorm_integral_le_lintegral_enorm D).trans hbound
    rw [← ofReal_norm] at h1
    exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1).trans hfinal
  · have hF1i : ¬ Integrable F1 := fun h => hGi (by
      have := h.sub hDint
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.sub_apply, hFGD u]
      ring)
    rw [integral_undef hF1i, integral_undef hGi, sub_zero, norm_zero]
    positivity

end TwistedCorrelations.Proof
