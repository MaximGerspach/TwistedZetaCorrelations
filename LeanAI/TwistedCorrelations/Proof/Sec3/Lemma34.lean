/-
  Section 3 of the paper: Lemma 3.4 [Lemma3.4] ([RS1, Lemma 3.4]), the bound for
  `A_𝒮(m) - Ã_𝒮(m)`, and the trivial bound for `A_𝒮(m)` used in [Prop3.1++Irr].

  Proof of Lemma 3.4, following [RS1].  The integrand of `A - Ã` is
  `ψ(ξ) ∏_j kern_j(ξ_j) (1 - ∏_{ℓ ∈ 𝒮₀} 1(|ξ_ℓ T log T| ≤ T^{δ/3}))`, and
  `1 - ∏ 1(…) ≤ Σ_{ℓ ∈ 𝒮₀} 1(|ξ_ℓ T log T| > T^{δ/3})`.  For each `ℓ`, eliminate `ξ_ℓ` with the
  `δ`-function and bound `|g_{ℓ,T}(y)| ≤ C log T/|y| < C log T · T^{-δ/3}` (`RS_Lemma3_1`).
  Integrate the other factors (`Sec3.norm_intDelta_le_sum`): `∫ |g_j(x T log T ± T log m_j)| dx
  = ‖g_j‖₁/(T log T)`, and `∫ |g_{j,T}(x T log T)| dx ≤ C (log T)²/(T log T)`.  This gives
  `T^n · log T · T^{-δ/3} · T^{-(n-1)} · (log T)^{|𝒮₀| - |𝒮±| - 1}`, the first bound.
  For the second, put `y_j = ξ_j T log T ± T log m_j` (`0` for `j ∈ 𝒮₀`), so that
  `Σ_j y_j = T log(M/qN)` and `|y_j| ≤ R` for `j ∈ 𝒮±` on the support.  If
  `T |log(M/qN)| ≥ 2nR`, some `ℓ ∈ 𝒮₀` has `|y_ℓ| ≥ T |log(M/qN)|/(2n)`, and the same
  argument with `|g_{ℓ,T}(y_ℓ)| ≤ 2n C log T/(T |log(M/qN)|)` gives the bound.  Otherwise
  the first bound times `|log(M/qN)| < 2nR/T` suffices.
-/
import LeanAI.TwistedCorrelations.Proof.Sec3.Hyper

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Sec3.Lemma34Aux

/-- The weight `log T` (for `𝒮₀`) or `1/log T` (for `𝒮±`) of one coordinate. -/
def w (T : ℝ) (k : Kind) : ℝ := if k = Kind.zero then Real.log T else (Real.log T)⁻¹

theorem w_nonneg {T : ℝ} (hT : 1 ≤ T) (k : Kind) : 0 ≤ w T k := by
  have := Real.log_nonneg hT
  unfold w; split_ifs <;> positivity

theorem prod_w_le {n : ℕ} {T : ℝ} (hT : 1 ≤ Real.log T) (S : Fin n → Kind) :
    ∏ j, w T (S j) ≤ Real.log T ^ n / Real.log T ^ numS S := by
  unfold w
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, inv_pow, div_eq_mul_inv]
  have h1 : (Finset.univ.filter fun j => ¬ S j = Kind.zero).card = numS S := rfl
  rw [h1]
  have h0 : 0 ≤ (Real.log T ^ numS S)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_right ?_ h0
  refine pow_le_pow_right₀ hT ?_
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem one_le_div_pow {n : ℕ} {T : ℝ} (hT : 1 ≤ Real.log T) (S : Fin n → Kind) :
    1 ≤ Real.log T ^ n / Real.log T ^ numS S := by
  rw [one_le_div (by positivity)]
  exact pow_le_pow_right₀ hT ((Finset.card_filter_le _ _).trans (by simp))

theorem prod_w_of_ne {n : ℕ} (T : ℝ) (S : Fin n → Kind) (hS : ∀ j, S j ≠ Kind.zero) :
    ∏ j, w T (S j) = (Real.log T)⁻¹ ^ n := by
  simp [w, hS]

/-- The outer function of the kernel `kern T g k m`. -/
def kf (T : ℝ) (g : ℝ → ℂ) : Kind → ℝ → ℂ
  | .zero => gT T g
  | .plus => g
  | .minus => g

/-- The shift in the kernel `kern T g k m`. -/
def kb (T : ℝ) (m : ℕ) : Kind → ℝ
  | .plus => T * Real.log m
  | .minus => -(T * Real.log m)
  | .zero => 0

theorem kern_eq (T : ℝ) (g : ℝ → ℂ) (k : Kind) (m : ℕ) (x : ℝ) :
    kern T g k m x = kf T g k (x * (T * Real.log T) + kb T m k) := by
  cases k <;> simp [kern, kf, kb, mul_assoc, sub_eq_add_neg]

theorem kf_of_ne (T : ℝ) (g : ℝ → ℂ) {k : Kind} (hk : k ≠ Kind.zero) : kf T g k = g := by
  cases k
  · rfl
  · rfl
  · exact absurd rfl hk

theorem kb_eq (T : ℝ) (m : ℕ) (k : Kind) :
    kb T m k = T * ((if k = Kind.plus then Real.log m else 0) -
      (if k = Kind.minus then Real.log m else 0)) := by
  cases k <;> simp [kb]

theorem integral_norm_comp_affine (f : ℝ → ℂ) {c : ℝ} (hc : 0 < c) (b : ℝ) :
    ∫ x, ‖f (x * c + b)‖ = c⁻¹ * ∫ y, ‖f y‖ := by
  have h := Measure.integral_comp_mul_right (fun y => ‖f (y + b)‖) c

  rw [h, integral_add_right_eq_self (fun y => ‖f y‖) b, abs_of_pos (inv_pos.2 hc), smul_eq_mul]

theorem integrable_norm_comp_affine {f : ℝ → ℂ} (hf : Integrable f) {c : ℝ} (hc : 0 < c)
    (b : ℝ) : Integrable fun x => ‖f (x * c + b)‖ :=
  ((hf.comp_add_right b).comp_mul_right' hc.ne').norm

/-- Bounds for the weights, uniform in `j`. -/
theorem weights_bounds {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ Cs K : ℝ, 0 ≤ Cs ∧ 0 ≤ K ∧ ∀ T : ℝ, 3 ≤ T → ∀ j,
      (∀ x, ‖gT T (g j) x‖ ≤ Cs * Real.log T) ∧
      (∀ x, ‖gT T (g j) x‖ * |x| ≤ Cs * Real.log T) ∧
      ∀ k m, Integrable (fun x => ‖kern T (g j) k m x‖) ∧
        ∫ x, ‖kern T (g j) k m x‖ ≤ K / T * w T k := by
  choose C hC using fun j => RS_Lemma3_1 (hg j).1 (hg j).2
  refine ⟨∑ j, |C j|, ∑ j, (|C j| + ∫ x, ‖g j x‖), by positivity,
    Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _)
      (integral_nonneg fun _ => norm_nonneg _), fun T hT j => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlog : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT
  have hlog0 : 0 < Real.log T := by linarith
  have hc : 0 < T * Real.log T := mul_pos hT0 hlog0
  obtain ⟨h1, h2, -, hint, hL1⟩ := hC j T (by linarith)
  have hCj : C j ≤ ∑ j, |C j| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have hKj : |C j| + ∫ x, ‖g j x‖ ≤ ∑ j, (|C j| + ∫ x, ‖g j x‖) :=
    Finset.single_le_sum (f := fun j => |C j| + ∫ x, ‖g j x‖)
      (fun j _ => add_nonneg (abs_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
      (Finset.mem_univ j)
  have hg1 : 0 ≤ ∫ x, ‖g j x‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨fun x => (h1 x).trans (by gcongr), fun x => (h2 x).trans (by gcongr), fun k m => ?_⟩
  simp_rw [kern_eq]
  have hgi : Integrable (g j) := (hg j).1.continuous.integrable_of_hasCompactSupport (hg j).2
  cases k with
  | zero =>
    refine ⟨integrable_norm_comp_affine hint hc _, ?_⟩
    rw [kf, integral_norm_comp_affine _ hc]; simp only [w, ite_true]
    calc (T * Real.log T)⁻¹ * ∫ y, ‖gT T (g j) y‖
        ≤ (T * Real.log T)⁻¹ * (C j * Real.log T ^ 2) := by gcongr
      _ = C j / T * Real.log T := by field_simp
      _ ≤ (∑ j, (|C j| + ∫ x, ‖g j x‖)) / T * Real.log T := by
        gcongr
        exact (le_abs_self _).trans ((le_add_of_nonneg_right hg1).trans hKj)
  | plus =>
    refine ⟨integrable_norm_comp_affine hgi hc _, ?_⟩
    rw [kf, integral_norm_comp_affine _ hc]; simp only [w, reduceCtorEq, ite_false]
    calc (T * Real.log T)⁻¹ * ∫ y, ‖g j y‖ = (∫ y, ‖g j y‖) / T * (Real.log T)⁻¹ := by
          field_simp
      _ ≤ _ := by
        gcongr
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans hKj
  | minus =>
    refine ⟨integrable_norm_comp_affine hgi hc _, ?_⟩
    rw [kf, integral_norm_comp_affine _ hc]; simp only [w, reduceCtorEq, ite_false]
    calc (T * Real.log T)⁻¹ * ∫ y, ‖g j y‖ = (∫ y, ‖g j y‖) / T * (Real.log T)⁻¹ := by
          field_simp
      _ ≤ _ := by
        gcongr
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans hKj


/-- Eliminating the coordinate `ℓ ∈ s` in the `ℓ`-th term and integrating the others. -/
theorem elim {k : ℕ} {g : Fin (k + 1) → ℝ → ℂ} (hgc : ∀ j, Continuous (g j)) {K T L β : ℝ}
    (hT : 1 ≤ T) (S : Fin (k + 1) → Kind) (m : Fin (k + 1) → ℕ)
    (hK : ∀ j, Integrable (fun x => ‖kern T (g j) (S j) (m j) x‖) ∧
      ∫ x, ‖kern T (g j) (S j) (m j) x‖ ≤ K / T * w T (S j))
    (s : Finset (Fin (k + 1))) (hβ : 0 ≤ β) {F : (Fin (k + 1) → ℝ) → ℂ}
    (hF : ∀ ξ : Fin (k + 1) → ℝ, ∑ j, ξ j = -L →
      ‖F ξ‖ ≤ ∑ ℓ ∈ s, β * w T (S ℓ) *
        ∏ j ∈ Finset.univ.erase ℓ, ‖kern T (g j) (S j) (m j) (ξ j)‖) :
    ‖intDelta (k + 1) L F‖ ≤ s.card * (β * (K / T) ^ k * ∏ j, w T (S j)) := by
  have hw := w_nonneg hT
  refine (norm_intDelta_le_sum s (fun ℓ => ℓ) (fun ℓ => β * w T (S ℓ))
    (fun _ j x => ‖kern T (g j) (S j) (m j) x‖) (fun ℓ => mul_nonneg hβ (hw _))
    (fun _ _ _ => norm_nonneg _)
    (fun _ j => ((Expand2.continuous_kern (hgc j) T (S j) (m j)).norm).measurable)
    (fun _ j => (hK j).1) hF).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  calc β * w T (S ℓ) * ∏ j ∈ Finset.univ.erase ℓ, ∫ x, ‖kern T (g j) (S j) (m j) x‖
      ≤ β * w T (S ℓ) * ∏ j ∈ Finset.univ.erase ℓ, (K / T * w T (S j)) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => ?_) fun j _ => (hK j).2)
          (mul_nonneg hβ (hw _))
        exact integral_nonneg fun _ => norm_nonneg _
    _ = β * (K / T) ^ k * ∏ j, w T (S j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
          (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
          ← Finset.mul_prod_erase Finset.univ (fun j => w T (S j)) (Finset.mem_univ ℓ)]
        ring

theorem cut_cases (T δ : ℝ) (k : Kind) (x : ℝ) :
    cut T δ k x = 1 ∨
      (cut T δ k x = 0 ∧ k = Kind.zero ∧ T ^ (δ / 3) < |x * T * Real.log T|) := by
  cases k
  · left; rfl
  · left; rfl
  · by_cases h : |x * T * Real.log T| ≤ T ^ (δ / 3)
    · left
      show (if |x * T * Real.log T| ≤ T ^ (δ / 3) then (1 : ℂ) else 0) = 1
      simp only [h, ite_true]
    · refine Or.inr ⟨?_, rfl, not_le.1 h⟩
      show (if |x * T * Real.log T| ≤ T ^ (δ / 3) then (1 : ℂ) else 0) = 0
      simp only [h, ite_false]

/-- The integrand of `A - Ã` vanishes, or equals that of `A` and some `ℓ ∈ 𝒮₀` is cut off. -/
theorem diff_cases {n : ℕ} (T δ : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ)
    (S : Fin n → Kind) (m : Fin n → ℕ) (ξ : Fin n → ℝ) :
    ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) * cut T δ (S j) (ξ j) =
        ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) ∨
      (ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) * cut T δ (S j) (ξ j) = 0 ∧
        ∃ ℓ, S ℓ = Kind.zero ∧ T ^ (δ / 3) < |ξ ℓ * T * Real.log T|) := by
  by_cases h : ∀ j, cut T δ (S j) (ξ j) = 1
  · left; simp [h]
  · right
    push Not at h
    obtain ⟨ℓ, hℓ⟩ := h
    obtain h1 | ⟨h1, h2, h3⟩ := cut_cases T δ (S ℓ) (ξ ℓ)
    · exact absurd h1 hℓ
    · refine ⟨?_, ℓ, h2, h3⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by rw [h1, mul_zero]), mul_zero]

/-- Bounding `‖ψ ∏ f_j‖` by the `ℓ`-th term of a sum, for one `ℓ ∈ s`. -/
theorem norm_le_sum {n : ℕ} {Mψ b : ℝ} {z : ℂ} (hz : ‖z‖ ≤ Mψ) (f : Fin n → ℂ)
    (s : Finset (Fin n)) {ℓ : Fin n} (hℓ : ℓ ∈ s) (hb : ‖f ℓ‖ ≤ b) (coef : Fin n → ℝ)
    (hcoef : ∀ i ∈ s, 0 ≤ coef i) (hcℓ : Mψ * b ≤ coef ℓ) :
    ‖z * ∏ j, f j‖ ≤ ∑ i ∈ s, coef i * ∏ j ∈ Finset.univ.erase i, ‖f j‖ := by
  have hP : 0 ≤ ∏ j ∈ Finset.univ.erase ℓ, ‖f j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hM : 0 ≤ Mψ := (norm_nonneg _).trans hz
  calc ‖z * ∏ j, f j‖ = ‖z‖ * (‖f ℓ‖ * ∏ j ∈ Finset.univ.erase ℓ, ‖f j‖) := by
        rw [norm_mul, norm_prod, Finset.mul_prod_erase _ (fun j => ‖f j‖) (Finset.mem_univ ℓ)]
    _ ≤ Mψ * (b * ∏ j ∈ Finset.univ.erase ℓ, ‖f j‖) := by gcongr
    _ = Mψ * b * ∏ j ∈ Finset.univ.erase ℓ, ‖f j‖ := by ring
    _ ≤ coef ℓ * ∏ j ∈ Finset.univ.erase ℓ, ‖f j‖ := by gcongr
    _ ≤ ∑ i ∈ s, coef i * ∏ j ∈ Finset.univ.erase i, ‖f j‖ :=
        Finset.single_le_sum (f := fun i => coef i * ∏ j ∈ Finset.univ.erase i, ‖f j‖)
          (fun i hi => mul_nonneg (hcoef i hi) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hℓ

theorem measurable_cut (T δ : ℝ) (k : Kind) : Measurable (cut T δ k) := by
  cases k
  · exact measurable_const
  · exact measurable_const
  · show Measurable fun x : ℝ => if |x * T * Real.log T| ≤ T ^ (δ / 3) then (1 : ℂ) else 0
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
      measurable_const

end Sec3.Lemma34Aux

/-- **Lemma 3.4** [Lemma3.4] ([RS1, Lemma 3.4]): the bound for `A - Ã`, in its two cases.

Deviation: both bounds carry an extra factor `(log T)^n`, coming from `RS_Lemma3_1`. -/
theorem Lemma3_4 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ q, 1 ≤ q → ∀ σ, σ ≤ 2 → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      SuppIn σ ψ → ∀ (S : Fin n → Kind) (m : Fin n → ℕ), (∀ j, S j ≠ Kind.zero → 0 < m j) →
        ‖A T q ψ g S m - Atil T q δ ψ g S m‖
            ≤ C * T ^ (1 - δ / 3) * Real.log T ^ n / Real.log T ^ numS S ∧
          ‖A T q ψ g S m - Atil T q δ ψ g S m‖ * |Real.log ((Mp S m : ℝ) / (q * Nm S m))|
            ≤ C * Real.log T ^ n / Real.log T ^ numS S := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Cs, K, hCs, hK0, hb⟩ := Sec3.Lemma34Aux.weights_bounds hg
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  have hgc : ∀ j, Continuous (g j) := fun j => (hg j).1.continuous
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℝ, N1 = k + 1 := ⟨_, rfl⟩
  have hN1p : 1 ≤ N1 := by rw [hN1]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hM0 := abs_nonneg M
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = N1 * (|M| * Cs * K ^ k) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = N1 * (|M| * (2 * N1 * Cs) * K ^ k) := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hR'0 : 0 < |R| + 1 := by positivity
  refine ⟨C1 + C2 + C1 * (2 * N1 * (|R| + 1)), 3,
    fun T hT q hq σ _ ψ hψ hsupp S m hm => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlog : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT
  have hlog0 : 0 < Real.log T := by linarith
  have hψM : ∀ ξ, ‖ψ ξ‖ ≤ |M| := fun ξ => (hψ.1 ξ).trans (le_abs_self _)
  have hbT := hb T hT
  obtain ⟨P, hP⟩ : ∃ P, P = Real.log T ^ (k + 1) / Real.log T ^ numS S := ⟨_, rfl⟩
  have hW : ∏ j, Sec3.Lemma34Aux.w T (S j) ≤ P := hP ▸ Sec3.Lemma34Aux.prod_w_le hlog S
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hw := Sec3.Lemma34Aux.w_nonneg hT1
  have hs : ((Finset.univ.filter fun j => S j = Kind.zero).card : ℝ) ≤ N1 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (k + 1))) fun j => S j = Kind.zero
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [hN1]; exact_mod_cast this
  have hTK : T ^ (k + 1) * (K / T) ^ k = T * K ^ k := by
    rw [div_pow, pow_succ]; field_simp
  have hTd : 0 < T ^ (δ / 3) := Real.rpow_pos_of_pos hT0 _
  -- the integrand of `A - Ã`
  obtain ⟨F, hF⟩ : ∃ F : (Fin (k + 1) → ℝ) → ℂ, F = fun ξ =>
      ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) -
        ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) * cut T δ (S j) (ξ j) := ⟨_, rfl⟩
  have hAeq : ‖A T q ψ g S m - Atil T q δ ψ g S m‖ =
      T ^ (k + 1) * ‖intDelta (k + 1) (L T q) F‖ := by
    have hc := Expand2.continuous_hyp (k := k) (L T q)
    have hi1 : Integrable fun u => ψ (Expand2.hyp (L T q) u) *
        ∏ j, kern T (g j) (S j) (m j) (Expand2.hyp (L T q) u j) :=
      Expand2.integrable_Fk hψ hsupp hgc S m
    have hi2 : Integrable fun u => ψ (Expand2.hyp (L T q) u) *
        ∏ j, kern T (g j) (S j) (m j) (Expand2.hyp (L T q) u j) *
          cut T δ (S j) (Expand2.hyp (L T q) u j) := by
      refine hi1.norm.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        refine ((Expand2.continuous_of_tame hψ).comp hc).measurable.mul ?_
        refine Finset.measurable_prod _ fun j _ => ?_
        exact (((Expand2.continuous_kern (hgc j) T (S j) (m j)).comp
          ((continuous_apply j).comp hc)).measurable).mul
          ((Sec3.Lemma34Aux.measurable_cut T δ (S j)).comp
            ((continuous_apply j).comp hc).measurable)
      · obtain h | ⟨h, -⟩ := Sec3.Lemma34Aux.diff_cases T δ ψ g S m (Expand2.hyp (L T q) u)
        · rw [h]
        · rw [h, norm_zero]; exact norm_nonneg _
    rw [A, Atil, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le]
    congr 2
    simp only [Expand2.intDelta_succ]
    rw [← integral_sub hi1 hi2, hF]
  -- the first bound
  have hfirst : ‖A T q ψ g S m - Atil T q δ ψ g S m‖ ≤ C1 * T ^ (1 - δ / 3) * P := by
    have hI := Sec3.Lemma34Aux.elim hgc hT1 S m (fun j => (hbT j).2.2 (S j) (m j))
      (Finset.univ.filter fun j => S j = Kind.zero) (β := |M| * (Cs / T ^ (δ / 3)))
      (by positivity) (L := L T q) (F := F) fun ξ _ => by
        obtain h | ⟨h, ℓ, hℓ, hbig⟩ := Sec3.Lemma34Aux.diff_cases T δ ψ g S m ξ
        · rw [hF]
          simp only [h, sub_self, norm_zero]
          exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hw _))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        · rw [hF]
          simp only [h, sub_zero]
          refine Sec3.Lemma34Aux.norm_le_sum (hψM ξ) _ _
            (Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, hℓ⟩) (b := Cs / T ^ (δ / 3) * Real.log T)
            ?_ _ (fun i _ => mul_nonneg (by positivity) (hw _)) ?_
          · show ‖kern T (g ℓ) (S ℓ) (m ℓ) (ξ ℓ)‖ ≤ _
            rw [hℓ]
            show ‖gT T (g ℓ) (ξ ℓ * T * Real.log T)‖ ≤ _
            have h2 := (hbT ℓ).2.1 (ξ ℓ * T * Real.log T)
            have hy : 0 < |ξ ℓ * T * Real.log T| := hTd.trans hbig
            calc _ ≤ Cs * Real.log T / |ξ ℓ * T * Real.log T| := (le_div_iff₀ hy).2 h2
              _ ≤ Cs * Real.log T / T ^ (δ / 3) :=
                  div_le_div_of_nonneg_left (by positivity) hTd hbig.le
              _ = _ := by ring
          · rw [show Sec3.Lemma34Aux.w T (S ℓ) = Real.log T by simp [Sec3.Lemma34Aux.w, hℓ]]
            exact le_of_eq (by ring)
    calc ‖A T q ψ g S m - Atil T q δ ψ g S m‖ = T ^ (k + 1) * ‖intDelta (k + 1) (L T q) F‖ := hAeq
      _ ≤ T ^ (k + 1) * (N1 * (|M| * (Cs / T ^ (δ / 3)) * (K / T) ^ k * P)) := by
          gcongr
          refine hI.trans ?_
          gcongr
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hw _)
      _ = N1 * |M| * Cs * (T ^ (k + 1) * (K / T) ^ k) / T ^ (δ / 3) * P := by ring
      _ = C1 * T ^ (1 - δ / 3) * P := by
          rw [hTK, Real.rpow_sub hT0, Real.rpow_one, hC1]; ring
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc, ← hP]
    refine hfirst.trans ?_
    gcongr
    have : 0 ≤ C1 * (2 * N1 * (|R| + 1)) := by positivity
    linarith
  -- the second bound
  obtain ⟨lg, hlg⟩ : ∃ lg, lg = Real.log ((Mp S m : ℝ) / (q * Nm S m)) := ⟨_, rfl⟩
  rw [← hlg, mul_div_assoc, ← hP]
  by_cases hbig : 2 * N1 * (|R| + 1) ≤ T * |lg|
  · have hX : 0 < T * |lg| := lt_of_lt_of_le (by positivity) hbig
    have hlg0 : 0 < |lg| := pos_of_mul_pos_right hX hT0.le
    have hI := Sec3.Lemma34Aux.elim hgc hT1 S m (fun j => (hbT j).2.2 (S j) (m j))
      (Finset.univ.filter fun j => S j = Kind.zero)
      (β := |M| * (2 * N1 * Cs / (T * |lg|))) (by positivity) (L := L T q) (F := F)
      fun ξ hξ => by
        have hnn : 0 ≤ ∑ ℓ ∈ Finset.univ.filter fun j => S j = Kind.zero,
            |M| * (2 * N1 * Cs / (T * |lg|)) * Sec3.Lemma34Aux.w T (S ℓ) *
              ∏ j ∈ Finset.univ.erase ℓ, ‖kern T (g j) (S j) (m j) (ξ j)‖ :=
          Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (hw _))
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        obtain h | ⟨h, -⟩ := Sec3.Lemma34Aux.diff_cases T δ ψ g S m ξ
        · rw [hF]
          simp only [h, sub_self, norm_zero]
          exact hnn
        rw [hF]
        simp only [h, sub_zero]
        by_cases hz : ∃ j, kern T (g j) (S j) (m j) (ξ j) = 0
        · obtain ⟨j, hj⟩ := hz
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero, norm_zero]
          exact hnn
        push Not at hz
        -- the variables `y_j = ξ_j T log T ± T log m_j`
        set y : Fin (k + 1) → ℝ := fun j => ξ j * (T * Real.log T) + Sec3.Lemma34Aux.kb T (m j) (S j)
          with hy
        have hk : ∀ j, kern T (g j) (S j) (m j) (ξ j) = Sec3.Lemma34Aux.kf T (g j) (S j) (y j) :=
          fun j => Sec3.Lemma34Aux.kern_eq _ _ _ _ _
        have hyR : ∀ j, S j ≠ Kind.zero → |y j| ≤ |R| := by
          intro j hj
          refine (hR j (y j) ?_).trans (le_abs_self _)
          have := hz j
          rwa [hk, Sec3.Lemma34Aux.kf_of_ne T (g j) hj] at this
        have hsum : ∑ j, y j = T * lg := by
          have hpos : ∀ κ : Kind, κ ≠ Kind.zero →
              ∀ j ∈ Finset.univ.filter (fun j => S j = κ), ((m j : ℕ) : ℝ) ≠ 0 := by
            intro κ hκ j hj
            have := hm j (by rw [(Finset.mem_filter.1 hj).2]; exact hκ)
            exact_mod_cast this.ne'
          have hMp : Real.log (Mp S m : ℝ) =
              ∑ j, if S j = Kind.plus then Real.log (m j) else 0 := by
            rw [Mp, Nat.cast_prod, Real.log_prod (hpos _ (by decide)), Finset.sum_filter]
          have hNm : Real.log (Nm S m : ℝ) =
              ∑ j, if S j = Kind.minus then Real.log (m j) else 0 := by
            rw [Nm, Nat.cast_prod, Real.log_prod (hpos _ (by decide)), Finset.sum_filter]
          have hMp0 : (Mp S m : ℝ) ≠ 0 := by
            rw [Mp, Nat.cast_prod]; exact Finset.prod_ne_zero_iff.2 (hpos _ (by decide))
          have hNm0 : (Nm S m : ℝ) ≠ 0 := by
            rw [Nm, Nat.cast_prod]; exact Finset.prod_ne_zero_iff.2 (hpos _ (by decide))
          have hq0 : q ≠ 0 := by positivity
          rw [hlg, Real.log_div hMp0 (mul_ne_zero hq0 hNm0), Real.log_mul hq0 hNm0, hMp, hNm]
          simp only [hy, Finset.sum_add_distrib, ← Finset.sum_mul, hξ, Sec3.Lemma34Aux.kb_eq,
            ← Finset.mul_sum, Finset.sum_sub_distrib, L]
          field_simp
          ring
        have hex : ∃ ℓ, S ℓ = Kind.zero ∧ T * |lg| / (2 * N1) ≤ |y ℓ| := by
          by_contra hcon
          push Not at hcon
          have hsplit :=
            Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => S j = Kind.zero) y
          have hs' : ((Finset.univ.filter fun j => ¬ S j = Kind.zero).card : ℝ) ≤ N1 := by
            have := Finset.card_filter_le (Finset.univ : Finset (Fin (k + 1)))
              fun j => ¬ S j = Kind.zero
            rw [Finset.card_univ, Fintype.card_fin] at this
            rw [hN1]; exact_mod_cast this
          have h1 : |∑ j ∈ Finset.univ.filter (fun j => S j = Kind.zero), y j| ≤
              T * |lg| / 2 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ (T * |lg| / (2 * N1))
              fun j hj => (hcon j (Finset.mem_filter.1 hj).2).le).trans ?_
            rw [nsmul_eq_mul]
            calc _ ≤ N1 * (T * |lg| / (2 * N1)) := by gcongr
              _ = T * |lg| / 2 := by field_simp
          have h2 : |∑ j ∈ Finset.univ.filter (fun j => ¬ S j = Kind.zero), y j| ≤
              N1 * |R| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine (Finset.sum_le_card_nsmul _ _ |R|
              fun j hj => hyR j (Finset.mem_filter.1 hj).2).trans ?_
            rw [nsmul_eq_mul]
            gcongr
          have h3 : |∑ j, y j| = T * |lg| := by rw [hsum, abs_mul, abs_of_pos hT0]
          have h4 := abs_add_le (∑ j ∈ Finset.univ.filter (fun j => S j = Kind.zero), y j)
            (∑ j ∈ Finset.univ.filter (fun j => ¬ S j = Kind.zero), y j)
          rw [hsplit, h3] at h4
          linarith
        obtain ⟨ℓ, hℓ, hyℓ⟩ := hex
        have hy0 : 0 < |y ℓ| := lt_of_lt_of_le (by positivity) hyℓ
        refine Sec3.Lemma34Aux.norm_le_sum (hψM ξ) _ _
          (Finset.mem_filter.2 ⟨Finset.mem_univ ℓ, hℓ⟩)
          (b := 2 * N1 * Cs / (T * |lg|) * Real.log T)
          ?_ _ (fun i _ => mul_nonneg (by positivity) (hw _)) ?_
        · rw [hk, hℓ]
          show ‖gT T (g ℓ) (y ℓ)‖ ≤ _
          have h2 := (hbT ℓ).2.1 (y ℓ)
          calc _ ≤ Cs * Real.log T / |y ℓ| := (le_div_iff₀ hy0).2 h2
            _ ≤ Cs * Real.log T / (T * |lg| / (2 * N1)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hyℓ
            _ = _ := by field_simp
        · rw [show Sec3.Lemma34Aux.w T (S ℓ) = Real.log T by simp [Sec3.Lemma34Aux.w, hℓ]]
          exact le_of_eq (by ring)
    calc ‖A T q ψ g S m - Atil T q δ ψ g S m‖ * |lg|
        = T ^ (k + 1) * ‖intDelta (k + 1) (L T q) F‖ * |lg| := by rw [hAeq]
      _ ≤ T ^ (k + 1) * (N1 * (|M| * (2 * N1 * Cs / (T * |lg|)) * (K / T) ^ k * P)) * |lg| := by
          gcongr
          refine hI.trans ?_
          gcongr
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hw _)
      _ = N1 * |M| * (2 * N1 * Cs) * (T ^ (k + 1) * (K / T) ^ k) / T * P * (|lg| / |lg|) := by
          ring
      _ = C2 * P := by
          rw [hTK, div_self hlg0.ne', hC2]; field_simp
      _ ≤ (C1 + C2 + C1 * (2 * N1 * (|R| + 1))) * P := by
          gcongr
          have : 0 ≤ C1 * (2 * N1 * (|R| + 1)) := by positivity
          linarith
  · push Not at hbig
    have hlgT : |lg| ≤ 2 * N1 * (|R| + 1) / T := by
      rw [le_div_iff₀ hT0]; linarith
    have hTT : T ^ (1 - δ / 3) ≤ T := by
      calc T ^ (1 - δ / 3) ≤ T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
        _ = T := Real.rpow_one T
    calc ‖A T q ψ g S m - Atil T q δ ψ g S m‖ * |lg|
        ≤ (C1 * T * P) * (2 * N1 * (|R| + 1) / T) := by
          gcongr
          exact hfirst.trans (by gcongr)
      _ = C1 * (2 * N1 * (|R| + 1)) * P := by field_simp
      _ ≤ (C1 + C2 + C1 * (2 * N1 * (|R| + 1))) * P := by
          gcongr
          linarith

namespace Sec3

/-- The trivial bound `A_𝒮(m) ≪ T (log T)^n/(log T)^{|𝒮±|}` of the proof of [Prop3.1++Irr]
(the paper has `T (log T)^{1-|𝒮±|}`): eliminate one variable, bounding its factor by its sup
norm, and integrate the others. -/
theorem norm_A_le {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ q, 1 ≤ q → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (S : Fin n → Kind) (m : Fin n → ℕ),
        ‖A T q ψ g S m‖ ≤ C * T * Real.log T ^ n / Real.log T ^ numS S := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨Cs, K, hCs, hK0, hb⟩ := Lemma34Aux.weights_bounds hg
  have hgc : ∀ j, Continuous (g j) := fun j => (hg j).1.continuous
  choose G hG using fun j => (hgc j).bounded_above_of_compact_support (hg j).2
  set Gs := ∑ j, |G j| with hGs
  have hGs0 : 0 ≤ Gs := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hGj : ∀ j x, ‖g j x‖ ≤ Gs := fun j x => (hG j x).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |G j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
  refine ⟨|M| * (Cs + Gs) * K ^ k, 3, fun T hT q _ ψ hψ S m => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlog : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT
  have hlog0 : 0 < Real.log T := by linarith
  have hψM : ∀ ξ, ‖ψ ξ‖ ≤ |M| := fun ξ => (hψ.1 ξ).trans (le_abs_self _)
  have hbT := hb T hT
  have hD := Lemma34Aux.one_le_div_pow hlog S
  have hW := Lemma34Aux.prod_w_le hlog S
  have hM0 := abs_nonneg M
  have hA : ‖A T q ψ g S m‖ = T ^ (k + 1) *
      ‖intDelta (k + 1) (L T q) fun ξ => ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j)‖ := by
    rw [A, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT0.le]
  rw [hA]
  have hTK : T ^ (k + 1) * (K / T) ^ k = T * K ^ k := by
    rw [div_pow, pow_succ]; field_simp
  by_cases h0 : ∃ p, S p = Kind.zero
  · obtain ⟨p, hp⟩ := h0
    have hI := Lemma34Aux.elim hgc hT1 S m (fun j => (hbT j).2.2 (S j) (m j)) {p}
      (mul_nonneg hM0 hCs) (L := L T q)
      (F := fun ξ => ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j)) fun ξ _ => by
        refine Lemma34Aux.norm_le_sum (hψM ξ) _ {p} (Finset.mem_singleton_self p)
          (b := Cs * Real.log T) ?_ _ (fun i _ => mul_nonneg (mul_nonneg hM0 hCs)
            (Lemma34Aux.w_nonneg hT1 _)) ?_
        · show ‖kern T (g p) (S p) (m p) (ξ p)‖ ≤ _
          rw [hp]
          exact (hbT p).1 _
        · simp [Lemma34Aux.w, hp, mul_assoc]
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at hI
    calc T ^ (k + 1) * ‖_‖
        ≤ T ^ (k + 1) * (|M| * Cs * (K / T) ^ k * ∏ j, Lemma34Aux.w T (S j)) := by gcongr
      _ = |M| * Cs * (T ^ (k + 1) * (K / T) ^ k) * ∏ j, Lemma34Aux.w T (S j) := by ring
      _ ≤ |M| * Cs * (T * K ^ k) * (Real.log T ^ (k + 1) / Real.log T ^ numS S) := by
          rw [hTK]; gcongr
      _ ≤ |M| * (Cs + Gs) * K ^ k * T * (Real.log T ^ (k + 1) / Real.log T ^ numS S) := by
          have : |M| * Cs * (T * K ^ k) = |M| * Cs * K ^ k * T := by ring
          rw [this]
          gcongr
          linarith
      _ = _ := by ring
  · push Not at h0
    have hI := Lemma34Aux.elim hgc hT1 S m (fun j => (hbT j).2.2 (S j) (m j)) {0}
      (mul_nonneg (mul_nonneg hM0 hGs0) hlog0.le) (L := L T q)
      (F := fun ξ => ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j)) fun ξ _ => by
        refine Lemma34Aux.norm_le_sum (hψM ξ) _ {0} (Finset.mem_singleton_self 0)
          (b := Gs) ?_ _ (fun i _ => mul_nonneg (mul_nonneg (mul_nonneg hM0 hGs0) hlog0.le)
            (Lemma34Aux.w_nonneg hT1 _)) ?_
        · show ‖kern T (g 0) (S 0) (m 0) (ξ 0)‖ ≤ _
          rcases h : S 0 with _ | _ | _
          · exact hGj 0 _
          · exact hGj 0 _
          · exact absurd h (h0 0)
        · simp only [Lemma34Aux.w, h0 0, ite_false]
          field_simp
          rfl
    rw [Finset.card_singleton, Nat.cast_one, one_mul, Lemma34Aux.prod_w_of_ne T S h0] at hI
    have hl1 : (Real.log T)⁻¹ ^ k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 hlog0.le) (inv_le_one_of_one_le₀ hlog)
    calc T ^ (k + 1) * ‖_‖
        ≤ T ^ (k + 1) * (|M| * Gs * Real.log T * (K / T) ^ k * (Real.log T)⁻¹ ^ (k + 1)) := by
          gcongr
      _ = |M| * Gs * (T ^ (k + 1) * (K / T) ^ k) * (Real.log T)⁻¹ ^ k := by
          rw [pow_succ (Real.log T)⁻¹ k]
          have := mul_inv_cancel₀ hlog0.ne'
          linear_combination (T ^ (k + 1) * |M| * Gs * (K / T) ^ k * (Real.log T)⁻¹ ^ k) * this
      _ ≤ |M| * Gs * (T * K ^ k) * 1 := by rw [hTK]; gcongr
      _ ≤ |M| * (Cs + Gs) * K ^ k * T * (Real.log T ^ (k + 1) / Real.log T ^ numS S) := by
          have : |M| * Gs * (T * K ^ k) * 1 = |M| * Gs * K ^ k * T * 1 := by ring
          rw [this]
          gcongr
          linarith
      _ = _ := by ring

end Sec3

end TwistedCorrelations.Proof
