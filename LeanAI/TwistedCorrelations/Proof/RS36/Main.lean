/-
  [RS1] Lemma 3.6 (`RS_Lemma3_6`).  It is stated here rather than in `RudnickSarnak.lean`
  because its proof uses the hyperplane integrals of Section 3 (`Sec3.norm_intDelta_le_sum`),
  which come after that file.

  Proof, following [RS1].  Let `f_j = g_j` for `j ∈ 𝒮±` and `f_j = g_{j,T}` for `j ∈ 𝒮₀`.
  * (3.45): dropping the cut-off `|y_ℓ| ≤ T^{δ/3}` changes the integral by `≪ T^{-δ/3} (log T)^{2n}`:
    `|∏ f_j c_j - ∏ f_j| ≤ Σ_{ℓ ∈ 𝒮₀} 1(|y_ℓ| > T^{δ/3}) |f_ℓ(y_ℓ)| ∏_{j ≠ ℓ} |f_j(y_j)|`, with
    `|g_{ℓ,T}(y)| ≤ C log T/|y| < C log T · T^{-δ/3}` there and `∫ |f_j| ≤ C (log T)²`
    (`RS_Lemma3_1`, `Sec3.norm_intDelta_le_sum`); this is `≤ (log T)^{k-1}` for large `T`.
  * (3.46): `∫_{Σy=0} ∏ f_j = (1/2π) ∫ ∏ f̂_j` (`RS36.intDelta_prod_eq`; the hypotheses hold by
    `RS_Lemma3_1`, `Expand2.continuous_gT`), with `f̂_j = h_j` or `h_j gammaR(T·)`
    (`RS36.fourier_g`, `RS36.fourier_gT`), so `∏ f̂_j = (∏ h_j) gammaR(T·)^k`, `k = |𝒮₀|`.
  * (3.48): `RS36.gamma_power_integral`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec3.Hyper
import LeanAI.TwistedCorrelations.Proof.Sec3.Taylor
import LeanAI.TwistedCorrelations.Proof.RS36.Fourier
import LeanAI.TwistedCorrelations.Proof.RS36.FourierGT
import LeanAI.TwistedCorrelations.Proof.RS36.Asymp

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace RS36.MainAux

/-- A product of integrable factors over the hyperplane `Σ y = 0`, the first factor bounded,
is integrable (in the coordinates `u = (y₂, …, yₙ)`). -/
theorem integrable_hyp_prod {k : ℕ} (f : Fin (k + 1) → ℝ → ℂ) (hm : Measurable (f 0))
    (hi : ∀ j, Integrable (f j)) {B : ℝ} (hb : ∀ x, ‖f 0 x‖ ≤ B) :
    Integrable fun u : Fin k → ℝ => ∏ j, f j (Expand2.hyp 0 u j) := by
  have hprod : Integrable (fun u : Fin k → ℝ => ∏ i : Fin k, f i.succ (u i)) :=
    Integrable.fintype_prod (f := fun i : Fin k => f i.succ) fun i => hi i.succ
  have heq : (fun u : Fin k → ℝ => ∏ j, f j (Expand2.hyp 0 u j)) = fun u =>
      f 0 (Expand2.hyp 0 u 0) * ∏ i : Fin k, f i.succ (u i) := by
    funext u; simp only [Fin.prod_univ_succ, Expand2.hyp, Fin.cons_succ]
  rw [heq]
  exact hprod.bdd_mul (c := B)
    (hm.comp ((measurable_pi_apply 0).comp
      (Expand2.continuous_hyp 0).measurable)).aestronglyMeasurable
    (ae_of_all _ fun u => hb _)

/-- `A (log T)^m ≤ T^{δ/3}` for large `T`. -/
theorem exists_log_pow_le {δ : ℝ} (hδ : 0 < δ) {A : ℝ} (hA : 0 ≤ A) (m : ℕ) :
    ∃ T₄ : ℝ, ∀ T, T₄ ≤ T → A * Real.log T ^ m ≤ T ^ (δ / 3) := by
  have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (by positivity : 0 < δ / 3)).bound
    (c := 1 / (A + 1)) (by positivity)
  obtain ⟨T₄, hT₄⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop 1))
  refine ⟨T₄, fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hT₄ T hT
  have hl : 0 ≤ Real.log T := Real.log_nonneg h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  have h3 : (A + 1) * Real.log T ^ m ≤ T ^ (δ / 3) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)] at h1; linarith
  nlinarith [pow_nonneg hl m]

open Sec3.TaylorAux in
/-- [RS1, Lemma 3.6] from (3.48) (`hasymp`, with the integral and the main term separated). -/
theorem lemma3_6_of_asymp {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ)
    (hasymp : ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ k : ℕ, k ≤ n →
      Integrable (fun r : ℝ => (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) ∧
      ‖(∫ r : ℝ, (∏ j, hOf (g j) r) * gammaR (T * r) ^ k) - (Real.log T : ℂ) ^ k * kOf g‖ ≤
        C * Real.log T ^ k / Real.log T) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ S : Fin n → Kind,
      ‖intDelta n 0 (fun y => ∏ j, if S j = Kind.zero then
            gT T (g j) (y j) * (if |y j| ≤ T ^ (δ / 3) then 1 else 0) else g j (y j))
        - (Real.log T : ℂ) ^ (n - numS S) * kOf g / (2 * Real.pi)‖
        ≤ C * Real.log T ^ (n - numS S) / Real.log T := by
  obtain ⟨C₃, T₃, hC₃⟩ := hasymp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  choose Cg hCg using fun j => RS_Lemma3_1 (hg j).1 (hg j).2
  choose Gb hGb using fun j => (hg j).1.continuous.bounded_above_of_compact_support (hg j).2
  set D : ℝ := ∑ j, (|Cg j| + |Gb j| + ∫ x, ‖g j x‖) with hD
  have hDj : ∀ j, |Cg j| + |Gb j| + ∫ x, ‖g j x‖ ≤ D := fun j =>
    Finset.single_le_sum (f := fun j => |Cg j| + |Gb j| + ∫ x, ‖g j x‖)
      (fun i _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (integral_nonneg fun _ => norm_nonneg _)) (Finset.mem_univ j)
  have hCgD : ∀ j, Cg j ≤ D := fun j => by
    have := hDj j; have : 0 ≤ ∫ x, ‖g j x‖ := integral_nonneg fun x => norm_nonneg _
    have := le_abs_self (Cg j); have := abs_nonneg (Gb j); linarith
  have hGbD : ∀ j, Gb j ≤ D := fun j => by
    have := hDj j; have : 0 ≤ ∫ x, ‖g j x‖ := integral_nonneg fun x => norm_nonneg _
    have := le_abs_self (Gb j); have := abs_nonneg (Cg j); linarith
  have hIgD : ∀ j, ∫ x, ‖g j x‖ ≤ D := fun j => by
    have := hDj j; have := abs_nonneg (Gb j); have := abs_nonneg (Cg j); linarith
  have hD0 : 0 ≤ D := (norm_nonneg _).trans ((hGb 0 0).trans (hGbD 0))
  set A : ℝ := 2 * (k + 1) * D ^ (k + 1) with hA
  obtain ⟨T₄, hT₄⟩ := exists_log_pow_le hδ (A := A) (by positivity) (2 * k + 2)
  refine ⟨|C₃| / (2 * Real.pi) + 1, max (max 3 T₃) T₄, ?_⟩
  intro T hT S
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have hTT₃ : T₃ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hTT₄ : T₄ ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hℓ1 : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT3
  have hℓ0 : 0 < Real.log T := by linarith
  set ℓ := Real.log T with hℓ
  set τ := T ^ (δ / 3) with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hT0 _
  set k₀ := k + 1 - numS S with hk₀
  -- the untruncated factors
  set b : Fin (k + 1) → ℝ → ℂ := fun j => if S j = Kind.zero then gT T (g j) else g j with hb
  have hb_cont : ∀ j, Continuous (b j) := fun j => by
    by_cases hj : S j = Kind.zero
    · simp only [hb, hj, ↓reduceIte]; exact Expand2.continuous_gT T (g j)
    · simp only [hb, hj, ↓reduceIte]; exact (hg j).1.continuous
  have hb_int : ∀ j, Integrable (b j) := fun j => by
    by_cases hj : S j = Kind.zero
    · simp only [hb, hj, ↓reduceIte]; exact (hCg j T hT2).2.2.2.1
    · simp only [hb, hj, ↓reduceIte]
      exact (hg j).1.continuous.integrable_of_hasCompactSupport (hg j).2
  have hb_bd : ∀ j x, ‖b j x‖ ≤ D * ℓ := fun j x => by
    by_cases hj : S j = Kind.zero
    · simp only [hb, hj, ↓reduceIte]
      exact ((hCg j T hT2).1 x).trans (mul_le_mul_of_nonneg_right (hCgD j) hℓ0.le)
    · simp only [hb, hj, ↓reduceIte]
      exact (hGb j x).trans ((hGbD j).trans (le_mul_of_one_le_right hD0 hℓ1))
  have hb_I : ∀ j, ∫ x, ‖b j x‖ ≤ D * ℓ ^ 2 := fun j => by
    by_cases hj : S j = Kind.zero
    · simp only [hb, hj, ↓reduceIte]
      exact (hCg j T hT2).2.2.2.2.trans (mul_le_mul_of_nonneg_right (hCgD j) (sq_nonneg _))
    · simp only [hb, hj, ↓reduceIte]
      exact (hIgD j).trans (le_mul_of_one_le_right hD0 (one_le_pow₀ hℓ1))
  have hb_tail : ∀ j x, S j = Kind.zero → τ < |x| → ‖b j x‖ ≤ D * ℓ / τ := fun j x hj hx => by
    simp only [hb, hj, ↓reduceIte]
    rw [le_div_iff₀ hτ]
    calc ‖gT T (g j) x‖ * τ ≤ ‖gT T (g j) x‖ * |x| :=
          mul_le_mul_of_nonneg_left hx.le (norm_nonneg _)
      _ ≤ Cg j * ℓ := (hCg j T hT2).2.1 x
      _ ≤ D * ℓ := mul_le_mul_of_nonneg_right (hCgD j) hℓ0.le
  have hfac_le : ∀ j x, ‖fac T δ (g j) (S j) x‖ ≤ ‖b j x‖ := fun j x => by
    by_cases hj : S j = Kind.zero
    · have h1 : b j = gT T (g j) := by simp only [hb, hj, ↓reduceIte]
      rw [h1]; exact norm_fac_le_gT hj x
    · simp only [hb, hj, ↓reduceIte, fac_of_ne hj]; exact le_rfl
  have hfac_eq : ∀ j x, (S j = Kind.zero → |x| ≤ τ) → fac T δ (g j) (S j) x = b j x :=
    fun j x hx => by
    by_cases hj : S j = Kind.zero
    · have h1 : |x| ≤ T ^ (δ / 3) := hx hj
      simp [fac, hb, hj, h1]
    · simp only [hb, hj, ↓reduceIte, fac_of_ne hj]
  have hfac_int : ∀ j, Integrable (fac T δ (g j) (S j)) := fun j =>
    integrable_fac (hg j).1.continuous (hg j).2 (hCg j T hT2).2.2.2.1 (S j)
  -- the two integrands
  set Fa : (Fin (k + 1) → ℝ) → ℂ := fun y => ∏ j, fac T δ (g j) (S j) (y j) with hFa
  set Fb : (Fin (k + 1) → ℝ) → ℂ := fun y => ∏ j, b j (y j) with hFb
  have hFa_eq : (fun y : Fin (k + 1) → ℝ => ∏ j, if S j = Kind.zero then
      gT T (g j) (y j) * (if |y j| ≤ T ^ (δ / 3) then 1 else 0) else g j (y j)) = Fa := rfl
  rw [hFa_eq]
  -- (3.45): the truncation
  have hia : Integrable fun u : Fin k → ℝ => Fa (Expand2.hyp 0 u) :=
    integrable_hyp_prod (fun j => fac T δ (g j) (S j))
      (measurable_fac (hg 0).1.continuous T δ (S 0)) hfac_int
      (fun x => (hfac_le 0 x).trans (hb_bd 0 x))
  have hib : Integrable fun u : Fin k → ℝ => Fb (Expand2.hyp 0 u) :=
    integrable_hyp_prod b (hb_cont 0).measurable hb_int (hb_bd 0)
  have hsub : intDelta (k + 1) 0 Fa - intDelta (k + 1) 0 Fb =
      intDelta (k + 1) 0 (fun y => Fa y - Fb y) := by
    simp only [Expand2.intDelta_succ]
    exact (integral_sub hia hib).symm
  have hB0 : 0 ≤ 2 * (D * ℓ / τ) := by positivity
  have hF : ∀ ξ : Fin (k + 1) → ℝ, ∑ j, ξ j = -0 →
      ‖Fa ξ - Fb ξ‖ ≤ ∑ i, 2 * (D * ℓ / τ) * ∏ j ∈ Finset.univ.erase i, ‖b j (ξ j)‖ := by
    intro ξ _
    by_cases h : ∃ i, S i = Kind.zero ∧ τ < |ξ i|
    · obtain ⟨i, hi0, hiτ⟩ := h
      have hP : ∏ j, ‖b j (ξ j)‖ ≤ D * ℓ / τ * ∏ j ∈ Finset.univ.erase i, ‖b j (ξ j)‖ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact mul_le_mul_of_nonneg_right (hb_tail i _ hi0 hiτ)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      have hA' : ‖Fa ξ‖ ≤ ∏ j, ‖b j (ξ j)‖ := by
        rw [hFa, norm_prod]
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hfac_le j _
      have hB' : ‖Fb ξ‖ = ∏ j, ‖b j (ξ j)‖ := norm_prod _ _
      calc ‖Fa ξ - Fb ξ‖ ≤ ‖Fa ξ‖ + ‖Fb ξ‖ := norm_sub_le _ _
        _ ≤ 2 * (D * ℓ / τ) * ∏ j ∈ Finset.univ.erase i, ‖b j (ξ j)‖ := by
          rw [hB']; linarith
        _ ≤ ∑ i', 2 * (D * ℓ / τ) * ∏ j ∈ Finset.univ.erase i', ‖b j (ξ j)‖ :=
          Finset.single_le_sum
            (f := fun i' => 2 * (D * ℓ / τ) * ∏ j ∈ Finset.univ.erase i', ‖b j (ξ j)‖)
            (fun i' _ => mul_nonneg hB0 (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            (Finset.mem_univ i)
    · push Not at h
      have : Fa ξ = Fb ξ := Finset.prod_congr rfl fun j _ => hfac_eq j _ (h j)
      rw [this, sub_self, norm_zero]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg hB0 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hbound := Sec3.norm_intDelta_le_sum (k := k) (L := 0) (F := fun y => Fa y - Fb y)
    Finset.univ (fun i => i) (fun _ => 2 * (D * ℓ / τ)) (fun _ j x => ‖b j x‖)
    (fun _ => hB0) (fun _ _ _ => norm_nonneg _) (fun _ j => (hb_cont j).measurable.norm)
    (fun _ j => (hb_int j).norm) hF
  have hP : ∀ i : Fin (k + 1), ∏ j ∈ Finset.univ.erase i, ∫ x, ‖b j x‖ ≤ (D * ℓ ^ 2) ^ k := by
    intro i
    calc _ ≤ ∏ j ∈ Finset.univ.erase i, (D * ℓ ^ 2) :=
          Finset.prod_le_prod (fun j _ => integral_nonneg fun _ => norm_nonneg _)
            (fun j _ => hb_I j)
      _ = _ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel]
  have htrunc : ‖intDelta (k + 1) 0 Fa - intDelta (k + 1) 0 Fb‖ ≤ ℓ ^ k₀ / ℓ := by
    rw [hsub]
    calc _ ≤ ∑ i : Fin (k + 1), 2 * (D * ℓ / τ) * ∏ j ∈ Finset.univ.erase i, ∫ x, ‖b j x‖ :=
          hbound
      _ ≤ ∑ i : Fin (k + 1), 2 * (D * ℓ / τ) * (D * ℓ ^ 2) ^ k :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hP i) hB0
      _ = A * ℓ ^ (2 * k + 2) / τ / ℓ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hA]
          field_simp
          push_cast
          ring
      _ ≤ ℓ ^ k₀ / ℓ := by
          refine div_le_div_of_nonneg_right ?_ hℓ0.le
          rw [div_le_iff₀ hτ]
          exact (hT₄ T hTT₄).trans (le_mul_of_one_le_left hτ.le (one_le_pow₀ hℓ1))
  -- (3.46): Parseval
  have hcard : (Finset.univ.filter fun j => S j = Kind.zero).card = k₀ := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
      (fun j => S j = Kind.zero)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have h2 : numS S = (Finset.univ.filter fun j => ¬ S j = Kind.zero).card := rfl
    omega
  have hfour : ∀ r : ℝ, ∏ j, ∫ y, b j y * Complex.exp (Complex.I * r * y) =
      (∏ j, hOf (g j) r) * gammaR (T * r) ^ k₀ := by
    intro r
    have h1 : ∀ j, ∫ y, b j y * Complex.exp (Complex.I * r * y) =
        hOf (g j) r * (if S j = Kind.zero then gammaR (T * r) else 1) := by
      intro j
      by_cases hj : S j = Kind.zero
      · simp only [hb, hj, ↓reduceIte]
        exact RS36.fourier_gT (hg j).1 (hg j).2 hT2 r
      · simp only [hb, hj, ↓reduceIte, mul_one]
        exact RS36.fourier_g (g j) r
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, ← Finset.prod_filter,
      Finset.prod_const, hcard]
  have hk₀n : k₀ ≤ k + 1 := Nat.sub_le _ _
  have hFint : Integrable fun r : ℝ => ∏ j, ∫ y, b j y * Complex.exp (Complex.I * r * y) := by
    simp_rw [hfour]
    exact (hC₃ T hTT₃ k₀ hk₀n).1
  have hpars := RS36.intDelta_prod_eq b hb_cont hb_int (fun j => ⟨D * ℓ, hb_bd j⟩) hFint
  -- (3.48)
  have hmain : ‖intDelta (k + 1) 0 Fb - (ℓ : ℂ) ^ k₀ * kOf g / (2 * Real.pi)‖ ≤
      |C₃| / (2 * Real.pi) * ℓ ^ k₀ / ℓ := by
    rw [hFb, hpars]
    simp_rw [hfour]
    have h2 := (hC₃ T hTT₃ k₀ hk₀n).2
    have hpi : 0 < 2 * Real.pi := by positivity
    have heq : (1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, (∏ j, hOf (g j) r) * gammaR (T * r) ^ k₀) -
        (ℓ : ℂ) ^ k₀ * kOf g / (2 * Real.pi) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ((∫ r : ℝ, (∏ j, hOf (g j) r) * gammaR (T * r) ^ k₀) - (ℓ : ℂ) ^ k₀ * kOf g) := by
      push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc 1 / (2 * Real.pi) * ‖(∫ r : ℝ, (∏ j, hOf (g j) r) * gammaR (T * r) ^ k₀) -
          (ℓ : ℂ) ^ k₀ * kOf g‖ ≤ 1 / (2 * Real.pi) * (C₃ * ℓ ^ k₀ / ℓ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 / (2 * Real.pi) * (|C₃| * ℓ ^ k₀ / ℓ) := by
          gcongr
          exact le_abs_self _
      _ = _ := by ring
  calc ‖intDelta (k + 1) 0 Fa - (ℓ : ℂ) ^ k₀ * kOf g / (2 * Real.pi)‖
      = ‖(intDelta (k + 1) 0 Fa - intDelta (k + 1) 0 Fb) +
          (intDelta (k + 1) 0 Fb - (ℓ : ℂ) ^ k₀ * kOf g / (2 * Real.pi))‖ := by
        congr 1; ring
    _ ≤ ‖intDelta (k + 1) 0 Fa - intDelta (k + 1) 0 Fb‖ +
          ‖intDelta (k + 1) 0 Fb - (ℓ : ℂ) ^ k₀ * kOf g / (2 * Real.pi)‖ := norm_add_le _ _
    _ ≤ ℓ ^ k₀ / ℓ + |C₃| / (2 * Real.pi) * ℓ ^ k₀ / ℓ := add_le_add htrunc hmain
    _ = (|C₃| / (2 * Real.pi) + 1) * ℓ ^ k₀ / ℓ := by ring

end RS36.MainAux

/-- **[RS1, Lemma 3.6]**, as used in the proof of Proposition 3.7 [Prop3.1++]: the integral of
`∏_{i ∈ 𝒮±} g_i(y_i) ∏_{ℓ ∈ 𝒮₀} g_{ℓ,T}(y_ℓ)` over
`V = {Σ y = 0, |y_ℓ| ≤ T^{δ/3} for ℓ ∈ 𝒮₀}` is `(log T)^{|𝒮₀|} (k(𝐡)/2π + O(1/log T))`. -/
theorem RS_Lemma3_6 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ S : Fin n → Kind,
      ‖intDelta n 0 (fun y => ∏ j, if S j = Kind.zero then
            gT T (g j) (y j) * (if |y j| ≤ T ^ (δ / 3) then 1 else 0) else g j (y j))
        - (Real.log T : ℂ) ^ (n - numS S) * kOf g / (2 * Real.pi)‖
        ≤ C * Real.log T ^ (n - numS S) / Real.log T := by
  exact RS36.MainAux.lemma3_6_of_asymp hn hg hδ (RS36.gamma_power_integral hn hg)

end TwistedCorrelations.Proof
