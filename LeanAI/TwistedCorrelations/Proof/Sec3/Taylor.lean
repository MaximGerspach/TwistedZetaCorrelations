/-
  Section 3 of the paper, proof of [Prop3.1++]: the diagonal terms `Ã_𝒮(m)`, `bM = aN`.

  (1apr.3): substitute `ξ = y/(T log T) + X_𝒮(m)` (`Sec3.intDelta_affine` with
  `c = 1/(T log T)`, `d = X_𝒮(m)`; `Σ_j X_j = -log(M/N)/log T = -L` because `M/N = a/b = q`).
  Then `y_i = ξ_i T log T ± T log m_i` on `𝒮±` and `y_ℓ = ξ_ℓ T log T` on `𝒮₀`, and
  `Ã_𝒮(m) = T^n (T log T)^{1-n} ∫_{Σy = 0} ψ(X_𝒮(m) + y/(T log T)) ∏_{𝒮±} g_i(y_i)
  ∏_{𝒮₀} g_{ℓ,T}(y_ℓ) 1(|y_ℓ| ≤ T^{δ/3}) dy`.
  Taylor expansion: `ψ` is `M`-Lipschitz, and on the support `|y_j| ≤ max(R, T^{δ/3})`, so
  `|ψ(X + y/(T log T)) - ψ(X)| ≤ M max(R, T^{δ/3})/(T log T)`.  The remaining integral of
  `∏ |g_i| ∏ |g_{ℓ,T}|` is `≪ (log T)^{2n-1}` (`RS_Lemma3_1`, `Sec3.norm_intDelta_le_sum`).
  This gives `Ã_𝒮(m) = T (log T)^{1-n} ψ(X_𝒮(m)) I_𝒮 + O(T^{δ/3} (log T)^n)`, where `I_𝒮` is
  the integral of [RS1, Lemma 3.6] (`Ival`).
  Both sides vanish unless `MN ≪ T^σ`: if `ψ(X_𝒮(m)) ≠ 0` then `Σ_{𝒮±} log m_j ≤ σ log T`,
  and if `Ã_𝒮(m) ≠ 0` this is `Sec3.Lemma3_2_til`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec3.Hyper
import LeanAI.TwistedCorrelations.Proof.Sec3.Support

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec3

/-- The integral of [RS1, Lemma 3.6]:
`∫_{Σy = 0} ∏_{j ∈ 𝒮±} g_j(y_j) ∏_{ℓ ∈ 𝒮₀} g_{ℓ,T}(y_ℓ) 1(|y_ℓ| ≤ T^{δ/3}) dy`
(the integral in `RS_Lemma3_6`). -/
def Ival {n : ℕ} (T δ : ℝ) (g : Fin n → ℝ → ℂ) (S : Fin n → Kind) : ℂ :=
  intDelta n 0 fun y => ∏ j, if S j = Kind.zero then
    gT T (g j) (y j) * (if |y j| ≤ T ^ (δ / 3) then 1 else 0) else g j (y j)

namespace TaylorAux

/-- One factor of the integrand of `Ival`. -/
def fac (T δ : ℝ) (h : ℝ → ℂ) (s : Kind) (x : ℝ) : ℂ :=
  if s = Kind.zero then gT T h x * (if |x| ≤ T ^ (δ / 3) then 1 else 0) else h x

theorem fac_of_ne {T δ : ℝ} {h : ℝ → ℂ} {s : Kind} (hs : s ≠ Kind.zero) (x : ℝ) :
    fac T δ h s x = h x := by
  simp [fac, hs]

theorem measurable_fac {h : ℝ → ℂ} (hh : Continuous h) (T δ : ℝ) (s : Kind) :
    Measurable (fac T δ h s) := by
  by_cases hs : s = Kind.zero
  · subst hs
    exact (Expand2.continuous_gT T h).measurable.mul
      (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const measurable_const)
  · rw [show fac T δ h s = h from funext (fac_of_ne hs)]
    exact hh.measurable

theorem norm_fac_le_gT {T δ : ℝ} {h : ℝ → ℂ} {s : Kind} (hs : s = Kind.zero) (x : ℝ) :
    ‖fac T δ h s x‖ ≤ ‖gT T h x‖ := by
  simp only [fac, hs, ↓reduceIte, norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  split_ifs <;> simp

theorem norm_fac_le {T δ B : ℝ} {h : ℝ → ℂ} (s : Kind) (h1 : ∀ x, ‖gT T h x‖ ≤ B)
    (h2 : ∀ x, ‖h x‖ ≤ B) (x : ℝ) : ‖fac T δ h s x‖ ≤ B := by
  by_cases hs : s = Kind.zero
  · exact (norm_fac_le_gT hs x).trans (h1 x)
  · rw [fac_of_ne hs]; exact h2 x

theorem integrable_fac {T δ : ℝ} {h : ℝ → ℂ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hgT : Integrable (gT T h)) (s : Kind) : Integrable (fac T δ h s) := by
  by_cases hs : s = Kind.zero
  · exact hgT.mono (measurable_fac hh T δ s).aestronglyMeasurable
      (ae_of_all _ fun x => norm_fac_le_gT hs x)
  · have : fac T δ h s = h := funext (fac_of_ne hs)
    rw [this]; exact hh.integrable_of_hasCompactSupport hc

theorem integral_norm_fac_le {T δ B : ℝ} {h : ℝ → ℂ} (hh : Continuous h)
    (hc : HasCompactSupport h) (hgT : Integrable (gT T h)) (s : Kind)
    (h1 : ∫ x, ‖gT T h x‖ ≤ B) (h2 : ∫ x, ‖h x‖ ≤ B) : ∫ x, ‖fac T δ h s x‖ ≤ B := by
  by_cases hs : s = Kind.zero
  · refine le_trans (integral_mono (integrable_fac hh hc hgT s).norm hgT.norm
      fun x => norm_fac_le_gT hs x) h1
  · have : fac T δ h s = h := funext (fac_of_ne hs)
    rw [this]; exact h2

theorem abs_le_of_fac_ne {T δ R : ℝ} {h : ℝ → ℂ} (hR : ∀ x, h x ≠ 0 → |x| ≤ R)
    (hT : 1 ≤ T ^ (δ / 3)) {s : Kind} {x : ℝ} (hx : fac T δ h s x ≠ 0) :
    |x| ≤ max R 1 * T ^ (δ / 3) := by
  by_cases hs : s = Kind.zero
  · have h1 : |x| ≤ T ^ (δ / 3) := by
      by_contra h'
      simp [fac, hs, h'] at hx
    exact h1.trans (le_mul_of_one_le_left (by linarith) (le_max_right _ _))
  · rw [fac_of_ne hs] at hx
    exact (hR x hx).trans ((le_max_left _ _).trans
      (le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _)) hT))

/-- The substitution `ξ = y/(T log T) + X_𝒮(m)` in one factor. -/
theorem kern_cut_affine {T : ℝ} (hT : 0 < T) (hℓ : 0 < Real.log T) (δ : ℝ) (h : ℝ → ℂ)
    (s : Kind) (mj : ℕ) (y : ℝ) :
    kern T h s mj ((T * Real.log T)⁻¹ * y + X1 T s mj) *
      cut T δ s ((T * Real.log T)⁻¹ * y + X1 T s mj) = fac T δ h s y := by
  have key : ∀ e : ℝ, ((T * Real.log T)⁻¹ * y + e) * T * Real.log T =
      y + e * T * Real.log T := by
    intro e; field_simp
  have key0 : (T * Real.log T)⁻¹ * y * T * Real.log T = y := by field_simp
  cases s with
  | plus =>
    simp only [kern, cut, X1, fac, key, mul_one]
    simp only [reduceCtorEq, ↓reduceIte]
    congr 1; field_simp; ring
  | minus =>
    simp only [kern, cut, X1, fac, key, mul_one]
    simp only [reduceCtorEq, ↓reduceIte]
    congr 1; field_simp; ring
  | zero =>
    simp only [kern, cut, X1, fac, add_zero, key0, ↓reduceIte]

theorem log_prod_filter {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) {κ : Kind}
    (hκ : κ ≠ Kind.zero) (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) :
    Real.log ((∏ j ∈ Finset.univ.filter (fun j => S j = κ), m j : ℕ) : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j => S j = κ), Real.log (m j) := by
  rw [Nat.cast_prod, Real.log_prod]
  intro j hj
  rw [Finset.mem_filter] at hj
  have := hm j (hj.2 ▸ hκ)
  exact_mod_cast this.ne'

theorem sum_X {n : ℕ} (T : ℝ) (S : Fin n → Kind) (m : Fin n → ℕ)
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) :
    ∑ j, X T S m j = (Real.log (Nm S m) - Real.log (Mp S m)) / Real.log T := by
  rw [Nm, Mp, log_prod_filter S m (by decide) hm, log_prod_filter S m (by decide) hm,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [X]
  cases S j <;> simp [X1, neg_div]

theorem sum_abs_X {n : ℕ} {T : ℝ} (hT : 0 < Real.log T) (S : Fin n → Kind) (m : Fin n → ℕ)
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) :
    ∑ j, |X T S m j| = (Real.log (Mp S m) + Real.log (Nm S m)) / Real.log T := by
  rw [Nm, Mp, log_prod_filter S m (by decide) hm, log_prod_filter S m (by decide) hm,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [X]
  cases S j <;>
    simp [X1, abs_div, abs_of_pos hT, abs_of_nonneg (Real.log_natCast_nonneg _)]

theorem Mp_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) : 0 < Mp S m :=
  Finset.prod_pos fun j hj => hm j (by rw [(Finset.mem_filter.1 hj).2]; decide)

theorem Nm_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) : 0 < Nm S m :=
  Finset.prod_pos fun j hj => hm j (by rw [(Finset.mem_filter.1 hj).2]; decide)

end TaylorAux

open TaylorAux in
/-- (1apr.3) with the Taylor expansion: for `bM = aN`,
`Ã_𝒮(m) = T (log T)^{1-n} ψ(X_𝒮(m)) I_𝒮 + O(T^{δ/3} (log T)^n)`, and both sides vanish
unless `MN ≪ T^σ`. -/
theorem Atil_diag {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 2) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ → ∀ σ, SuppIn σ ψ →
      ∀ (a b : ℕ), 0 < b → b ≤ a → ∀ (S : Fin n → Kind) (m : Fin n → ℕ),
        (∀ j, S j ≠ Kind.zero → 0 < m j) → b * Mp S m = a * Nm S m →
          ‖Atil T ((a : ℝ) / b) δ ψ g S m -
              (T : ℂ) / (Real.log T : ℂ) ^ (n - 1) * ψ (X T S m) * Ival T δ g S‖ ≤
            if (Mp S m : ℝ) * Nm S m ≤ C * T ^ σ then C * T ^ (δ / 3) * Real.log T ^ n
            else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  choose Cg hCg using fun j => RS_Lemma3_1 (hg j).1 (hg j).2
  choose Gb hGb using fun j => (hg j).1.continuous.bounded_above_of_compact_support (hg j).2
  obtain ⟨C₂, -, hC₂⟩ := Lemma3_2_til (Nat.succ_pos k) hg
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
  refine ⟨max (max 1 C₂) (|M| * max R 1 * D ^ (k + 1)), 3, ?_⟩
  intro T hT ψ hψ σ hσ a b hb hba S m hm hMN
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hℓ1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have hℓ0 : 0 < Real.log T := by linarith
  have hTδ : 1 ≤ T ^ (δ / 3) := Real.one_le_rpow hT1.le (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hψ.1 0)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have ha0 : (0 : ℝ) < a := by exact_mod_cast hb.trans_le hba
  have hq : (1 : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ hb0, one_mul]; exact_mod_cast hba
  have hMp : (0 : ℝ) < Mp S m := by exact_mod_cast Mp_pos hm
  have hNm : (0 : ℝ) < Nm S m := by exact_mod_cast Nm_pos hm
  simp only [Nat.add_sub_cancel]
  split_ifs with hMNle
  · set ℓ := Real.log T with hℓdef
    set c : ℝ := (T * ℓ)⁻¹ with hc_def
    have hc : 0 < c := inv_pos.2 (mul_pos hT0 hℓ0)
    set d : Fin (k + 1) → ℝ := X T S m with hd_def
    have hd : ∑ j, d j = -L T ((a : ℝ) / b) := by
      have hab : Real.log b + Real.log (Mp S m) = Real.log a + Real.log (Nm S m) := by
        rw [← Real.log_mul hb0.ne' hMp.ne', ← Real.log_mul ha0.ne' hNm.ne']
        congr 1; exact_mod_cast hMN
      rw [hd_def, sum_X T S m hm, L, Real.log_div ha0.ne' hb0.ne', ← neg_div]
      congr 1; linarith
    set f : (Fin (k + 1) → ℝ) → ℂ := fun y => ∏ j, fac T δ (g j) (S j) (y j) with hf_def
    have hAeq : Atil T ((a : ℝ) / b) δ ψ g S m = (T : ℂ) / (ℓ : ℂ) ^ k *
        intDelta (k + 1) 0 (fun y => ψ (fun j => c * y j + d j) * f y) := by
      rw [Atil, intDelta_affine (L T ((a : ℝ) / b)) c hc d hd, ← mul_assoc]
      congr 1
      · have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
        have : (T : ℂ) ≠ 0 := by exact_mod_cast hT0.ne'
        rw [hc_def]; push_cast
        simp only [mul_inv, mul_pow, inv_pow]
        field_simp
        ring
      · congr 1; funext y; congr 1
        exact Finset.prod_congr rfl fun j _ => kern_cut_affine hT0 hℓ0 δ (g j) (S j) (m j) (y j)
    -- bounds for the factors
    have hfac_bd : ∀ j x, ‖fac T δ (g j) (S j) x‖ ≤ D * ℓ := fun j x =>
      norm_fac_le (S j)
        (fun x => ((hCg j T hT2).1 x).trans (mul_le_mul_of_nonneg_right (hCgD j) hℓ0.le))
        (fun x => (hGb j x).trans ((hGbD j).trans (le_mul_of_one_le_right hD0 hℓ1))) x
    have hfac_int : ∀ j, Integrable (fac T δ (g j) (S j)) := fun j =>
      integrable_fac (hg j).1.continuous (hg j).2 (hCg j T hT2).2.2.2.1 (S j)
    have hfac_I : ∀ j, ∫ x, ‖fac T δ (g j) (S j) x‖ ≤ D * ℓ ^ 2 := fun j =>
      integral_norm_fac_le (hg j).1.continuous (hg j).2 (hCg j T hT2).2.2.2.1 (S j)
        ((hCg j T hT2).2.2.2.2.trans (mul_le_mul_of_nonneg_right (hCgD j) (sq_nonneg _)))
        ((hIgD j).trans (le_mul_of_one_le_right hD0 (one_le_pow₀ hℓ1)))
    -- integrability on the hyperplane
    have hint_f : Integrable fun u : Fin k → ℝ => f (Expand2.hyp 0 u) := by
      have hprod : Integrable (fun u : Fin k → ℝ =>
          ∏ i : Fin k, fac T δ (g i.succ) (S i.succ) (u i)) :=
        Integrable.fintype_prod (f := fun i : Fin k => fac T δ (g i.succ) (S i.succ))
          fun i => hfac_int i.succ
      have heq : (fun u : Fin k → ℝ => f (Expand2.hyp 0 u)) = fun u =>
          fac T δ (g 0) (S 0) (Expand2.hyp 0 u 0) *
            ∏ i : Fin k, fac T δ (g i.succ) (S i.succ) (u i) := by
        funext u; simp only [hf_def, Fin.prod_univ_succ, Expand2.hyp, Fin.cons_succ]
      rw [heq]
      exact hprod.bdd_mul (c := D * ℓ)
        ((measurable_fac (hg 0).1.continuous T δ (S 0)).comp
          ((measurable_pi_apply 0).comp (Expand2.continuous_hyp 0).measurable)).aestronglyMeasurable
        (ae_of_all _ fun u => hfac_bd 0 _)
    have hψc : Continuous fun u : Fin k → ℝ => ψ (fun j => c * Expand2.hyp 0 u j + d j) :=
      (Expand2.continuous_of_tame hψ).comp (continuous_pi fun j =>
        (continuous_const.mul ((continuous_apply j).comp (Expand2.continuous_hyp 0))).add
          continuous_const)
    have hint_ψf : Integrable fun u : Fin k → ℝ =>
        ψ (fun j => c * Expand2.hyp 0 u j + d j) * f (Expand2.hyp 0 u) :=
      hint_f.bdd_mul (c := M) hψc.aestronglyMeasurable (ae_of_all _ fun u => hψ.1 _)
    have hlin : intDelta (k + 1) 0 (fun y => ψ (fun j => c * y j + d j) * f y) -
        ψ d * intDelta (k + 1) 0 f =
          intDelta (k + 1) 0 (fun y => (ψ (fun j => c * y j + d j) - ψ d) * f y) := by
      simp only [Expand2.intDelta_succ]
      rw [← integral_const_mul, ← integral_sub hint_ψf (hint_f.const_mul _)]
      congr 1; funext u; ring
    have hdiff : Atil T ((a : ℝ) / b) δ ψ g S m - (T : ℂ) / (ℓ : ℂ) ^ k * ψ d * Ival T δ g S =
        (T : ℂ) / (ℓ : ℂ) ^ k *
          intDelta (k + 1) 0 (fun y => (ψ (fun j => c * y j + d j) - ψ d) * f y) := by
      rw [hAeq, ← hlin, show Ival T δ g S = intDelta (k + 1) 0 f from rfl]; ring
    rw [hdiff]
    -- the Taylor bound on the support
    set K := max R 1 * T ^ (δ / 3) with hK_def
    have hK0 : 0 ≤ K :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg hT0.le _)
    have hB0 : 0 ≤ M * c * K * (D * ℓ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hM0 hc.le) hK0) (mul_nonneg hD0 hℓ0.le)
    have hF : ∀ ξ : Fin (k + 1) → ℝ, ‖(ψ (fun j => c * ξ j + d j) - ψ d) * f ξ‖ ≤
        M * c * K * (D * ℓ) * ∏ j ∈ Finset.univ.erase 0, ‖fac T δ (g j) (S j) (ξ j)‖ := by
      intro ξ
      by_cases h0 : ∀ j, fac T δ (g j) (S j) (ξ j) ≠ 0
      · have hdist : dist (fun j => c * ξ j + d j) d ≤ c * K := by
          refine (dist_pi_le_iff (mul_nonneg hc.le hK0)).2 fun j => ?_
          rw [Real.dist_eq, add_sub_cancel_right, abs_mul, abs_of_pos hc]
          exact mul_le_mul_of_nonneg_left (abs_le_of_fac_ne (hR j) hTδ (h0 j)) hc.le
        have hψd : ‖ψ (fun j => c * ξ j + d j) - ψ d‖ ≤ M * (c * K) :=
          (hψ.2 _ _).trans (mul_le_mul_of_nonneg_left hdist hM0)
        rw [norm_mul, hf_def, norm_prod,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))]
        calc _ ≤ (M * (c * K)) *
              ((D * ℓ) * ∏ j ∈ Finset.univ.erase 0, ‖fac T δ (g j) (S j) (ξ j)‖) :=
              mul_le_mul hψd (mul_le_mul_of_nonneg_right (hfac_bd 0 _)
                (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
                (mul_nonneg hM0 (mul_nonneg hc.le hK0))
          _ = _ := by ring
      · push Not at h0
        obtain ⟨j, hj⟩ := h0
        have : f ξ = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hj
        rw [this, mul_zero, norm_zero]
        exact mul_nonneg hB0 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    have hbound := norm_intDelta_le_sum (k := k) (L := 0)
      (F := fun y => (ψ (fun j => c * y j + d j) - ψ d) * f y) ({()} : Finset Unit)
      (fun _ => 0) (fun _ => M * c * K * (D * ℓ)) (fun _ j x => ‖fac T δ (g j) (S j) x‖)
      (fun _ => hB0) (fun _ _ _ => norm_nonneg _)
      (fun _ j => (measurable_fac (hg j).1.continuous T δ (S j)).norm)
      (fun _ j => (hfac_int j).norm) (fun ξ _ => by simpa using hF ξ)
    rw [Finset.sum_singleton] at hbound
    have hP : ∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), ∫ x, ‖fac T δ (g j) (S j) x‖ ≤
        (D * ℓ ^ 2) ^ k := by
      calc _ ≤ ∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), (D * ℓ ^ 2) :=
            Finset.prod_le_prod (fun j _ => integral_nonneg fun _ => norm_nonneg _)
              (fun j _ => hfac_I j)
        _ = _ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel]
    have hnorm : ‖(T : ℂ) / (ℓ : ℂ) ^ k‖ = T / ℓ ^ k := by
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hT0.le,
        Real.norm_of_nonneg hℓ0.le]
    have hC : |M| * max R 1 * D ^ (k + 1) ≤ max (max 1 C₂) (|M| * max R 1 * D ^ (k + 1)) :=
      le_max_right _ _
    rw [norm_mul, hnorm]
    calc T / ℓ ^ k * ‖intDelta (k + 1) 0
            (fun y => (ψ (fun j => c * y j + d j) - ψ d) * f y)‖
        ≤ T / ℓ ^ k * (M * c * K * (D * ℓ) * (D * ℓ ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hP hB0))
            (by positivity)
      _ = M * K * D ^ (k + 1) * ℓ ^ k := by
          rw [hc_def]; field_simp; ring
      _ ≤ |M| * K * D ^ (k + 1) * ℓ ^ (k + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_abs_self M) hK0) (pow_nonneg hD0 _)) (pow_le_pow_right₀ hℓ1 (Nat.le_succ k))
            (pow_nonneg hℓ0.le _) (mul_nonneg (mul_nonneg (abs_nonneg M) hK0) (pow_nonneg hD0 _))
      _ = (|M| * max R 1 * D ^ (k + 1)) * T ^ (δ / 3) * ℓ ^ (k + 1) := by
          rw [hK_def]; ring
      _ ≤ _ := by
          gcongr
  · -- both terms vanish
    have hψX : ψ (X T S m) = 0 := by
      by_contra h
      have h1 := hσ _ h
      rw [sum_abs_X hℓ0 S m hm, div_le_iff₀ hℓ0] at h1
      apply hMNle
      have : (Mp S m : ℝ) * Nm S m ≤ T ^ σ := by
        rw [Real.le_rpow_iff_log_le (mul_pos hMp hNm) hT0, Real.log_mul hMp.ne' hNm.ne']
        linarith
      exact this.trans (le_mul_of_one_le_left (Real.rpow_nonneg hT0.le _)
        ((le_max_left _ _).trans (le_max_left _ _)))
    have hA : Atil T ((a : ℝ) / b) δ ψ g S m = 0 := by
      by_contra h
      have := (hC₂ T hT1 _ hq δ σ ψ hσ S m hm h).2
      exact hMNle (this.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hT0.le _)))
    rw [hA, hψX]; simp

end TwistedCorrelations.Proof.Sec3
