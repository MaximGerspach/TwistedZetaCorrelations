/-
  Corollary 1.3: removing the phases.  In the form `Φ_c(chiS …)` the phases of `Λ_y` and `q^{(z)}`
  are the block sums `t` and the shift `φ^{(q)}(ξ) = φ(ξ + L/n)`.  Since `φ` is Lipschitz and the
  integration in `fiberInt` runs over the free coordinates of points of `supp φ` (or of its shift by
  `L/n`), which lie in a fixed box, removing both changes `fiberInt` by `O(Σ |t_P| + |L|)`.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor

namespace ShiftAux

open P52

/-- A function on `ℝ^ι` vanishing outside the box `[-R, R]^ι` and bounded by `C` has integral at
most `C (2R+1)^n` when `|ι| ≤ n`. -/
lemma norm_integral_le_box {ι : Type*} [Fintype ι] {n : ℕ} (hι : Fintype.card ι ≤ n)
    (f : (ι → ℝ) → ℂ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (h0 : ∀ v, f v ≠ 0 → ∀ i, |v i| ≤ R) (hb : ∀ v, ‖f v‖ ≤ C) :
    ‖∫ v, f v‖ ≤ C * (2 * R + 1) ^ n := by
  have hs : ∀ v, v ∉ Metric.closedBall (0 : ι → ℝ) R → f v = 0 := by
    intro v hv
    by_contra h
    apply hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    rw [Real.norm_eq_abs]
    exact h0 v h i
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  have hvol : volume (Metric.closedBall (0 : ι → ℝ) R) < ⊤ := by
    rw [Real.volume_pi_closedBall _ hR]
    exact ENNReal.ofReal_lt_top
  refine (norm_setIntegral_le_of_norm_le_const hvol fun v _ => hb v).trans ?_
  rw [measureReal_def, Real.volume_pi_closedBall _ hR, ENNReal.toReal_ofReal (by positivity)]
  gcongr
  calc (2 * R) ^ Fintype.card ι ≤ (2 * R + 1) ^ Fintype.card ι := by gcongr; linarith
    _ ≤ (2 * R + 1) ^ n := pow_le_pow_right₀ (by linarith) hι

/-- A continuous function on `ℝ^ι` vanishing outside the box `[-R, R]^ι` is integrable. -/
lemma integrable_of_box {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℂ) (hf : Continuous f) {R : ℝ}
    (hR : 0 ≤ R) (h0 : ∀ v, f v ≠ 0 → ∀ i, |v i| ≤ R) : Integrable f := by
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ι → ℝ) R) fun v hv => ?_)
  by_contra h
  apply hv
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs]
  exact h0 v h i

/-- The support of a test function lies in a box. -/
lemma supp_bound {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y, φ y ≠ 0 → ∀ j, |y j| ≤ R := by
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  refine ⟨max R 0, le_max_right _ _, fun y hy j => ?_⟩
  have := hR (subset_tsupport _ hy)
  rw [Metric.mem_closedBall, dist_zero_right] at this
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm y j).trans (this.trans (le_max_left _ _))

lemma card_free_le {n : ℕ} (S : Finset (Finset (Fin n))) :
    Fintype.card {ℓ // IsFree S ℓ} ≤ n := by
  simpa using Fintype.card_subtype_le (IsFree S)

/-- The integrand of `fiberInt` vanishes outside the box of the support of `ψ`. -/
lemma fiberPt_box {n : ℕ} {ψ : (Fin n → ℝ) → ℂ} {R : ℝ} (hR : ∀ y, ψ y ≠ 0 → ∀ j, |y j| ≤ R)
    (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (v : {ℓ // IsFree S ℓ} → ℝ) (hv : ψ (fiberPt S t w v) ≠ 0) (u : {ℓ // IsFree S ℓ}) :
    |v u| ≤ R := by
  have := hR _ hv u.1
  rwa [Fubini.fiberPt_of_isFree u.2] at this

lemma abs_div_n_le {n : ℕ} (x : ℝ) : |x / n| ≤ |x| := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)

/-- Changing the block sums from `0` to `t` and translating by `c` moves each coordinate of
`fiberPt` by at most `Σ_P |t_P| + |c|`. -/
lemma abs_fiberPt_sub_le {n : ℕ} (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ)
    (w : Fin n → ℝ) (v : {ℓ // IsFree S ℓ} → ℝ) (c : ℝ) (ℓ : Fin n) :
    |fiberPt S t w v ℓ + c - fiberPt S (fun _ => 0) w v ℓ| ≤ ∑ P ∈ S, |t P| + |c| := by
  have hS : 0 ≤ ∑ P ∈ S, |t P| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold fiberPt
  split_ifs with h1 h2
  · simp only [add_sub_cancel_left]
    linarith
  · have : (∑ P ∈ S.filter (ℓ ∈ ·),
          (t P - ∑ u : {ℓ // IsFree S ℓ}, if u.1 ∈ P then v u else 0)) + c -
        ∑ P ∈ S.filter (ℓ ∈ ·), ((0 : ℝ) - ∑ u : {ℓ // IsFree S ℓ}, if u.1 ∈ P then v u else 0) =
        ∑ P ∈ S.filter (ℓ ∈ ·), t P + c := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const_zero]
      ring
    rw [this]
    calc |∑ P ∈ S.filter (ℓ ∈ ·), t P + c| ≤ |∑ P ∈ S.filter (ℓ ∈ ·), t P| + |c| :=
          abs_add_le _ _
      _ ≤ ∑ P ∈ S.filter (ℓ ∈ ·), |t P| + |c| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P ∈ S, |t P| + |c| := by
          gcongr
          exact Finset.filter_subset (ℓ ∈ ·) S
  · simp only [add_sub_cancel_left]
    linarith

end ShiftAux

open P52 ShiftAux

theorem fiberInt_shift_le {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (T q : ℝ),
      |L T q| ≤ 2 → ∀ w : Fin n → ℝ,
        ‖fiberInt S t (phiShift T q φ) w - fiberInt S (fun _ => 0) φ w‖ ≤
          K * (∑ P ∈ S, |t P| + |L T q|) := by
  obtain ⟨R, hR0, hR⟩ := supp_bound hφ
  obtain ⟨Lip, hLip⟩ := hφ.1.lipschitzWith_of_hasCompactSupport hφ.2 (by simp)
  refine ⟨(Lip : ℝ) * (2 * (R + 2) + 1) ^ n, by positivity, fun S t T q hL w => ?_⟩
  have hc : |L T q / n| ≤ |L T q| := abs_div_n_le _
  have hR2 : ∀ y, phiShift T q φ y ≠ 0 → ∀ j, |y j| ≤ R + 2 := by
    intro y hy j
    have h1 := abs_le.1 (hR _ hy j)
    have h2 := abs_le.1 (hc.trans hL)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hE : 0 ≤ ∑ P ∈ S, |t P| + |L T q| := by positivity
  have hint1 : Integrable fun v => phiShift T q φ (fiberPt S t w v) :=
    integrable_of_box _ ((isTest_phiShift hφ T q).1.continuous.comp (Fubini.continuous_fiberPt S t w))
      (by linarith) (fiberPt_box hR2 S t w)
  have hint2 : Integrable fun v => φ (fiberPt S (fun _ => 0) w v) :=
    integrable_of_box _ (hφ.1.continuous.comp (Fubini.continuous_fiberPt S _ w)) hR0
      (fiberPt_box hR S _ w)
  rw [fiberInt, fiberInt, ← integral_sub hint1 hint2]
  have key := norm_integral_le_box (card_free_le S)
    (fun v => phiShift T q φ (fiberPt S t w v) - φ (fiberPt S (fun _ => 0) w v))
    (R := R + 2) (C := Lip * (∑ P ∈ S, |t P| + |L T q|)) (by linarith) (by positivity)
    (fun v hv u => by
      by_cases h : phiShift T q φ (fiberPt S t w v) = 0
      · have h' : φ (fiberPt S (fun _ => 0) w v) ≠ 0 := by
          intro h'
          apply hv
          simp only [h, h', sub_zero]
        exact (fiberPt_box hR S _ w v h' u).trans (by linarith)
      · exact fiberPt_box hR2 S t w v h u)
    (fun v => by
      simp only [phiShift]
      rw [← dist_eq_norm]
      refine (hLip.dist_le_mul _ _).trans ?_
      gcongr
      refine (dist_pi_le_iff hE).2 fun ℓ => ?_
      rw [Real.dist_eq]
      exact (abs_fiberPt_sub_le S t w v _ ℓ).trans (by linarith))
  refine key.trans (le_of_eq ?_)
  ring

/-- `fiberInt` of a test function is bounded, uniformly in the blocks and block sums. -/
theorem fiberInt_bound {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ),
      ‖fiberInt S t φ w‖ ≤ K := by
  obtain ⟨R, hR0, hR⟩ := supp_bound hφ
  obtain ⟨M, hM⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max M 0 * (2 * R + 1) ^ n, by positivity, fun S t w => ?_⟩
  exact norm_integral_le_box (card_free_le S) _ hR0 hM0 (fiberPt_box hR S t w)
    fun v => (hM _).trans (le_max_left _ _)

theorem suppIn_of_phiShift {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} {T q σ : ℝ}
    (h : SuppIn σ (phiShift T q φ)) : SuppIn (σ + |L T q|) φ := by
  intro ξ hξ
  have h1 : phiShift T q φ (fun j => ξ j - L T q / n) ≠ 0 := by
    simpa [phiShift] using hξ
  have h2 := h _ h1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc ∑ j, |ξ j| ≤ ∑ j : Fin n, (|ξ j - L T q / n| + |L T q| / n) :=
        Finset.sum_le_sum fun j _ => by
          have := abs_add_le (ξ j - L T q / n) (L T q / n)
          rw [sub_add_cancel, abs_div, Nat.abs_cast] at this
          exact this
    _ = ∑ j : Fin n, |ξ j - L T q / n| + |L T q| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hn']
    _ ≤ σ + |L T q| := by linarith

end TwistedCorrelations.Proof.Cor
