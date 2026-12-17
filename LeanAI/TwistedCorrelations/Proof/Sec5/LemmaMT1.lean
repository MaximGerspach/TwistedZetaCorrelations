/-
  Section 5 of the paper: Lemma 5.1 [LemmaMT.1].

  Proof, following the paper (and [RS1, Lemma 3.10]).  By `Sec5.reduce_le` (with `σ ≤ 2 - δ`
  from (K2), `|ψ| ≤ M`), the sum is `Σ_σ Σ_{n : 𝓘 → [1,T]} ∏ Λ(n_i)²/n_i F_σ(log n/log T)
  + O((log T)^{2u-2})` with `F_σ(y) = ψ(X̃_{𝒮,σ}(y, m₀))`.  `F_σ` is bounded by `M` and
  `M`-Lipschitz (`X̃` is `1`-Lipschitz in `y` for the sup distance), so `Sec5.prime_sum_multi`
  gives `(log T)^{2u} ∫_{[0,1]^u} ∏ y_i F_σ(y) dy + O((log T)^{2u-1})`.  Divide by `(log T)^{2u}`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec5.Reduce
import LeanAI.TwistedCorrelations.Proof.Sec5.PNTMulti

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5.LemmaMT1Aux

theorem dist_Xtil_le {n : ℕ} (T : ℝ) (S : Fin n → Kind) (m₀ : Fin n → ℕ)
    {I J : Finset (Fin n)} (e : I ≃ J) (y z : I → ℝ) :
    dist (Xtil T S m₀ e y) (Xtil T S m₀ e z) ≤ dist y z := by
  refine (dist_pi_le_iff dist_nonneg).2 fun ℓ => ?_
  unfold Xtil
  by_cases h : ℓ ∈ I
  · simp only [h, dite_true, dist_neg_neg]
    exact dist_le_pi_dist y z _
  · by_cases h' : ℓ ∈ J
    · simp only [h, h', dite_true, dite_false]
      exact dist_le_pi_dist y z _
    · simp only [h, h', dite_false, dist_self]
      exact dist_nonneg

theorem inner_empty {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind)
    (m₀ : Fin n → ℕ) : inner T a b ψ S ∅ ∅ m₀ = ψ (X T S m₀) := by
  unfold inner
  rw [tsum_eq_single m₀]
  · simp
  · intro m hm
    have : ¬ ∀ j, j ∉ (∅ ∪ ∅ : Finset (Fin n)) → m j = m₀ j := fun h =>
      hm (funext fun j => h j (by simp))
    simp only [this, false_and, ite_false]

theorem oint_empty {n : ℕ} (T : ℝ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind)
    (m₀ : Fin n → ℕ) :
    ∑ e : (∅ : Finset (Fin n)) ≃ (∅ : Finset (Fin n)), ∫ y in Set.Icc (0 : (∅ : Finset (Fin n)) → ℝ) 1,
      ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T S m₀ e y) = ψ (X T S m₀) := by
  have hX : ∀ (e : (∅ : Finset (Fin n)) ≃ (∅ : Finset (Fin n))) y,
      Xtil T S m₀ e y = X T S m₀ := by
    intro e y; funext ℓ; simp [Xtil]
  simp only [hX]
  simp [Real.volume_Icc_pi, Measure.real]

theorem final_bound {ι : Type*} [Fintype ι] (A : ℂ) (B D : ι → ℂ) (L : ℝ) (k : ℕ)
    (hL : 1 ≤ L) (c1 c2 : ℝ) (h1 : ‖A - ∑ e, B e‖ ≤ c1 * L ^ (2 * k))
    (h2 : ∀ e, ‖B e - ((L ^ (2 * k + 2) : ℝ) : ℂ) * D e‖ ≤ c2 * L ^ (2 * k + 1)) :
    ‖1 / ((L ^ (2 * k + 2) : ℝ) : ℂ) * A - ∑ e, D e‖ ≤
      (|c1| + Fintype.card ι * |c2|) / L := by
  have hL0 : 0 < L := by linarith
  have hr : ((L ^ (2 * k + 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos hL0 _).ne'
  have hc : 1 / ((L ^ (2 * k + 2) : ℝ) : ℂ) * ((L ^ (2 * k + 2) : ℝ) : ℂ) = 1 :=
    one_div_mul_cancel hr
  have key : 1 / ((L ^ (2 * k + 2) : ℝ) : ℂ) * A - ∑ e, D e =
      1 / ((L ^ (2 * k + 2) : ℝ) : ℂ) *
        ((A - ∑ e, B e) + ∑ e, (B e - ((L ^ (2 * k + 2) : ℝ) : ℂ) * D e)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination (∑ e, D e) * hc
  have h3 : ‖(A - ∑ e, B e) + ∑ e, (B e - ((L ^ (2 * k + 2) : ℝ) : ℂ) * D e)‖ ≤
      |c1| * L ^ (2 * k) + Fintype.card ι * (|c2| * L ^ (2 * k + 1)) :=
    calc _ ≤ ‖A - ∑ e, B e‖ + ‖∑ e, (B e - ((L ^ (2 * k + 2) : ℝ) : ℂ) * D e)‖ :=
          norm_add_le _ _
      _ ≤ ‖A - ∑ e, B e‖ + ∑ e, ‖B e - ((L ^ (2 * k + 2) : ℝ) : ℂ) * D e‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ c1 * L ^ (2 * k) + ∑ _e : ι, c2 * L ^ (2 * k + 1) :=
          add_le_add h1 (Finset.sum_le_sum fun e _ => h2 e)
      _ = c1 * L ^ (2 * k) + Fintype.card ι * (c2 * L ^ (2 * k + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ |c1| * L ^ (2 * k) + Fintype.card ι * (|c2| * L ^ (2 * k + 1)) := by
          gcongr <;> exact le_abs_self _
  rw [key, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  calc 1 / L ^ (2 * k + 2) * ‖(A - ∑ e, B e) + ∑ e, (B e - ((L ^ (2 * k + 2) : ℝ) : ℂ) * D e)‖
      ≤ 1 / L ^ (2 * k + 2) *
          (|c1| * L ^ (2 * k) + Fintype.card ι * (|c2| * L ^ (2 * k + 1))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = |c1| / L ^ 2 + Fintype.card ι * |c2| / L := by
        field_simp
        ring
    _ ≤ |c1| / L + Fintype.card ι * |c2| / L := by
        gcongr
        nlinarith
    _ = (|c1| + Fintype.card ι * |c2|) / L := by ring

end TwistedCorrelations.Proof.Sec5.LemmaMT1Aux

namespace TwistedCorrelations.Proof

open Sec5.LemmaMT1Aux in
/-- **Lemma 5.1** [LemmaMT.1]: the sum over the prime powers coprime to `ab` with
`∏_{i ∈ I} m_i = ∏_{j ∈ J} m_j` becomes a sum over bijections `σ : I → J` of integrals over
`[0,1]^u`.  The other entries `m₀ j`, `j ∉ I ∪ J`, are fixed; the bound is uniform in them. -/
theorem LemmaMT_1 {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ → SuppIn σ ψ →
        numPrimeFactors a + numPrimeFactors b ≤ n →
        ∀ (S : Fin n → Kind) (I J : Finset (Fin n)), (∀ i ∈ I, S i = Kind.plus) →
          (∀ j ∈ J, S j = Kind.minus) → I.card = J.card → ∀ m₀ : Fin n → ℕ,
          ‖(1 / (Real.log T ^ (2 * I.card) : ℝ) : ℂ) *
              ∑' m : Fin n → ℕ,
                (if (∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
                    (∏ i ∈ I, m i) = (∏ j ∈ J, m j) then
                  (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
                else 0) -
            ∑ e : I ≃ J, ∫ y in Set.Icc (0 : I → ℝ) 1,
              ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T S m₀ e y)‖ ≤ C / Real.log T := by
  choose CR TR hR using fun u => Sec5.reduce_le n u
  choose CP hP using fun u => Sec5.prime_sum_multi u
  refine ⟨∑ u ∈ Finset.range (n + 1), (|CR u| * |M| + (u.factorial : ℝ) * |CP u| * |M|),
    3 + ∑ u ∈ Finset.range (n + 1), |TR u|, ?_⟩
  intro T hT ψ hψ a b σ hab hsupp hω S I J hI hJ hIJ m₀
  change ‖(1 / (Real.log T ^ (2 * I.card) : ℝ) : ℂ) * Sec5.inner T a b ψ S I J m₀ - _‖ ≤ _
  obtain ⟨u, hu⟩ : ∃ u, I.card = u := ⟨_, rfl⟩
  have hun : u ≤ n := by
    have := Finset.card_le_univ I
    simpa [hu] using this
  have hCnn : 0 ≤ ∑ u ∈ Finset.range (n + 1),
      (|CR u| * |M| + (u.factorial : ℝ) * |CP u| * |M|) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hCu : |CR u| * |M| + (u.factorial : ℝ) * |CP u| * |M| ≤ ∑ u ∈ Finset.range (n + 1),
      (|CR u| * |M| + (u.factorial : ℝ) * |CP u| * |M|) :=
    Finset.single_le_sum (f := fun u => |CR u| * |M| + (u.factorial : ℝ) * |CP u| * |M|)
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  have hTsum : |TR u| ≤ ∑ u ∈ Finset.range (n + 1), |TR u| :=
    Finset.single_le_sum (f := fun u => |TR u|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hTR : TR u ≤ T := by
    have := le_abs_self (TR u)
    have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun u _ => abs_nonneg (TR u)
    linarith
  have hT3 : 3 ≤ T := by
    have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun u _ => abs_nonneg (TR u)
    linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < Real.log T := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hψ.1 0)
  have hb : 0 < b := hab.b_pos
  have ha : 0 < a := lt_of_lt_of_le hab.b_pos hab.b_le_a
  have hσ2 : σ ≤ 2 := by
    have h1 := hab.k2
    unfold K2 at h1
    have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by
      have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast this
    have : 0 ≤ Real.log ((a : ℝ) * b) / Real.log T :=
      div_nonneg (Real.log_nonneg hab1) hL0.le
    linarith
  rw [hu]
  rcases Nat.eq_zero_or_pos u with h0 | hpos
  · subst h0
    have hI0 : I = ∅ := Finset.card_eq_zero.1 hu
    have hJ0 : J = ∅ := Finset.card_eq_zero.1 (hIJ ▸ hu)
    subst hI0 hJ0
    rw [inner_empty, oint_empty]
    simp only [mul_zero, pow_zero, div_one, Complex.ofReal_one, one_mul, sub_self, norm_zero]
    positivity
  -- the main case `u ≥ 1`
  set L := Real.log T with hLdef
  have hred := hR u T hTR ψ M σ hψ.1 hσ2 hsupp a b ha hb hω S I J hI hJ hu (hIJ ▸ hu) m₀
  have hpr : ∀ e : I ≃ J, ‖∑ y ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 ⌊T⌋₊),
        ((∏ i, vonMangoldt (y i) ^ 2 / y i : ℝ) : ℂ) *
          ψ (Xtil T S m₀ e (fun i => Real.log (y i) / Real.log T)) -
      ((L ^ (2 * u) : ℝ) : ℂ) *
        ∫ y in Set.Icc (0 : I → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T S m₀ e y)‖ ≤
      CP u * M * L ^ (2 * u - 1) := by
    intro e
    refine hP u T (by linarith) I (by simp [hu]) (fun y => ψ (Xtil T S m₀ e y)) M
      (fun y => hψ.1 _) (fun y z => ?_)
    calc ‖ψ (Xtil T S m₀ e y) - ψ (Xtil T S m₀ e z)‖
        ≤ M * dist (Xtil T S m₀ e y) (Xtil T S m₀ e z) := hψ.2 _ _
      _ ≤ M * dist y z := mul_le_mul_of_nonneg_left (dist_Xtil_le T S m₀ e y z) hM
  have hcard : Fintype.card (I ≃ J) = u.factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hIJ])), Fintype.card_coe, hu]
  obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, by omega⟩
  have e0 : 2 * (k + 1) = 2 * k + 2 := by ring
  have e1 : 2 * (k + 1) - 2 = 2 * k := by omega
  have e2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e1] at hred
  simp only [e0] at hpr
  rw [e0]
  refine (final_bound _ _ _ L k hL1 (CR (k + 1) * M) (CP (k + 1) * M) hred hpr).trans ?_
  rw [hcard, abs_mul, abs_mul]
  gcongr
  linarith

end TwistedCorrelations.Proof
