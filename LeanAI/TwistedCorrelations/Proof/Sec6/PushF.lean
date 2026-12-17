/-
  Section 6 of the paper: the functions `φ_F` and `φ_F^{(q)}` of the block sums.
-/
import LeanAI.TwistedCorrelations.Proof.Sec6.Basic
import LeanAI.TwistedCorrelations.Proof.P52.Smooth

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace PushF

open RS41 RS41.Pairs

variable {n : ℕ} {F : Partn n}

/-- The value `t_P` at the block of `ℓ` is `ξ` at the number of that block. -/
lemma tOf_part (ξ : Fin F.parts.card → ℝ) (ℓ : Fin n) : tOf F ξ (F.part ℓ) = ξ (idx F ℓ) := by
  rw [tOf, dite_eq_left (F.part_mem.2 (Finset.mem_univ ℓ))]
  rfl

/-- The point `fiberPt` of `φ_F`, coordinate by coordinate: a free coordinate is the variable,
the smallest element of block `j` is `ξ_j` minus the other variables of the block. -/
lemma fiberPt_eq (ξ : Fin F.parts.card → ℝ) (v : Free F → ℝ) (ℓ : Fin n) :
    fiberPt F.parts (tOf F ξ) 0 v ℓ =
      if h : IsFree F.parts ℓ then v ⟨ℓ, h⟩
      else ξ (idx F ℓ) - ∑ u : Free F, if u.1 ∈ F.part ℓ then v u else 0 := by
  by_cases h : IsFree F.parts ℓ
  · rw [dite_eq_left h]
    exact fiberPt_free F _ 0 v ⟨ℓ, h⟩
  · rw [dite_eq_right h, fiberPt_not_free F _ 0 v h, tOf_part]

/-- The block sums of the point `fiberPt` of `φ_F` are `ξ`. -/
lemma bsum_fiberPt_tOf (ξ : Fin F.parts.card → ℝ) (v : Free F → ℝ) (j : Fin F.parts.card) :
    bsum (blk F j) (fiberPt F.parts (tOf F ξ) 0 v) = ξ j := by
  rw [bsum_fiberPt F _ _ _ (blk_mem j), tOf_blk]

/-- `pushF` as an integral over the free coordinates. -/
lemma pushF_eq' (ψ : (Fin n → ℝ) → ℂ) (ξ : Fin F.parts.card → ℝ) :
    pushF F ψ ξ = ∫ v : Free F → ℝ, ψ (fiberPt F.parts (tOf F ξ) 0 v) := rfl

/-- Translating all free coordinates by `c` and the block sums by `c |F_j|` translates the
point by `c`. -/
lemma fiberPt_shift (ξ : Fin F.parts.card → ℝ) (c : ℝ) (v : Free F → ℝ) :
    fiberPt F.parts (tOf F fun j => ξ j + c * (blk F j).card) 0 (v + fun _ => c) =
      fun ℓ => fiberPt F.parts (tOf F ξ) 0 v ℓ + c := by
  funext ℓ
  rw [fiberPt_eq, fiberPt_eq]
  by_cases h : IsFree F.parts ℓ
  · simp only [dite_eq_left h, Pi.add_apply]
  · simp only [dite_eq_right h, Pi.add_apply]
    have hQ := F.part_mem.2 (Finset.mem_univ ℓ)
    have hne : (F.part ℓ).Nonempty := ⟨ℓ, F.mem_part (Finset.mem_univ ℓ)⟩
    have h1 := sum_free_add F hQ hne (fun _ => c)
    simp only [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (∑ u : Free F, if u.1 ∈ F.part ℓ then v u + c else 0) =
        (∑ u : Free F, if u.1 ∈ F.part ℓ then v u else 0) +
          ∑ u : Free F, if u.1 ∈ F.part ℓ then c else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [h2, blk_idx]
    linarith

/-- `(ξ, v) ↦ fiberPt F.parts t_ξ 0 v` is smooth (it is linear). -/
lemma contDiff_fiberPt :
    ContDiff ℝ ∞ fun p : (Fin F.parts.card → ℝ) × (Free F → ℝ) =>
      fiberPt F.parts (tOf F p.1) 0 p.2 := by
  refine contDiff_pi.2 fun ℓ => ?_
  simp only [fiberPt_eq]
  by_cases h : IsFree F.parts ℓ
  · simp only [dite_eq_left h]
    exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
  · simp only [dite_eq_right h]
    refine ((contDiff_apply ℝ ℝ _).comp contDiff_fst).sub (ContDiff.sum fun u _ => ?_)
    by_cases hu : u.1 ∈ F.part ℓ
    · simp only [hu, ite_true]
      exact (contDiff_apply ℝ ℝ u).comp contDiff_snd
    · simp only [hu, ite_false]
      exact contDiff_const

end PushF

open RS41 RS41.Pairs PushF

/-- `φ_F^{(q)}` is the translate `φ_F(ξ + L (|F_j|/n)_j)`. -/
theorem pushF_phiShift {n : ℕ} (F : Partn n) (φ : (Fin n → ℝ) → ℂ) (T q : ℝ)
    (ξ : Fin F.parts.card → ℝ) :
    pushF F (phiShift T q φ) ξ =
      pushF F φ (fun j => ξ j + L T q * ((F.parts.equivFin.symm j).1.card : ℝ) / n) := by
  have hξ : (fun j => ξ j + L T q * ((F.parts.equivFin.symm j).1.card : ℝ) / n) =
      fun j => ξ j + L T q / n * (blk F j).card := by
    funext j
    simp only [blk]
    ring
  rw [hξ, pushF_eq', pushF_eq', ← integral_add_right_eq_self (μ := volume)
    (fun v : Free F → ℝ =>
      φ (fiberPt F.parts (tOf F fun j => ξ j + L T q / n * (blk F j).card) 0 v))
    (fun _ => L T q / n)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [fiberPt_shift]
  rfl

/-- `φ_F ∈ C_c^∞(ℝ^ν)` when `φ ∈ C_c^∞(ℝⁿ)`. -/
theorem isTest_pushF {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (F : Partn n) :
    IsTest (pushF F φ) := by
  -- `tsupport φ` is bounded
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  have hR' : ∀ y, φ y ≠ 0 → ‖y‖ ≤ max R 0 := fun y hy => by
    have := hR (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  refine P52.Smooth.isTest_integral
    (K := fun ξ v => φ (fiberPt F.parts (tOf F ξ) 0 v)) (hφ.1.comp contDiff_fiberPt) ?_
  refine HasCompactSupport.intro (isCompact_closedBall 0 ((n + 1) * max R 0)) fun p hp => ?_
  by_contra h
  apply hp
  have hb := hR' _ h
  set w := fiberPt F.parts (tOf F p.1) 0 p.2
  have hR1 : (0 : ℝ) ≤ (n + 1) * max R 0 := by positivity
  rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff,
    pi_norm_le_iff_of_nonneg hR1, pi_norm_le_iff_of_nonneg hR1]
  constructor
  · intro j
    rw [← bsum_fiberPt_tOf p.1 p.2 j]
    calc ‖bsum (blk F j) w‖ ≤ ∑ ℓ ∈ blk F j, ‖w ℓ‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ, ‖w ℓ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => norm_nonneg _
      _ ≤ ∑ _ℓ : Fin n, max R 0 :=
          Finset.sum_le_sum fun ℓ _ => (norm_le_pi_norm w ℓ).trans hb
      _ = n * max R 0 := by simp
      _ ≤ (n + 1) * max R 0 := by nlinarith
  · intro u
    rw [← fiberPt_free F (tOf F p.1) 0 p.2 u]
    refine (norm_le_pi_norm _ _).trans (hb.trans ?_)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- `φ_F^{(q)}` is bounded and Lipschitz, uniformly in `T` and `q`: it is a translate of `φ_F`. -/
theorem tame_pushF {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (F : Partn n) :
    ∃ M : ℝ, ∀ T q : ℝ, Tame M (pushF F (phiShift T q φ)) := by
  have hg := isTest_pushF hφ F
  obtain ⟨C, hC⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  obtain ⟨K, hK⟩ := hg.1.lipschitzWith_of_hasCompactSupport hg.2 (by simp)
  refine ⟨max C K, fun T q => ⟨fun ξ => ?_, fun ξ η => ?_⟩⟩
  · rw [pushF_phiShift]
    exact (hC _).trans (le_max_left _ _)
  · rw [pushF_phiShift, pushF_phiShift, ← dist_eq_norm]
    set c : Fin F.parts.card → ℝ := fun j => L T q * ((F.parts.equivFin.symm j).1.card : ℝ) / n
    have hd : dist (fun j => ξ j + c j) (fun j => η j + c j) = dist ξ η := dist_add_right ξ η c
    calc dist (pushF F φ fun j => ξ j + c j) (pushF F φ fun j => η j + c j)
        ≤ K * dist (fun j => ξ j + c j) (fun j => η j + c j) := hK.dist_le_mul _ _
      _ = K * dist ξ η := by rw [hd]
      _ ≤ max C K * dist ξ η := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- The support condition carries over to `φ_F^{(q)}` (proof of Proposition 6.1). -/
theorem suppIn_pushF {n : ℕ} {σ : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ) (F : Partn n) :
    SuppIn σ (pushF F ψ) := by
  intro ξ hξ
  obtain ⟨v, hv⟩ : ∃ v, ψ (fiberPt F.parts (tOf F ξ) 0 v) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hξ (by rw [pushF_eq']; simp [h])
  set w := fiberPt F.parts (tOf F ξ) 0 v
  refine le_trans ?_ (hs w hv)
  calc ∑ j, |ξ j| ≤ ∑ j, ∑ ℓ ∈ blk F j, |w ℓ| := Finset.sum_le_sum fun j _ => by
        rw [← bsum_fiberPt_tOf ξ v j]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ℓ, |w ℓ| := by
        rw [← Finset.sum_fiberwise Finset.univ (idx F)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
        ext ℓ
        simp [mem_blk_iff]

end TwistedCorrelations.Proof
