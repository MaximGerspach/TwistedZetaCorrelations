/-
  Corollary 1.3: `|Φ_c(χ)| ≪ sup |χ|` for test functions `χ` supported in `K(σ)`, `σ < 2`.

  By [RS1] Theorem 4.1 (`P52.rs41_all`), `Φ_c(χ) = Σ_F μ(F) MP T 1 1 (pushF F χ)`.  With
  `a = b = 1` only `𝒜 = ℬ = ∅` contributes to `MP` (`Λ(1) = 0`), so
  `MP T 1 1 ψ = Σ_τ ∫ |y₁ ⋯ y_u| ψ(Z(y)) dy`, and `ψ(Z(y)) ≠ 0` forces `|y_t| ≤ 2`.  Also
  `|pushF F χ| ≤ 4^c sup |χ|` (the free coordinates of a point of `supp χ` are `≤ 2`).
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor

namespace PhiBoundAux

open RS41

variable {c : ℕ}

/-- The box `[-2, 2]^{Free G}`. -/
def box2 (G : Partn c) : Set (Free G → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-2 : ℝ) 2

/-- The constant of the pair `(F, G)`. -/
def KFG (F G : Partn c) : ℝ :=
  (∏ _Q ∈ G.parts, (1 + (F.parts.card : ℝ))) * volume.real (box2 G)

lemma measurableSet_box2 (G : Partn c) : MeasurableSet (box2 G) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma isCompact_box2 (G : Partn c) : IsCompact (box2 G) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma lw_nonneg (F : Partn c) (Q : Finset (Fin c)) (u : Fin c → ℝ) : 0 ≤ lw F Q u := by
  unfold lw
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

lemma lw_le (F : Partn c) (Q : Finset (Fin c)) {u : Fin c → ℝ} (hu : ∑ ℓ, |u ℓ| ≤ 2) :
    lw F Q u ≤ 1 + (F.parts.card : ℝ) := by
  have hc : (0 : ℝ) ≤ F.parts.card := Nat.cast_nonneg _
  unfold lw
  split_ifs
  · linarith
  · have h1 : ∀ P ∈ F.parts.filter (· ⊆ Q), |bsum P u| ≤ 2 := fun P _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hu)
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    have h3 : ((F.parts.filter (· ⊆ Q)).card : ℝ) ≤ F.parts.card := by
      exact_mod_cast Finset.card_filter_le _ _
    rw [nsmul_eq_mul] at h2
    rw [div_le_iff₀ zero_lt_two]
    nlinarith

lemma pw_nonneg (F G : Partn c) (u : Fin c → ℝ) : 0 ≤ pw F G u :=
  Finset.prod_nonneg fun Q _ => lw_nonneg F Q u

lemma pw_le (F G : Partn c) {u : Fin c → ℝ} (hu : ∑ ℓ, |u ℓ| ≤ 2) :
    pw F G u ≤ ∏ _Q ∈ G.parts, (1 + (F.parts.card : ℝ)) :=
  Finset.prod_le_prod (fun Q _ => lw_nonneg F Q u) fun Q _ => lw_le F Q hu

lemma norm_subInt_le (F G : Partn c) {χ : (Fin c → ℝ) → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hs : SuppIn σ χ) {M : ℝ} (hM : ∀ v, ‖χ v‖ ≤ M) :
    ‖subInt G (fun u => (pw F G u : ℂ)) χ‖ ≤ KFG F G * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set B : ℝ := ∏ _Q ∈ G.parts, (1 + (F.parts.card : ℝ)) with hB
  have hB0 : 0 ≤ B := Finset.prod_nonneg fun _ _ => by positivity
  have hint : Integrable ((box2 G).indicator fun _ => B * M) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_box2 G)).integrable_indicator
      (measurableSet_box2 G)
  unfold subInt
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : χ (embG G z) = 0
    · rw [hz, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hB0 hM0) _
    · have hsum := (hs _ hz).trans hσ.le
      have hmem : z ∈ box2 G := by
        intro i _
        have h1 : |embG G z i.1| ≤ ∑ ℓ, |embG G z ℓ| :=
          Finset.single_le_sum (f := fun ℓ => |embG G z ℓ|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ _)
        rw [embG_of_isFree G z i.2] at h1
        exact abs_le.1 (h1.trans hsum)
      rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pw_nonneg F G _)]
      exact mul_le_mul (pw_le F G hsum) (hM _) (norm_nonneg _) hB0
  · rw [integral_indicator_const _ (measurableSet_box2 G), smul_eq_mul, KFG, ← hB]
    apply le_of_eq
    ring

end PhiBoundAux

open PhiBoundAux RS41 in
theorem phi_bound (c : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ χ : (Fin c → ℝ) → ℂ, IsTest χ → ∀ σ : ℝ, σ < 2 → SuppIn σ χ →
      ∀ M : ℝ, (∀ v, ‖χ v‖ ≤ M) → ‖Phi c χ‖ ≤ K * M := by
  refine ⟨∑ F : Partn c, ‖(muPart F : ℂ)‖ * ∑ G ∈ pairings F, KFG F G, ?_, ?_⟩
  · refine Finset.sum_nonneg fun F _ => mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun G _ => mul_nonneg
        (Finset.prod_nonneg fun _ _ => by positivity) measureReal_nonneg)
  intro χ hχ σ hσ hs M hM
  have hPhi : Phi c χ = ∑ F : Partn c, (muPart F : ℂ) * MP 2 1 1 (pushF F χ) := by
    rw [P52.rs41_all hχ hσ hs 2, Phi]
    congr 1
    funext x
    exact mul_comm _ _
  rw [hPhi, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun F _ => ?_)
  rw [norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [MP_one_pushF hχ F 2, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun G _ => norm_subInt_le F G hσ hs hM)

end TwistedCorrelations.Proof.Cor
