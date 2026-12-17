/-
  Basic facts about the subspaces `U_G` and the integrals `subInt`.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

/-! ## Free coordinates -/

/-- An element `ℓ` of a block `Q` of `G` is free iff `Q` has an element smaller than `ℓ`. -/
theorem isFree_iff_exists_lt {G : Partn c} {Q : Finset (Fin c)} (hQ : Q ∈ G.parts)
    {ℓ : Fin c} (hℓ : ℓ ∈ Q) : IsFree G.parts ℓ ↔ ∃ ℓ' ∈ Q, ℓ' < ℓ := by
  constructor
  · rintro ⟨P, hP, hℓP, ℓ', hℓ', hlt⟩
    obtain rfl := G.eq_of_mem_parts hP hQ hℓP hℓ
    exact ⟨ℓ', hℓ', hlt⟩
  · rintro ⟨ℓ', hℓ', hlt⟩
    exact ⟨Q, hQ, hℓ, ℓ', hℓ', hlt⟩

/-- The only element of a block `Q` of `G` that is not free is `min Q`. -/
theorem not_isFree_iff_eq_min' {G : Partn c} {Q : Finset (Fin c)} (hQ : Q ∈ G.parts)
    {ℓ : Fin c} (hℓ : ℓ ∈ Q) : ¬ IsFree G.parts ℓ ↔ ℓ = Q.min' ⟨ℓ, hℓ⟩ := by
  rw [isFree_iff_exists_lt hQ hℓ]
  push Not
  constructor
  · intro h
    exact le_antisymm (Finset.le_min' _ _ _ h) (Finset.min'_le _ _ hℓ)
  · intro h ℓ' hℓ'
    rw [h]
    exact Finset.min'_le _ _ hℓ'

/-! ## The coordinates of `embG` -/

/-- At a free coordinate, `embG` is the coordinate itself. -/
theorem embG_of_isFree (G : Partn c) (z : Free G → ℝ) {ℓ : Fin c} (h : IsFree G.parts ℓ) :
    embG G z ℓ = z ⟨ℓ, h⟩ := by
  simp only [embG, fiberPt, h, ↓reduceDIte]

/-- At the smallest element of a block, `embG` is minus the sum of the free coordinates of the
block. -/
theorem embG_of_not_isFree (G : Partn c) (z : Free G → ℝ) {ℓ : Fin c}
    (h : ¬ IsFree G.parts ℓ) :
    embG G z ℓ = -∑ u : Free G, if (u : Fin c) ∈ G.part ℓ then z u else 0 := by
  have hex : ∃ P ∈ G.parts, ℓ ∈ P :=
    ⟨G.part ℓ, G.part_mem.2 (Finset.mem_univ _), G.mem_part_self.2 (Finset.mem_univ _)⟩
  have hfil : G.parts.filter (ℓ ∈ ·) = {G.part ℓ} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hP, hℓP⟩
      exact (G.part_eq_of_mem hP hℓP).symm
    · rintro rfl
      exact ⟨G.part_mem.2 (Finset.mem_univ _), G.mem_part_self.2 (Finset.mem_univ _)⟩
  simp only [embG, fiberPt, h, hex, ↓reduceDIte, ↓reduceIte, hfil, Finset.sum_singleton,
    Pi.zero_apply, zero_sub]

/-- The sum of the free coordinates in a set `s`, written with `embG`. -/
theorem sum_free_eq (G : Partn c) (z : Free G → ℝ) (s : Finset (Fin c)) :
    (∑ u : Free G, if (u : Fin c) ∈ s then z u else 0) =
      ∑ ℓ ∈ s.filter (IsFree G.parts), embG G z ℓ := by
  calc (∑ u : Free G, if (u : Fin c) ∈ s then z u else 0)
      = ∑ u : Free G, (fun ℓ => if ℓ ∈ s then embG G z ℓ else 0) u :=
        Finset.sum_congr rfl fun u _ => by simp only [embG_of_isFree G z u.2]
    _ = ∑ ℓ ∈ Finset.univ.filter (IsFree G.parts), if ℓ ∈ s then embG G z ℓ else 0 :=
        (Finset.sum_subtype (p := IsFree G.parts) (Finset.univ.filter (IsFree G.parts))
          (fun ℓ => by simp) (fun ℓ => if ℓ ∈ s then embG G z ℓ else 0)).symm
    _ = _ := by
        rw [Finset.sum_ite_mem]
        congr 1
        ext ℓ
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto

/-- The points `embG G z` lie in `U_G`. -/
theorem bsum_embG (G : Partn c) (z : Free G → ℝ) {Q : Finset (Fin c)} (hQ : Q ∈ G.parts) :
    bsum Q (embG G z) = 0 := by
  have hne : Q.Nonempty := G.nonempty_of_mem_parts hQ
  have hnf : Q.filter (fun ℓ => ¬ IsFree G.parts ℓ) = {Q.min' hne} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hℓ, h⟩
      exact (not_isFree_iff_eq_min' hQ hℓ).1 h
    · rintro rfl
      exact ⟨Finset.min'_mem _ _, (not_isFree_iff_eq_min' hQ (Finset.min'_mem _ _)).2 rfl⟩
  have hm : ¬ IsFree G.parts (Q.min' hne) :=
    (not_isFree_iff_eq_min' hQ (Finset.min'_mem _ _)).2 rfl
  unfold bsum
  rw [← Finset.sum_filter_add_sum_filter_not Q (IsFree G.parts), hnf, Finset.sum_singleton,
    embG_of_not_isFree G z hm, G.part_eq_of_mem hQ (Finset.min'_mem _ _), sum_free_eq,
    add_neg_cancel]

/-! ## `embG` is a closed embedding; integrability -/

/-- Every coordinate of `embG G z` is a linear combination of the `z ℓ`. -/
theorem continuous_embG (G : Partn c) : Continuous (embG G) := by
  refine continuous_pi fun ℓ => ?_
  unfold embG fiberPt
  split_ifs
  · exact continuous_apply _
  · refine continuous_finsetSum _ fun P _ => continuous_const.sub ?_
    refine continuous_finsetSum _ fun u _ => ?_
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  · exact continuous_const

/-- `embG G` is a closed embedding: restricting to the free coordinates is a continuous left
inverse. -/
theorem isClosedEmbedding_embG (G : Partn c) : Topology.IsClosedEmbedding (embG G) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun u (i : Free G) => u i.1) ?_
    (continuous_pi fun i => continuous_apply _) (continuous_embG G)
  intro z
  funext i
  exact embG_of_isFree G z i.2

/-- The integrand of `subInt` is integrable when `ρ` is continuous and `χ` is a test function. -/
theorem integrable_subInt (G : Partn c) {ρ χ : (Fin c → ℝ) → ℂ} (hρ : Continuous ρ)
    (hχ : IsTest χ) : Integrable fun z : Free G → ℝ => ρ (embG G z) * χ (embG G z) := by
  have hcont := continuous_embG G
  refine Continuous.integrable_of_hasCompactSupport
    ((hρ.comp hcont).mul (hχ.1.continuous.comp hcont)) ?_
  exact (hχ.2.comp_isClosedEmbedding (isClosedEmbedding_embG G)).mul_left
    (f := fun z => ρ (embG G z))

/-- Only the values of `ρ` where `χ ≠ 0` matter. -/
theorem subInt_congr {G : Partn c} {ρ ρ' χ : (Fin c → ℝ) → ℂ}
    (h : ∀ z : Free G → ℝ, χ (embG G z) ≠ 0 → ρ (embG G z) = ρ' (embG G z)) :
    subInt G ρ χ = subInt G ρ' χ := by
  unfold subInt
  congr 1
  funext z
  by_cases hz : χ (embG G z) = 0
  · simp [hz]
  · rw [h z hz]

end TwistedCorrelations.Proof.RS41
