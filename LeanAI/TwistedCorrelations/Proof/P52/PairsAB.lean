/-
  The main term `MP T a b χ_F` of Proposition 5.2 for `χ_F = pushF F ψ`, written as a sum of
  integrals over affine subspaces: the blocks of `F` in `S_𝒜`, `S_ℬ` have prescribed sums,
  and the other blocks are paired as in [RS1, Lemma 4.1].  This generalises
  `RS41.MP_one_pushF` (the case `a = b = 1`).

  Outline (helpers in the namespace `PairsAB`; the proof follows `RS41/Pairs.lean` and reuses
  its lemmas):
  1. `affPt`: continuity, integrability, and `affPt_restrict` (a point with prescribed block
     sums is determined by its free coordinates; this generalises `embG_restrict`).
  2. For one matching `τ` of the blocks of `F` fixing the blocks in `A ∪ B`, the point
     `ptAB` at which `ψ` is evaluated agrees with the point `Pairs.pt` of the case
     `A = B = ∅` off the blocks in `A ∪ B`; the change of variables `Pairs.Θ` turns the term
     of `τ` into `affInt (Gτ F τ)` (`term_eqAB`).
  3. `sum_tau`: the matchings fixing `A ∪ B` correspond to `pairingsFix F (S_𝒜 ∪ S_ℬ)`.
  4. The sets `A, B` of block numbers and the tuples `m` are reindexed by the blocks
     themselves (`inner_eq`, `MP_pushF_blocks`).
-/
import LeanAI.TwistedCorrelations.Proof.P52.Defs

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

namespace PairsAB

open RS41.Pairs

/-! ## 1. Affine subspaces -/

lemma affPt_free (G : Partn n) (t : Finset (Fin n) → ℝ) (z : Free G → ℝ) (u : Free G) :
    affPt G t z u.1 = z u :=
  fiberPt_free G t 0 z u

lemma continuous_affPt (G : Partn n) (t : Finset (Fin n) → ℝ) : Continuous (affPt G t) := by
  refine continuous_pi fun ℓ => ?_
  unfold affPt fiberPt
  split_ifs
  · exact continuous_apply _
  · refine continuous_finsetSum _ fun P _ => continuous_const.sub ?_
    refine continuous_finsetSum _ fun u _ => ?_
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  · exact continuous_const

lemma isClosedEmbedding_affPt (G : Partn n) (t : Finset (Fin n) → ℝ) :
    Topology.IsClosedEmbedding (affPt G t) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun u (i : Free G) => u i.1) ?_
    (continuous_pi fun i => continuous_apply _) (continuous_affPt G t)
  intro z
  funext i
  exact affPt_free G t z i

/-- The integrand of `affInt` is integrable when `ρ` is continuous and `ψ` is a test
function. -/
lemma integrable_affInt (G : Partn n) (t : Finset (Fin n) → ℝ) {ρ ψ : (Fin n → ℝ) → ℂ}
    (hρ : Continuous ρ) (hψ : IsTest ψ) :
    Integrable fun z : Free G → ℝ => ρ (affPt G t z) * ψ (affPt G t z) := by
  have hcont := continuous_affPt G t
  refine Continuous.integrable_of_hasCompactSupport
    ((hρ.comp hcont).mul (hψ.1.continuous.comp hcont)) ?_
  exact (hψ.2.comp_isClosedEmbedding (isClosedEmbedding_affPt G t)).mul_left
    (f := fun z => ρ (affPt G t z))

/-- A point with prescribed block sums is determined by its free coordinates. -/
lemma affPt_restrict (G : Partn n) (t : Finset (Fin n) → ℝ) {u : Fin n → ℝ}
    (hu : ∀ Q ∈ G.parts, bsum Q u = t Q) : affPt G t (fun ℓ => u ℓ.1) = u := by
  funext ℓ
  by_cases h : IsFree G.parts ℓ
  · exact fiberPt_free G t 0 (fun ℓ => u ℓ.1) ⟨ℓ, h⟩
  · rw [affPt, fiberPt_not_free G _ _ _ h]
    have hQ := G.part_mem.2 (Finset.mem_univ ℓ)
    have hℓ := G.mem_part (Finset.mem_univ ℓ)
    have hmin : ℓ = (G.part ℓ).min' ⟨ℓ, hℓ⟩ := by
      by_contra hne
      exact h ((isFree_iff_ne_min G hQ hℓ).2 hne)
    have := sum_free_add G hQ ⟨ℓ, hℓ⟩ u
    rw [← hmin, ← bsum, hu _ hQ] at this
    linarith

/-! ## 2. The term of one matching `τ` fixing the blocks in `A ∪ B` -/

section Zpt

variable {k : ℕ} {σ : Equiv.Perm (Fin k)} (T : ℝ) {A B : Finset (Fin k)} (m : Fin k → ℕ)
  (y : {i // i < σ i} → ℝ)

lemma mem_matchings_iff {D : Finset (Fin k)} :
    σ ∈ matchings D ↔ Function.Involutive σ ∧ ∀ ℓ ∈ D, σ ℓ = ℓ := by
  simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_left' ⟨fun h j => ?_, fun h => ?_⟩
  · simpa [Equiv.Perm.mul_apply] using congrArg (fun σ' : Equiv.Perm (Fin k) => σ' j) h
  · ext j
    simp [Equiv.Perm.mul_apply, h j]

/-- Off `A ∪ B`, `Zpt` is the point of the case `A = B = ∅`. -/
lemma zpt_out {j : Fin k} (hA : j ∉ A) (hB : j ∉ B) :
    Zpt T A B m σ y j = Zpt T ∅ ∅ (fun _ => 1) σ y j := by
  simp [Zpt, hA, hB]

lemma zpt_fixAB {j : Fin k} (h : σ j = j) :
    Zpt T A B m σ y j = if j ∈ A then -(Real.log (m j) / Real.log T)
      else if j ∈ B then Real.log (m j) / Real.log T else 0 := by
  by_cases hA : j ∈ A
  · simp [Zpt, hA]
  · by_cases hB : j ∈ B
    · simp [Zpt, hA, hB]
    · rw [zpt_out T m y hA hB, zpt_fix T _ y h, ite_eq_right hA, ite_eq_right hB]

lemma not_mem_of_moved {D : Finset (Fin k)} (hfix : ∀ ℓ ∈ D, σ ℓ = ℓ) {j : Fin k}
    (h : σ j ≠ j) : j ∉ D :=
  fun hj => h (hfix j hj)

end Zpt

section Term

variable {F : Partn n} {τ : Equiv.Perm (Fin F.parts.card)}

lemma union_blk_not_mem {j k : Fin F.parts.card} (h : j ≠ k) : blk F j ∪ blk F k ∉ F.parts := by
  intro hF
  have h1 : F.part (rep F k) = blk F j ∪ blk F k :=
    F.part_eq_of_mem hF (Finset.mem_union_right _ (rep_mem _))
  have h2 : F.part (rep F j) = blk F j ∪ blk F k :=
    F.part_eq_of_mem hF (Finset.mem_union_left _ (rep_mem _))
  rw [← blk_idx, idx_rep] at h1 h2
  exact h (blk_injective (h2.trans h1.symm))

variable (F τ) in
/-- The point `Φ(y, v)` of `ℝⁿ` at which `ψ` is evaluated in the term of `τ`. -/
def ptAB (T : ℝ) (A B : Finset (Fin F.parts.card)) (m : Fin F.parts.card → ℕ)
    (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) : Fin n → ℝ :=
  fiberPt F.parts (tOf F (Zpt T A B m τ y)) 0 v

variable (T : ℝ) {A B : Finset (Fin F.parts.card)} (m : Fin F.parts.card → ℕ)

lemma bsum_blk_ptAB (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) (j : Fin F.parts.card) :
    bsum (blk F j) (ptAB F τ T A B m y v) = Zpt T A B m τ y j := by
  rw [ptAB, bsum_fiberPt F _ _ _ (blk_mem j), tOf_blk]

/-- Off the blocks in `A ∪ B`, `ptAB` is the point `Pairs.pt` of the case `A = B = ∅`. -/
lemma ptAB_eq_pt (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) {ℓ : Fin n} (hA : idx F ℓ ∉ A)
    (hB : idx F ℓ ∉ B) : ptAB F τ T A B m y v ℓ = pt F τ T y v ℓ := by
  by_cases h : IsFree F.parts ℓ
  · rw [ptAB, pt, fiberPt_free F _ 0 v ⟨ℓ, h⟩, fiberPt_free F _ 0 v ⟨ℓ, h⟩]
  · rw [ptAB, pt, fiberPt_not_free F _ _ _ h, fiberPt_not_free F _ _ _ h, ← blk_idx, tOf_blk,
      tOf_blk, zpt_out T m y hA hB]

variable (hτ : Function.Involutive τ) (hfix : ∀ j ∈ A ∪ B, τ j = j)
include hτ hfix

/-- The coordinates of `Θ(y, v)` are those of `Φ(y, v)`. -/
lemma Θ_apply_AB (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) (ℓ : Free (Gτ F τ)) :
    Θ τ hτ (y, v) ℓ = ptAB F τ T A B m y v ℓ.1 := by
  rw [Θ_apply hτ T y v ℓ]
  by_cases hF : IsFree F.parts ℓ.1
  · rw [pt, ptAB, fiberPt_free F _ 0 v ⟨ℓ.1, hF⟩, fiberPt_free F _ 0 v ⟨ℓ.1, hF⟩]
  · obtain ⟨ℓ', hidx, hlt⟩ := (isFree_Gτ_iff hτ ℓ.1).1 ℓ.2
    have hidx' : idx F ℓ' = τ (idx F ℓ.1) :=
      hidx.resolve_left fun h => hF ((isFree_F_iff ℓ.1).2 ⟨ℓ', h, hlt⟩)
    have hne : τ (idx F ℓ.1) ≠ idx F ℓ.1 :=
      fun h => hF ((isFree_F_iff ℓ.1).2 ⟨ℓ', hidx'.trans h, hlt⟩)
    have hAB := not_mem_of_moved hfix hne
    rw [Finset.mem_union, not_or] at hAB
    exact (ptAB_eq_pt T m y v hAB.1 hAB.2).symm

variable {t : Finset (Fin n) → ℝ}
  (ht1 : ∀ j, t (blk F j) = if j ∈ A then -(Real.log (m j) / Real.log T)
    else if j ∈ B then Real.log (m j) / Real.log T else 0)
  (ht2 : ∀ j k, j ≠ k → t (blk F j ∪ blk F k) = 0)
include ht1 ht2

/-- `Φ(y, v)` lies in the affine subspace with block sums `t`. -/
lemma bsum_Gτ_ptAB (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) {Q : Finset (Fin n)}
    (hQ : Q ∈ (Gτ F τ).parts) : bsum Q (ptAB F τ T A B m y v) = t Q := by
  obtain ⟨ℓ, hℓ⟩ := (Gτ F τ).nonempty_of_mem_parts hQ
  rw [← (Gτ F τ).part_eq_of_mem hQ hℓ, part_Gτ hτ]
  by_cases hj : τ (idx F ℓ) = idx F ℓ
  · rw [hj, Finset.union_self, bsum_blk_ptAB, zpt_fixAB T m y hj, ht1]
  · have hAB := not_mem_of_moved hfix hj
    have hAB' := not_mem_of_moved hfix (j := τ (idx F ℓ)) (by rw [hτ]; exact Ne.symm hj)
    rw [Finset.mem_union, not_or] at hAB hAB'
    rw [bsum_union (disjoint_blk (Ne.symm hj)), bsum_blk_ptAB, bsum_blk_ptAB,
      zpt_out T m y hAB'.1 hAB'.2, zpt_out T m y hAB.1 hAB.2, zpt_neg T _ y hτ,
      ht2 _ _ (Ne.symm hj)]
    ring

lemma affPt_Θ (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) :
    affPt (Gτ F τ) t (Θ τ hτ (y, v)) = ptAB F τ T A B m y v := by
  have : Θ τ hτ (y, v) = fun ℓ => ptAB F τ T A B m y v ℓ.1 :=
    funext (Θ_apply_AB T m hτ hfix y v)
  rw [this, affPt_restrict _ _ fun Q hQ => bsum_Gτ_ptAB T m hτ hfix ht1 ht2 y v hQ]

omit ht1 ht2 in
/-- On `Φ(y, v)`, the weight `pw` is `∏_t |y_t|`. -/
lemma pw_ptAB (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) :
    pw F (Gτ F τ) (ptAB F τ T A B m y v) = ∏ t, |y t| := by
  rw [← pw_pt hτ T y v]
  unfold pw
  refine Finset.prod_congr rfl fun Q hQ => ?_
  unfold lw
  split_ifs with hQF
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [Finset.mem_filter] at hP
    obtain ⟨ℓ, hℓ⟩ := F.nonempty_of_mem_parts hP.1
    have hPb : P = blk F (idx F ℓ) := by rw [blk_idx, F.part_eq_of_mem hP.1 hℓ]
    have hQ' : Q = blk F (idx F ℓ) ∪ blk F (τ (idx F ℓ)) := by
      rw [← part_Gτ hτ, (Gτ F τ).part_eq_of_mem hQ (hP.2 hℓ)]
    have hne : τ (idx F ℓ) ≠ idx F ℓ := by
      intro h
      apply hQF
      rw [hQ', h, Finset.union_self]
      exact blk_mem _
    have hAB := not_mem_of_moved hfix hne
    rw [Finset.mem_union, not_or] at hAB
    rw [hPb, bsum_blk_ptAB, bsum_blk_pt, zpt_out T m y hAB.1 hAB.2]

/-- **The term of one matching** `τ` fixing the blocks in `A ∪ B`:
`∫ ∏|y_t| χ_F(Z(y)) dy = ∫_{affine subspace of G_τ with block sums t} pw · ψ`. -/
theorem term_eqAB {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) :
    ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * pushF F ψ (Zpt T A B m τ y) =
      affInt (Gτ F τ) t (fun u => (pw F (Gτ F τ) u : ℂ)) ψ := by
  set G := Gτ F τ
  set g : (Free G → ℝ) → ℂ := fun z => (pw F G (affPt G t z) : ℂ) * ψ (affPt G t z)
    with hg_def
  have hg : Integrable g := integrable_affInt G t (continuous_pw F G) hψ
  have hΘ := measurePreserving_Θ hτ
  have hgΘ : Integrable (g ∘ Θ τ hτ) (volume.prod volume) := hΘ.integrable_comp_of_integrable hg
  calc ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * pushF F ψ (Zpt T A B m τ y)
      = ∫ y, ∫ v, (g ∘ Θ τ hτ) (y, v) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [pushF_eq]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        simp only [Function.comp, hg_def, G, affPt_Θ T m hτ hfix ht1 ht2 y v,
          pw_ptAB T m hτ hfix y v]
        rfl
    _ = ∫ p, (g ∘ Θ τ hτ) p ∂(volume.prod volume) := (integral_prod _ hgΘ).symm
    _ = ∫ z, g z ∂(Measure.map (Θ τ hτ) (volume.prod volume)) :=
        (integral_map hΘ.measurable.aemeasurable (hΘ.map_eq ▸ hg.aestronglyMeasurable)).symm
    _ = affInt G t (fun u => (pw F G u : ℂ)) ψ := by
        rw [hΘ.map_eq]
        rfl

end Term


/-! ## 3. Matchings fixing the blocks in `A ∪ B` and pairings fixing `S_𝒜 ∪ S_ℬ` -/

variable {F : Partn n}

variable (F) in
/-- The blocks of `F`, as an embedding of their numbers. -/
def blkEmb : Fin F.parts.card ↪ Finset (Fin n) := ⟨blk F, blk_injective⟩

lemma mem_map_blk {S : Finset (Fin F.parts.card)} {j : Fin F.parts.card} :
    blk F j ∈ S.map (blkEmb F) ↔ j ∈ S :=
  Finset.mem_map' (blkEmb F)

lemma map_blk_subset (S : Finset (Fin F.parts.card)) : S.map (blkEmb F) ⊆ F.parts := by
  intro P hP
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hP
  exact blk_mem j

/-- The sum over the matchings of the blocks of `F` fixing the blocks in `A ∪ B` is the sum
over the pairings of `F` that leave the blocks in `S_𝒜 ∪ S_ℬ` unpaired. -/
theorem sum_tau {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) {A B : Finset (Fin F.parts.card)}
    (m : Fin F.parts.card → ℕ) {t : Finset (Fin n) → ℝ}
    (ht1 : ∀ j, t (blk F j) = if j ∈ A then -(Real.log (m j) / Real.log T)
      else if j ∈ B then Real.log (m j) / Real.log T else 0)
    (ht2 : ∀ j k, j ≠ k → t (blk F j ∪ blk F k) = 0) :
    ∑ τ ∈ matchings (A ∪ B),
        ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * pushF F ψ (Zpt T A B m τ y) =
      ∑ G ∈ pairingsFix F (A.map (blkEmb F) ∪ B.map (blkEmb F)),
        affInt G t (fun u => (pw F G u : ℂ)) ψ := by
  refine Finset.sum_bij (fun τ _ => Gτ F τ) (fun τ hτ => ?_) (fun τ₁ h₁ τ₂ h₂ h => ?_)
    (fun G hG => ?_) (fun τ hτ => ?_)
  · obtain ⟨hinv, hfix⟩ := mem_matchings_iff.1 hτ
    show Gτ F τ ∈ pairingsFix F _
    rw [pairingsFix, Finset.mem_filter]
    refine ⟨by simpa [pairings] using pairing_Gτ hinv, fun P hP => ?_⟩
    have hP' : P ∈ (A ∪ B).map (blkEmb F) := by rwa [Finset.map_union]
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hP'
    have : (Gτ F τ).part (rep F j) = blk F j := by
      rw [part_Gτ hinv, idx_rep, hfix j hj, Finset.union_self]
    change blk F j ∈ _
    rw [← this]
    exact (Gτ F τ).part_mem.2 (Finset.mem_univ _)
  · exact Gτ_injective (mem_matchings_iff.1 h₁).1 (mem_matchings_iff.1 h₂).1 h
  · rw [pairingsFix, Finset.mem_filter] at hG
    simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨hGp, hGfix⟩ := hG
    refine ⟨(τG_involutive hGp).toPerm _,
      mem_matchings_iff.2 ⟨by simpa using τG_involutive hGp, fun j hj => ?_⟩, Gτ_τG hGp⟩
    simp only [Function.Involutive.coe_toPerm]
    have hb : blk F j ∈ G.parts :=
      hGfix _ (by rw [← Finset.map_union]; exact mem_map_blk.2 hj)
    have h1 : G.part (rep F j) = blk F j := G.part_eq_of_mem hb (rep_mem j)
    have h2 := τG_same (F := F) (G := G) j
    rw [h1] at h2
    have h3 : rep F (τG F G j) ∈ blk F j := by
      rw [← h2]
      exact G.mem_part (Finset.mem_univ _)
    rw [← idx_rep (τG F G j)]
    exact mem_blk_iff.1 h3
  · obtain ⟨hinv, hfix⟩ := mem_matchings_iff.1 hτ
    exact term_eqAB T m hinv hfix ht1 ht2 hψ

/-! ## 4. Reindexing by the blocks of `F` -/

lemma filter_map_blk (S : Finset (Fin F.parts.card)) :
    Finset.univ.filter (fun j => blk F j ∈ S.map (blkEmb F)) = S := by
  ext j
  rw [Finset.mem_filter, mem_map_blk]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma map_filter_blk {S : Finset (Finset (Fin n))} (hS : S ⊆ F.parts) :
    (Finset.univ.filter fun j => blk F j ∈ S).map (blkEmb F) = S := by
  ext P
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.1 hj).2
  · intro hP
    refine ⟨F.parts.equivFin ⟨P, hS hP⟩, ?_, blk_equivFin (hS hP)⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [blk_equivFin]; exact hP⟩

lemma prod_map_blk {M : Type*} [CommMonoid M] (S : Finset (Fin F.parts.card))
    (f : Finset (Fin n) → M) : ∏ P : (S.map (blkEmb F)), f P.1 = ∏ j ∈ S, f (blk F j) := by
  rw [Finset.prod_coe_sort, Finset.prod_map]
  rfl

variable (F) in
/-- `m` as a function of the blocks of `F` (`1` on other sets). -/
def lift (m : Fin F.parts.card → ℕ) (P : Finset (Fin n)) : ℕ :=
  if h : P ∈ F.parts then m (F.parts.equivFin ⟨P, h⟩) else 1

lemma lift_blk (m : Fin F.parts.card → ℕ) (j : Fin F.parts.card) :
    lift F m (blk F j) = m j := by
  rw [lift, dite_eq_left (blk_mem j)]
  simp [blk]

variable (F) in
/-- `m ↦ (m on S_𝒜, m on S_ℬ)`. -/
def splitM (SA SB : Finset (Finset (Fin n))) (m : Fin F.parts.card → ℕ) :
    (SA → ℕ) × (SB → ℕ) :=
  (fun P => lift F m P.1, fun P => lift F m P.1)

variable (F) in
/-- The inverse of `splitM`. -/
def glueM {SA SB : Finset (Finset (Fin n))} (p : (SA → ℕ) × (SB → ℕ)) (k : Fin F.parts.card) :
    ℕ :=
  if h : blk F k ∈ SA then p.1 ⟨blk F k, h⟩
  else if h' : blk F k ∈ SB then p.2 ⟨blk F k, h'⟩ else 1

lemma lift_glueM_fst {SA SB : Finset (Finset (Fin n))} (hSA : SA ⊆ F.parts)
    (p : (SA → ℕ) × (SB → ℕ)) (P : SA) : lift F (glueM F p) P.1 = p.1 P := by
  obtain ⟨P, hP⟩ := P
  have hPF := hSA hP
  have hb : blk F (F.parts.equivFin ⟨P, hPF⟩) = P := blk_equivFin hPF
  have hP' : blk F (F.parts.equivFin ⟨P, hPF⟩) ∈ SA := by rw [hb]; exact hP
  rw [lift, dite_eq_left hPF, glueM, dite_eq_left hP']
  exact congrArg p.1 (Subtype.ext hb)

lemma lift_glueM_snd {SA SB : Finset (Finset (Fin n))} (hSB : SB ⊆ F.parts)
    (hAB : Disjoint SA SB) (p : (SA → ℕ) × (SB → ℕ)) (P : SB) :
    lift F (glueM F p) P.1 = p.2 P := by
  obtain ⟨P, hP⟩ := P
  have hPF := hSB hP
  have hb : blk F (F.parts.equivFin ⟨P, hPF⟩) = P := blk_equivFin hPF
  have hP' : blk F (F.parts.equivFin ⟨P, hPF⟩) ∈ SB := by rw [hb]; exact hP
  have hPA : blk F (F.parts.equivFin ⟨P, hPF⟩) ∉ SA := by
    rw [hb]
    exact Finset.disjoint_right.1 hAB hP
  rw [lift, dite_eq_left hPF, glueM, dite_eq_right hPA, dite_eq_left hP']
  exact congrArg p.2 (Subtype.ext hb)

lemma coef_lift (T : ℝ) (S : Finset (Fin F.parts.card)) (m : Fin F.parts.card → ℕ) :
    coef T (S.map (blkEmb F)) (fun P => lift F m P.1) =
      ∏ i ∈ S, ((-(vonMangoldt (m i) / Real.log T) : ℝ) : ℂ) := by
  rw [coef, prod_map_blk S (fun P => ((-(vonMangoldt (lift F m P) / Real.log T) : ℝ) : ℂ))]
  simp only [lift_blk]

lemma tBlk_blk (T : ℝ) (A B : Finset (Fin F.parts.card)) (m : Fin F.parts.card → ℕ)
    (j : Fin F.parts.card) :
    tBlk T (A.map (blkEmb F)) (B.map (blkEmb F)) (fun P => lift F m P.1)
        (fun P => lift F m P.1) (blk F j) =
      if j ∈ A then -(Real.log (m j) / Real.log T)
      else if j ∈ B then Real.log (m j) / Real.log T else 0 := by
  by_cases hA : j ∈ A
  · rw [tBlk, dite_eq_left (mem_map_blk.2 hA), ite_eq_left hA]
    simp only [lift_blk]
  · by_cases hB : j ∈ B
    · rw [tBlk, dite_eq_right (mt mem_map_blk.1 hA), dite_eq_left (mem_map_blk.2 hB),
        ite_eq_right hA, ite_eq_left hB]
      simp only [lift_blk]
    · rw [tBlk, dite_eq_right (mt mem_map_blk.1 hA), dite_eq_right (mt mem_map_blk.1 hB),
        ite_eq_right hA, ite_eq_right hB]

lemma tBlk_union (T : ℝ) {SA SB : Finset (Finset (Fin n))} (hSA : SA ⊆ F.parts)
    (hSB : SB ⊆ F.parts) (mA : SA → ℕ) (mB : SB → ℕ) {j k : Fin F.parts.card} (h : j ≠ k) :
    tBlk T SA SB mA mB (blk F j ∪ blk F k) = 0 := by
  have hF := union_blk_not_mem h
  rw [tBlk, dite_eq_right (fun h' => hF (hSA h')), dite_eq_right (fun h' => hF (hSB h'))]

/-- The term of `(A, B)` of `MP T a b χ_F`, reindexed by `S_𝒜 = {blocks with number in A}`,
`S_ℬ` and the factorisations `m_𝒜`, `m_ℬ` on these blocks. -/
theorem inner_eq {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin F.parts.card)} (hAB : Disjoint A B) :
    ∑ m ∈ Fintype.piFinset (fun ℓ => if ℓ ∈ A then a.divisors else
            if ℓ ∈ B then b.divisors else {1}) with
          (∏ i ∈ A, m i) = a ∧ (∏ j ∈ B, m j) = b,
        (∏ i ∈ A ∪ B, ((-(vonMangoldt (m i) / Real.log T) : ℝ) : ℂ)) *
          ∑ τ ∈ matchings (A ∪ B),
            ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * pushF F ψ (Zpt T A B m τ y) =
      ∑ mA ∈ mSet a (A.map (blkEmb F)), ∑ mB ∈ mSet b (B.map (blkEmb F)),
        coef T _ mA * coef T _ mB *
          ∑ G ∈ pairingsFix F (A.map (blkEmb F) ∪ B.map (blkEmb F)),
            affInt G (tBlk T _ _ mA mB) (fun u => (pw F G u : ℂ)) ψ := by
  set SA := A.map (blkEmb F) with hSA_def
  set SB := B.map (blkEmb F) with hSB_def
  have hSA : SA ⊆ F.parts := map_blk_subset A
  have hSB : SB ⊆ F.parts := map_blk_subset B
  have hdis : Disjoint SA SB := (Finset.disjoint_map _).2 hAB
  rw [← Finset.sum_product' (f := fun mA mB => coef T SA mA * coef T SB mB *
    ∑ G ∈ pairingsFix F (SA ∪ SB), affInt G (tBlk T SA SB mA mB) (fun u => (pw F G u : ℂ)) ψ)]
  refine Finset.sum_nbij' (splitM F SA SB) (glueM F) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
    obtain ⟨hm, hpA, hpB⟩ := hm
    rw [Finset.mem_product, mSet, mSet, Finset.mem_filter, Finset.mem_filter,
      Fintype.mem_piFinset, Fintype.mem_piFinset]
    refine ⟨⟨fun P => ?_, ?_⟩, ⟨fun P => ?_, ?_⟩⟩
    · obtain ⟨P, hP⟩ := P
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hP
      have := hm j
      rw [ite_eq_left hj] at this
      show lift F m (blk F j) ∈ _
      rwa [lift_blk]
    · show ∏ P : SA, lift F m P.1 = a
      rw [prod_map_blk A (lift F m)]
      simp only [lift_blk]
      exact hpA
    · obtain ⟨P, hP⟩ := P
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hP
      have := hm j
      rw [ite_eq_right (Finset.disjoint_right.1 hAB hj), ite_eq_left hj] at this
      show lift F m (blk F j) ∈ _
      rwa [lift_blk]
    · show ∏ P : SB, lift F m P.1 = b
      rw [prod_map_blk B (lift F m)]
      simp only [lift_blk]
      exact hpB
  · intro p hp
    rw [Finset.mem_product, mSet, mSet, Finset.mem_filter, Finset.mem_filter,
      Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
    obtain ⟨⟨hp1, hpA⟩, ⟨hp2, hpB⟩⟩ := hp
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, ?_, ?_⟩
    · by_cases hA : k ∈ A
      · rw [ite_eq_left hA, glueM, dite_eq_left (mem_map_blk.2 hA)]
        exact hp1 _
      · by_cases hB : k ∈ B
        · rw [ite_eq_right hA, ite_eq_left hB, glueM, dite_eq_right (mt mem_map_blk.1 hA),
            dite_eq_left (mem_map_blk.2 hB)]
          exact hp2 _
        · rw [ite_eq_right hA, ite_eq_right hB, glueM, dite_eq_right (mt mem_map_blk.1 hA),
            dite_eq_right (mt mem_map_blk.1 hB)]
          exact Finset.mem_singleton_self 1
    · rw [← hpA]
      calc ∏ i ∈ A, glueM F p i = ∏ i ∈ A, lift F (glueM F p) (blk F i) := by
            simp only [lift_blk]
        _ = ∏ P : SA, lift F (glueM F p) P.1 := (prod_map_blk A _).symm
        _ = ∏ P : SA, p.1 P := Finset.prod_congr rfl fun P _ => lift_glueM_fst hSA p P
    · rw [← hpB]
      calc ∏ i ∈ B, glueM F p i = ∏ i ∈ B, lift F (glueM F p) (blk F i) := by
            simp only [lift_blk]
        _ = ∏ P : SB, lift F (glueM F p) P.1 := (prod_map_blk B _).symm
        _ = ∏ P : SB, p.2 P := Finset.prod_congr rfl fun P _ => lift_glueM_snd hSB hdis p P
  · intro m hm
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
    funext k
    have hk := hm.1 k
    by_cases hA : k ∈ A
    · rw [glueM, dite_eq_left (mem_map_blk.2 hA)]
      exact lift_blk m k
    · by_cases hB : k ∈ B
      · rw [glueM, dite_eq_right (mt mem_map_blk.1 hA), dite_eq_left (mem_map_blk.2 hB)]
        exact lift_blk m k
      · rw [glueM, dite_eq_right (mt mem_map_blk.1 hA), dite_eq_right (mt mem_map_blk.1 hB)]
        rw [ite_eq_right hA, ite_eq_right hB, Finset.mem_singleton] at hk
        exact hk.symm
  · intro p _
    exact Prod.ext (funext (lift_glueM_fst hSA p)) (funext (lift_glueM_snd hSB hdis p))
  · intro m _
    show _ = coef T SA (fun P => lift F m P.1) * coef T SB (fun P => lift F m P.1) *
      ∑ G ∈ pairingsFix F (SA ∪ SB), affInt G (tBlk T SA SB (fun P => lift F m P.1)
        (fun P => lift F m P.1)) (fun u => (pw F G u : ℂ)) ψ
    rw [coef_lift, coef_lift, Finset.prod_union hAB,
      sum_tau hψ T m (tBlk_blk T A B m) (fun j k h => tBlk_union T hSA hSB _ _ h)]

end PairsAB

/-- `MP T a b χ_F` as a sum over the blocks `S_𝒜`, `S_ℬ` of `F` carrying the factors of `a`
and `b`, the factorisations `m`, and the pairings `G` of the remaining blocks. -/
theorem MP_pushF_blocks {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (F : Partn n) (T : ℝ)
    (a b : ℕ) :
    MP T a b (pushF F ψ) = ∑ SA ∈ F.parts.powerset, ∑ SB ∈ F.parts.powerset,
      if Disjoint SA SB then
        ∑ mA ∈ mSet a SA, ∑ mB ∈ mSet b SB, coef T SA mA * coef T SB mB *
          ∑ G ∈ pairingsFix F (SA ∪ SB),
            affInt G (tBlk T SA SB mA mB) (fun u => (pw F G u : ℂ)) ψ
      else 0 := by
  unfold MP
  refine Finset.sum_nbij' (fun A => A.map (PairsAB.blkEmb F))
    (fun S => Finset.univ.filter fun j => Pairs.blk F j ∈ S)
    (fun A _ => Finset.mem_powerset.2 (PairsAB.map_blk_subset A))
    (fun _ _ => Finset.mem_univ _) (fun A _ => PairsAB.filter_map_blk A)
    (fun S hS => PairsAB.map_filter_blk (Finset.mem_powerset.1 hS))
    (fun A _ => ?_)
  refine Finset.sum_nbij' (fun B => B.map (PairsAB.blkEmb F))
    (fun S => Finset.univ.filter fun j => Pairs.blk F j ∈ S)
    (fun B _ => Finset.mem_powerset.2 (PairsAB.map_blk_subset B))
    (fun _ _ => Finset.mem_univ _) (fun B _ => PairsAB.filter_map_blk B)
    (fun S hS => PairsAB.map_filter_blk (Finset.mem_powerset.1 hS))
    (fun B _ => ?_)
  by_cases hAB : Disjoint A B
  · rw [ite_eq_left hAB, ite_eq_left ((Finset.disjoint_map _).2 hAB)]
    exact PairsAB.inner_eq hψ T a b hAB
  · rw [ite_eq_right hAB, ite_eq_right (mt (Finset.disjoint_map _).1 hAB)]

end TwistedCorrelations.Proof.P52
