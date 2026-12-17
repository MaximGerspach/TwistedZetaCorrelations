/-
  The left side of [RS1, Theorem 4.1], one partition `F` at a time: the term of a matching of
  the blocks of `F` is an integral over `U_G`, where `G` merges the matched blocks
  ([RS1, Lemma 4.1, (4.13)]).

  Outline (helpers in the namespace `Pairs`):
  1. `MP_one_one`: with `a = b = 1` only `A = B = ∅` contributes, since `Λ(1) = 0`; the
     matchings of `∅` are the involutions `τ` of the set of blocks of `F`.
  2.–4. General facts on free coordinates, `fiberPt`, `embG`; the blocks `blk F j` of `F`; the
     partition `Gτ F τ` whose blocks are the unions of `τ`-matched blocks of `F`.
  5. `τ ↦ Gτ F τ` is a bijection from the involutions onto `pairings F`.
  6.–7. For one `τ`, the change of variables `Θ : (y, v) ↦ z`, measure preserving
     (a swap, a skew product of sign flips and translations, and a reindexing
     `Free F ⊕ {pairs} ≃ Free (Gτ F τ)`), turns the term of `τ` into `subInt (Gτ F τ)`
     (`term_eq`).
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Basic

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

namespace Pairs

/-! ## 1. `MP T 1 1`: only `A = B = ∅` contributes -/

lemma eq_one_of_mem_piFinset {n : ℕ} {A B : Finset (Fin n)} {m : Fin n → ℕ}
    (hm : m ∈ Fintype.piFinset (fun ℓ => if ℓ ∈ A then (1 : ℕ).divisors else
      if ℓ ∈ B then (1 : ℕ).divisors else {1})) (i : Fin n) : m i = 1 := by
  have := Fintype.mem_piFinset.1 hm i
  split_ifs at this <;> simpa using this

/-- With `a = b = 1`, the main term `MP` reduces to its term `A = B = ∅`. -/
theorem MP_one_one {n : ℕ} (T : ℝ) (ψ : (Fin n → ℝ) → ℂ) :
    MP T 1 1 ψ = ∑ τ ∈ matchings (∅ : Finset (Fin n)),
      ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T ∅ ∅ (fun _ => 1) τ y) := by
  have hzero : ∀ A B : Finset (Fin n), (A ∪ B).Nonempty →
      ∑ m ∈ Fintype.piFinset (fun ℓ => if ℓ ∈ A then (1 : ℕ).divisors else
            if ℓ ∈ B then (1 : ℕ).divisors else {1}) with
          (∏ i ∈ A, m i) = 1 ∧ (∏ j ∈ B, m j) = 1,
        (∏ i ∈ A ∪ B, ((-(ArithmeticFunction.vonMangoldt (m i) / Real.log T) : ℝ) : ℂ)) *
          ∑ τ ∈ matchings (A ∪ B),
            ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y) = 0 := by
    intro A B ⟨i, hi⟩
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.prod_eq_zero hi, zero_mul]
    rw [eq_one_of_mem_piFinset (Finset.mem_filter.1 hm).1 i]
    simp
  unfold MP
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro B _ hB
      split_ifs
      · exact hzero ∅ B (by simpa [Finset.nonempty_iff_ne_empty] using hB)
      · rfl
    · simp
  · intro A _ hA
    refine Finset.sum_eq_zero fun B _ => ?_
    split_ifs
    · exact hzero A B ((Finset.nonempty_iff_ne_empty.2 hA).mono Finset.subset_union_left)
    · rfl
  · simp

/-! ## 2. Free coordinates, `fiberPt` and `embG` -/

/-- A coordinate is free iff a smaller element lies in its block. -/
lemma isFree_iff (P : Partn c) (ℓ : Fin c) :
    IsFree P.parts ℓ ↔ ∃ ℓ' ∈ P.part ℓ, ℓ' < ℓ := by
  constructor
  · rintro ⟨Q, hQ, hℓ, h⟩
    rwa [P.part_eq_of_mem hQ hℓ]
  · intro h
    exact ⟨P.part ℓ, P.part_mem.2 (Finset.mem_univ ℓ), P.mem_part (Finset.mem_univ ℓ), h⟩

/-- In a block, all elements but the smallest one are free. -/
lemma isFree_iff_ne_min (P : Partn c) {Q : Finset (Fin c)} (hQ : Q ∈ P.parts) {ℓ : Fin c}
    (hℓ : ℓ ∈ Q) : IsFree P.parts ℓ ↔ ℓ ≠ Q.min' ⟨ℓ, hℓ⟩ := by
  rw [isFree_iff, P.part_eq_of_mem hQ hℓ]
  constructor
  · rintro ⟨ℓ', hℓ', hlt⟩ heq
    exact absurd hlt (not_lt.2 (heq.trans_le (Q.min'_le ℓ' hℓ')))
  · intro hne
    exact ⟨Q.min' _, Q.min'_mem _, lt_of_le_of_ne (Q.min'_le ℓ hℓ) (Ne.symm hne)⟩

lemma filter_mem_eq (P : Partn c) (ℓ : Fin c) : P.parts.filter (ℓ ∈ ·) = {P.part ℓ} := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hQ, hℓ⟩
    exact (P.part_eq_of_mem hQ hℓ).symm
  · rintro rfl
    exact ⟨P.part_mem.2 (Finset.mem_univ _), P.mem_part (Finset.mem_univ _)⟩

lemma fiberPt_free (P : Partn c) (t : Finset (Fin c) → ℝ) (w : Fin c → ℝ)
    (v : {ℓ // IsFree P.parts ℓ} → ℝ) (u : {ℓ // IsFree P.parts ℓ}) :
    fiberPt P.parts t w v u.1 = v u := by
  simp [fiberPt, u.2]

lemma fiberPt_not_free (P : Partn c) (t : Finset (Fin c) → ℝ) (w : Fin c → ℝ)
    (v : {ℓ // IsFree P.parts ℓ} → ℝ) {ℓ : Fin c} (h : ¬ IsFree P.parts ℓ) :
    fiberPt P.parts t w v ℓ =
      t (P.part ℓ) - ∑ u : {ℓ // IsFree P.parts ℓ}, if u.1 ∈ P.part ℓ then v u else 0 := by
  rw [fiberPt, dite_eq_right h, ite_eq_left ⟨P.part ℓ, P.part_mem.2 (Finset.mem_univ _),
    P.mem_part (Finset.mem_univ _)⟩, filter_mem_eq, Finset.sum_singleton]

/-- The sum over a block is the sum over its free elements plus the value at its smallest
element. -/
lemma sum_free_add (P : Partn c) {Q : Finset (Fin c)} (hQ : Q ∈ P.parts) (hne : Q.Nonempty)
    (f : Fin c → ℝ) :
    (∑ u : {ℓ // IsFree P.parts ℓ}, if u.1 ∈ Q then f u.1 else 0) + f (Q.min' hne) =
      ∑ ℓ ∈ Q, f ℓ := by
  have h1 : (∑ u : {ℓ // IsFree P.parts ℓ}, if u.1 ∈ Q then f u.1 else 0) =
      ∑ ℓ ∈ Q.erase (Q.min' hne), f ℓ := by
    rw [← Finset.sum_subtype (Finset.univ.filter (IsFree P.parts)) (by simp)
      (fun ℓ => if ℓ ∈ Q then f ℓ else 0), ← Finset.sum_filter]
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hfree, hℓ⟩
      exact ⟨(isFree_iff_ne_min P hQ hℓ).1 hfree, hℓ⟩
    · rintro ⟨hne', hℓ⟩
      exact ⟨(isFree_iff_ne_min P hQ hℓ).2 hne', hℓ⟩
  rw [h1, Finset.sum_erase_add _ _ (Q.min'_mem hne)]

/-- The block sums of `fiberPt` are the prescribed values `t`. -/
lemma bsum_fiberPt (P : Partn c) (t : Finset (Fin c) → ℝ) (w : Fin c → ℝ)
    (v : {ℓ // IsFree P.parts ℓ} → ℝ) {Q : Finset (Fin c)} (hQ : Q ∈ P.parts) :
    bsum Q (fiberPt P.parts t w v) = t Q := by
  have hne := P.nonempty_of_mem_parts hQ
  rw [bsum, ← sum_free_add P hQ hne]
  have hmin : ¬ IsFree P.parts (Q.min' hne) := by
    rw [isFree_iff_ne_min P hQ (Q.min'_mem hne)]
    simp
  rw [fiberPt_not_free P t w v hmin, P.part_eq_of_mem hQ (Q.min'_mem hne)]
  have : ∀ u : {ℓ // IsFree P.parts ℓ},
      (if u.1 ∈ Q then fiberPt P.parts t w v u.1 else 0) = if u.1 ∈ Q then v u else 0 :=
    fun u => by rw [fiberPt_free]
  rw [Finset.sum_congr rfl fun u _ => this u]
  ring

/-- A point of `U_G` is determined by its free coordinates. -/
lemma embG_restrict (G : Partn c) {u : Fin c → ℝ} (hu : ∀ Q ∈ G.parts, bsum Q u = 0) :
    embG G (fun ℓ => u ℓ.1) = u := by
  funext ℓ
  by_cases h : IsFree G.parts ℓ
  · exact fiberPt_free G 0 0 (fun ℓ => u ℓ.1) ⟨ℓ, h⟩
  · rw [embG, fiberPt_not_free G _ _ _ h]
    have hQ := G.part_mem.2 (Finset.mem_univ ℓ)
    have hℓ := G.mem_part (Finset.mem_univ ℓ)
    have hmin : ℓ = (G.part ℓ).min' ⟨ℓ, hℓ⟩ := by
      by_contra hne
      exact h ((isFree_iff_ne_min G hQ hℓ).2 hne)
    have := sum_free_add G hQ ⟨ℓ, hℓ⟩ u
    rw [← hmin, ← bsum, hu _ hQ] at this
    simp only [Pi.zero_apply]
    linarith

/-! ## 3. The blocks of `F`, numbered by `F.parts.equivFin` -/

/-- The block of `F` with number `j`. -/
def blk (F : Partn c) (j : Fin F.parts.card) : Finset (Fin c) :=
  (F.parts.equivFin.symm j : Finset (Fin c))

/-- The number of the block of `F` containing `ℓ`. -/
def idx (F : Partn c) (ℓ : Fin c) : Fin F.parts.card :=
  F.parts.equivFin ⟨F.part ℓ, F.part_mem.2 (Finset.mem_univ ℓ)⟩

variable {F : Partn c}

lemma blk_mem (j : Fin F.parts.card) : blk F j ∈ F.parts := (F.parts.equivFin.symm j).2

lemma blk_nonempty (j : Fin F.parts.card) : (blk F j).Nonempty :=
  F.nonempty_of_mem_parts (blk_mem j)

lemma mem_blk_iff {j : Fin F.parts.card} {ℓ : Fin c} : ℓ ∈ blk F j ↔ idx F ℓ = j := by
  rw [idx, ← Equiv.eq_symm_apply, Subtype.ext_iff]
  exact (F.part_eq_iff_mem (blk_mem j)).symm

lemma mem_blk_idx (ℓ : Fin c) : ℓ ∈ blk F (idx F ℓ) := mem_blk_iff.2 rfl

lemma blk_idx (ℓ : Fin c) : blk F (idx F ℓ) = F.part ℓ :=
  ((F.part_eq_iff_mem (blk_mem _)).2 (mem_blk_idx ℓ)).symm

lemma blk_equivFin {P : Finset (Fin c)} (hP : P ∈ F.parts) :
    blk F (F.parts.equivFin ⟨P, hP⟩) = P := by
  simp [blk]

lemma blk_injective : Function.Injective (blk F) := fun _ _ h =>
  F.parts.equivFin.symm.injective (Subtype.ext h)

lemma disjoint_blk {j k : Fin F.parts.card} (h : j ≠ k) : Disjoint (blk F j) (blk F k) :=
  Finset.disjoint_left.2 fun _ h1 h2 => h ((mem_blk_iff.1 h1).symm.trans (mem_blk_iff.1 h2))

variable (F) in
/-- The smallest element of the block number `j`. -/
def rep (j : Fin F.parts.card) : Fin c := (blk F j).min' (blk_nonempty j)

lemma rep_mem (j : Fin F.parts.card) : rep F j ∈ blk F j := Finset.min'_mem _ _

lemma idx_rep (j : Fin F.parts.card) : idx F (rep F j) = j := mem_blk_iff.1 (rep_mem j)

lemma rep_le {j : Fin F.parts.card} {ℓ : Fin c} (h : ℓ ∈ blk F j) : rep F j ≤ ℓ :=
  Finset.min'_le _ _ h

lemma rep_injective : Function.Injective (rep F) := fun j k h => by
  rw [← idx_rep j, h, idx_rep]

lemma isFree_iff_ne_rep (ℓ : Fin c) : IsFree F.parts ℓ ↔ ℓ ≠ rep F (idx F ℓ) :=
  isFree_iff_ne_min F (blk_mem _) (mem_blk_idx ℓ)

lemma not_free_rep (j : Fin F.parts.card) : ¬ IsFree F.parts (rep F j) := by
  rw [isFree_iff_ne_rep, idx_rep]
  exact fun h => h rfl

lemma isFree_F_iff (ℓ : Fin c) : IsFree F.parts ℓ ↔ ∃ ℓ', idx F ℓ' = idx F ℓ ∧ ℓ' < ℓ := by
  rw [isFree_iff, ← blk_idx]
  simp only [mem_blk_iff]

/-! ## 4. The partition `G` attached to a matching `τ` of the blocks of `F` -/

variable (F) in
/-- The smaller of the numbers of the block of `ℓ` and of the block matched with it. -/
def key (τ : Equiv.Perm (Fin F.parts.card)) (ℓ : Fin c) : Fin F.parts.card :=
  min (idx F ℓ) (τ (idx F ℓ))

variable (F) in
/-- The partition whose blocks are the unions `P ∪ τ P` of matched blocks of `F`. -/
def Gτ (τ : Equiv.Perm (Fin F.parts.card)) : Partn c := by
  classical exact Finpartition.ofSetoid (Setoid.ker (key F τ))

lemma min_eq_min_iff {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : Function.Involutive τ)
    {j k : Fin n} : min j (τ j) = min k (τ k) ↔ k = j ∨ k = τ j := by
  constructor
  · intro h
    rcases min_choice j (τ j) with h1 | h1 <;> rcases min_choice k (τ k) with h2 | h2 <;>
      rw [h1, h2] at h
    · exact Or.inl h.symm
    · right
      rw [h, hτ]
    · exact Or.inr h.symm
    · exact Or.inl (τ.injective h).symm
  · rintro (rfl | rfl)
    · rfl
    · rw [hτ, min_comm]

variable {τ : Equiv.Perm (Fin F.parts.card)}

lemma mem_part_Gτ (hτ : Function.Involutive τ) {ℓ ℓ' : Fin c} :
    ℓ' ∈ (Gτ F τ).part ℓ ↔ idx F ℓ' = idx F ℓ ∨ idx F ℓ' = τ (idx F ℓ) := by
  classical
  unfold Gτ
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  exact min_eq_min_iff hτ

lemma part_Gτ (hτ : Function.Involutive τ) (ℓ : Fin c) :
    (Gτ F τ).part ℓ = blk F (idx F ℓ) ∪ blk F (τ (idx F ℓ)) := by
  ext ℓ'
  rw [mem_part_Gτ hτ, Finset.mem_union, mem_blk_iff, mem_blk_iff]

lemma isFree_Gτ_iff (hτ : Function.Involutive τ) (ℓ : Fin c) :
    IsFree (Gτ F τ).parts ℓ ↔ ∃ ℓ', (idx F ℓ' = idx F ℓ ∨ idx F ℓ' = τ (idx F ℓ)) ∧ ℓ' < ℓ := by
  rw [isFree_iff]
  simp only [mem_part_Gτ hτ]

/-! ## 5. Matchings of the blocks of `F` correspond to pairings of `F` -/

lemma involutive_of_mem_matchings {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (h : τ ∈ matchings (∅ : Finset (Fin n))) : Function.Involutive τ := by
  have h1 := (Finset.mem_filter.1 h).2.1
  intro j
  simpa [Equiv.Perm.mul_apply] using congrArg (fun σ : Equiv.Perm (Fin n) => σ j) h1

lemma mem_matchings_of_involutive {n : ℕ} {τ : Equiv.Perm (Fin n)}
    (h : Function.Involutive τ) : τ ∈ matchings (∅ : Finset (Fin n)) := by
  simp only [matchings, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    IsEmpty.forall_iff, implies_true, and_true]
  ext j
  simp [Equiv.Perm.mul_apply, h j]

lemma part_subset_of_le {F G : Partn c} (hle : F ≤ G) (ℓ : Fin c) : F.part ℓ ⊆ G.part ℓ := by
  obtain ⟨Q, hQ, hsub⟩ := hle (F.part_mem.2 (Finset.mem_univ ℓ))
  rw [G.part_eq_of_mem hQ (hsub (F.mem_part (Finset.mem_univ ℓ)))]
  exact hsub

lemma isFree_mono {F G : Partn c} (hle : F ≤ G) {ℓ : Fin c} (h : IsFree F.parts ℓ) :
    IsFree G.parts ℓ := by
  rw [isFree_iff] at h ⊢
  obtain ⟨ℓ', h1, h2⟩ := h
  exact ⟨ℓ', part_subset_of_le hle ℓ h1, h2⟩

/-- A partition is determined by the blocks of the points. -/
lemma partn_ext {P Q : Partn c} (h : ∀ ℓ ℓ', ℓ' ∈ P.part ℓ ↔ ℓ' ∈ Q.part ℓ) : P = Q := by
  have hpart : ∀ ℓ, P.part ℓ = Q.part ℓ := fun ℓ => Finset.ext (h ℓ)
  ext R
  constructor
  · intro hR
    obtain ⟨ℓ, hℓ⟩ := P.nonempty_of_mem_parts hR
    rw [← P.part_eq_of_mem hR hℓ, hpart]
    exact Q.part_mem.2 (Finset.mem_univ ℓ)
  · intro hR
    obtain ⟨ℓ, hℓ⟩ := Q.nonempty_of_mem_parts hR
    rw [← Q.part_eq_of_mem hR hℓ, ← hpart]
    exact P.part_mem.2 (Finset.mem_univ ℓ)

/-- `G_τ` pairs the blocks of `F`. -/
lemma pairing_Gτ (hτ : Function.Involutive τ) : Pairing F (Gτ F τ) := by
  constructor
  · intro P hP
    obtain ⟨ℓ, hℓ⟩ := F.nonempty_of_mem_parts hP
    refine ⟨(Gτ F τ).part ℓ, (Gτ F τ).part_mem.2 (Finset.mem_univ ℓ), fun ℓ' hℓ' => ?_⟩
    rw [mem_part_Gτ hτ]
    left
    rw [← F.part_eq_of_mem hP hℓ, ← blk_idx] at hℓ'
    exact mem_blk_iff.1 hℓ'
  · intro Q hQ
    obtain ⟨ℓ, hℓ⟩ := (Gτ F τ).nonempty_of_mem_parts hQ
    rw [← (Gτ F τ).part_eq_of_mem hQ hℓ, part_Gτ hτ]
    calc (F.parts.filter (· ⊆ blk F (idx F ℓ) ∪ blk F (τ (idx F ℓ)))).card
        ≤ ({blk F (idx F ℓ), blk F (τ (idx F ℓ))} : Finset (Finset (Fin c))).card := by
          apply Finset.card_le_card
          intro P hP
          rw [Finset.mem_filter] at hP
          obtain ⟨ℓ', hℓ'⟩ := F.nonempty_of_mem_parts hP.1
          have h1 : P = blk F (idx F ℓ') := by rw [blk_idx, F.part_eq_of_mem hP.1 hℓ']
          rcases Finset.mem_union.1 (hP.2 hℓ') with h | h <;> rw [mem_blk_iff] at h <;>
            simp [h1, h]
      _ ≤ 2 := Finset.card_le_two

lemma Gτ_injective {τ₁ τ₂ : Equiv.Perm (Fin F.parts.card)} (h₁ : Function.Involutive τ₁)
    (h₂ : Function.Involutive τ₂) (h : Gτ F τ₁ = Gτ F τ₂) : τ₁ = τ₂ := by
  have key : ∀ {σ σ' : Equiv.Perm (Fin F.parts.card)}, Function.Involutive σ →
      Function.Involutive σ' → Gτ F σ = Gτ F σ' → ∀ j, σ j = j ∨ σ j = σ' j := by
    intro σ σ' hσ hσ' hG j
    have : rep F (σ j) ∈ (Gτ F σ).part (rep F j) := by
      rw [mem_part_Gτ hσ, idx_rep, idx_rep]
      exact Or.inr rfl
    rw [hG, mem_part_Gτ hσ', idx_rep, idx_rep] at this
    exact this
  refine Equiv.ext fun j => ?_
  rcases key h₁ h₂ h j with h1 | h1 <;> rcases key h₂ h₁ h.symm j with h2 | h2
  · exact h1.trans h2.symm
  · exact h2.symm
  · exact h1
  · exact h1

lemma eq_of_card_le_two {α : Type*} {s : Finset α} (hs : s.card ≤ 2) {a b d : α} (ha : a ∈ s)
    (hb : b ∈ s) (hd : d ∈ s) (hab : a ≠ b) (had : a ≠ d) : b = d := by
  by_contra hbd
  exact absurd (Finset.two_lt_card.2 ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩) (not_lt.2 hs)

section Surj

variable {G : Partn c}

lemma part_eq_part_rep (hle : F ≤ G) (ℓ : Fin c) : G.part ℓ = G.part (rep F (idx F ℓ)) := by
  have : rep F (idx F ℓ) ∈ G.part ℓ :=
    part_subset_of_le hle ℓ (by rw [← blk_idx]; exact rep_mem _)
  exact (G.part_eq_of_mem (G.part_mem.2 (Finset.mem_univ ℓ)) this).symm

lemma card_same_le (hG : Pairing F G) (j : Fin F.parts.card) :
    (Finset.univ.filter fun k => G.part (rep F k) = G.part (rep F j)).card ≤ 2 := by
  calc _ ≤ (F.parts.filter (· ⊆ G.part (rep F j))).card := by
        refine Finset.card_le_card_of_injOn (blk F) (fun k hk => ?_) blk_injective.injOn
        rw [Finset.mem_coe, Finset.mem_filter] at hk ⊢
        refine ⟨blk_mem k, fun ℓ hℓ => ?_⟩
        rw [← hk.2]
        have := part_eq_part_rep hG.1 ℓ
        rw [mem_blk_iff.1 hℓ] at this
        rw [← this]
        exact G.mem_part (Finset.mem_univ ℓ)
    _ ≤ 2 := hG.2 _ (G.part_mem.2 (Finset.mem_univ _))

variable (F G) in
/-- The matching of the blocks of `F` given by a pairing `G`. -/
def τG (j : Fin F.parts.card) : Fin F.parts.card := by
  classical exact
    if h : ∃ k, k ≠ j ∧ G.part (rep F k) = G.part (rep F j) then h.choose else j

lemma τG_same (j : Fin F.parts.card) : G.part (rep F (τG F G j)) = G.part (rep F j) := by
  unfold τG
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

lemma same_iff (hG : Pairing F G) {j k : Fin F.parts.card} :
    G.part (rep F k) = G.part (rep F j) ↔ k = j ∨ k = τG F G j := by
  constructor
  · intro hk
    by_cases hkj : k = j
    · exact Or.inl hkj
    · right
      have h : ∃ k, k ≠ j ∧ G.part (rep F k) = G.part (rep F j) := ⟨k, hkj, hk⟩
      have hτ : τG F G j = h.choose := by
        unfold τG
        rw [dite_eq_left h]
      rw [hτ]
      exact eq_of_card_le_two (card_same_le hG j) (a := j) (by simp) (by simp [hk])
        (by simp [h.choose_spec.2]) (Ne.symm hkj) (Ne.symm h.choose_spec.1)
  · rintro (rfl | rfl)
    · rfl
    · exact τG_same j

lemma τG_involutive (hG : Pairing F G) : Function.Involutive (τG F G) := by
  intro j
  rcases (same_iff hG (j := τG F G j) (k := j)).1 (τG_same j).symm with h | h
  · rw [← h]
    exact h.symm
  · exact h.symm

/-- Every pairing of `F` is `G_τ` for a matching `τ`. -/
lemma Gτ_τG (hG : Pairing F G) : Gτ F ((τG_involutive hG).toPerm _) = G := by
  refine partn_ext fun ℓ ℓ' => ?_
  rw [mem_part_Gτ (by simpa using τG_involutive hG), Function.Involutive.coe_toPerm,
    ← same_iff hG, ← part_eq_part_rep hG.1, ← part_eq_part_rep hG.1]
  exact (G.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).symm

end Surj

/-! ## 6. The values of `Zpt` for `A = B = ∅` -/

section Zpt

variable {n : ℕ} {σ : Equiv.Perm (Fin n)} (T : ℝ) (m : Fin n → ℕ) (y : {i // i < σ i} → ℝ)

lemma zpt_lt (i : {i // i < σ i}) : Zpt T ∅ ∅ m σ y i.1 = -y i := by
  simp [Zpt, i.2]

lemma zpt_tau (hσ : Function.Involutive σ) (i : {i // i < σ i}) :
    Zpt T ∅ ∅ m σ y (σ i.1) = y i := by
  have h1 : ¬ σ i.1 < σ (σ i.1) := by
    rw [hσ]
    exact not_lt.2 i.2.le
  have h2 : σ (σ i.1) < σ (σ (σ i.1)) := by
    rw [hσ]
    exact i.2
  simp only [Zpt, Finset.notMem_empty, ↓reduceIte]
  rw [dite_eq_right h1, dite_eq_left h2]
  exact congrArg y (Subtype.ext (hσ i.1))

lemma zpt_fix {j : Fin n} (h : σ j = j) : Zpt T ∅ ∅ m σ y j = 0 := by
  have h1 : ¬ j < σ j := by
    rw [h]
    exact lt_irrefl j
  have h2 : ¬ σ j < σ (σ j) := by
    rw [h, h]
    exact lt_irrefl j
  simp only [Zpt, Finset.notMem_empty, ↓reduceIte]
  rw [dite_eq_right h1, dite_eq_right h2]

lemma zpt_neg (hσ : Function.Involutive σ) (j : Fin n) :
    Zpt T ∅ ∅ m σ y (σ j) = -Zpt T ∅ ∅ m σ y j := by
  rcases lt_trichotomy j (σ j) with h | h | h
  · rw [zpt_tau T m y hσ ⟨j, h⟩, zpt_lt T m y ⟨j, h⟩, neg_neg]
  · rw [← h, zpt_fix T m y h.symm, neg_zero]
  · have h' : σ j < σ (σ j) := by
      rw [hσ]
      exact h
    have := zpt_tau T m y hσ ⟨σ j, h'⟩
    rw [hσ] at this
    rw [this, zpt_lt T m y ⟨σ j, h'⟩]

end Zpt

/-! ## 7. The term of one matching `τ`: the change of variables -/

variable (F) in
/-- The block values `t_P = ξ_j` for the block `P` with number `j`. -/
def tOf (ξ : Fin F.parts.card → ℝ) (P : Finset (Fin c)) : ℝ :=
  if h : P ∈ F.parts then ξ (F.parts.equivFin ⟨P, h⟩) else 0

lemma tOf_blk (ξ : Fin F.parts.card → ℝ) (j : Fin F.parts.card) : tOf F ξ (blk F j) = ξ j := by
  simp [tOf, blk]

lemma pushF_eq (χ : (Fin c → ℝ) → ℂ) (ξ : Fin F.parts.card → ℝ) :
    pushF F χ ξ = ∫ v : Free F → ℝ, χ (fiberPt F.parts (tOf F ξ) 0 v) := rfl

variable (F τ) in
/-- The point `Φ(y, v)` of `ℝ^c` at which `χ` is evaluated in the term of `τ`. -/
def pt (T : ℝ) (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) : Fin c → ℝ :=
  fiberPt F.parts (tOf F (Zpt T ∅ ∅ (fun _ => 1) τ y)) 0 v

lemma bsum_blk_pt (T : ℝ) (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) (j : Fin F.parts.card) :
    bsum (blk F j) (pt F τ T y v) = Zpt T ∅ ∅ (fun _ => 1) τ y j := by
  rw [pt, bsum_fiberPt F _ _ _ (blk_mem j), tOf_blk]

lemma bsum_union {P P' : Finset (Fin c)} (h : Disjoint P P') (u : Fin c → ℝ) :
    bsum (P ∪ P') u = bsum P u + bsum P' u :=
  Finset.sum_union h

/-- `Φ(y, v)` lies in `U_{G_τ}`. -/
lemma bsum_Gτ_pt (hτ : Function.Involutive τ) (T : ℝ) (y : {i // i < τ i} → ℝ)
    (v : Free F → ℝ) {Q : Finset (Fin c)} (hQ : Q ∈ (Gτ F τ).parts) :
    bsum Q (pt F τ T y v) = 0 := by
  obtain ⟨ℓ, hℓ⟩ := (Gτ F τ).nonempty_of_mem_parts hQ
  rw [← (Gτ F τ).part_eq_of_mem hQ hℓ, part_Gτ hτ]
  by_cases hj : τ (idx F ℓ) = idx F ℓ
  · rw [hj, Finset.union_self, bsum_blk_pt, zpt_fix T _ y hj]
  · rw [bsum_union (disjoint_blk (Ne.symm hj)), bsum_blk_pt, bsum_blk_pt, zpt_neg T _ y hτ]
    ring

lemma union_not_mem (i : {i // i < τ i}) : blk F i.1 ∪ blk F (τ i.1) ∉ F.parts := by
  intro hF
  have h1 : F.part (rep F (τ i.1)) = blk F i.1 ∪ blk F (τ i.1) :=
    F.part_eq_of_mem hF (Finset.mem_union_right _ (rep_mem _))
  have h2 : F.part (rep F i.1) = blk F i.1 ∪ blk F (τ i.1) :=
    F.part_eq_of_mem hF (Finset.mem_union_left _ (rep_mem _))
  rw [← blk_idx, idx_rep] at h1 h2
  exact (ne_of_lt i.2) (blk_injective (h1.trans h2.symm)).symm

/-- On `Φ(y, v)`, the weight `pw` is `∏_t |y_t|`. -/
lemma pw_pt (hτ : Function.Involutive τ) (T : ℝ) (y : {i // i < τ i} → ℝ) (v : Free F → ℝ) :
    pw F (Gτ F τ) (pt F τ T y v) = ∏ t, |y t| := by
  unfold pw
  rw [← Finset.prod_filter_of_ne (p := fun Q => Q ∉ F.parts)
    (fun Q _ h hQ => h (by simp [lw, hQ]))]
  symm
  refine Finset.prod_bij (fun i _ => blk F i.1 ∪ blk F (τ i.1)) (fun i _ => ?_)
    (fun i _ i' _ h => ?_) (fun Q hQ => ?_) (fun i _ => ?_)
  · rw [Finset.mem_filter]
    have hpart : blk F i.1 ∪ blk F (τ i.1) = (Gτ F τ).part (rep F i.1) := by
      rw [part_Gτ hτ, idx_rep]
    exact ⟨hpart ▸ (Gτ F τ).part_mem.2 (Finset.mem_univ _), union_not_mem i⟩
  · have hmem : rep F i.1 ∈ blk F i'.1 ∪ blk F (τ i'.1) := h ▸ Finset.mem_union_left _ (rep_mem _)
    rw [Finset.mem_union, mem_blk_iff, mem_blk_iff, idx_rep] at hmem
    rcases hmem with h1 | h1
    · exact Subtype.ext h1
    · exfalso
      have h3 : τ i'.1 < i'.1 := by
        have := i.2
        rwa [h1, hτ] at this
      exact lt_asymm i'.2 h3
  · rw [Finset.mem_filter] at hQ
    obtain ⟨ℓ, hℓ⟩ := (Gτ F τ).nonempty_of_mem_parts hQ.1
    have hQeq : Q = blk F (idx F ℓ) ∪ blk F (τ (idx F ℓ)) := by
      rw [← part_Gτ hτ, (Gτ F τ).part_eq_of_mem hQ.1 hℓ]
    have hne : τ (idx F ℓ) ≠ idx F ℓ := by
      intro h
      apply hQ.2
      rw [hQeq, h, Finset.union_self]
      exact blk_mem _
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨⟨τ (idx F ℓ), by rw [hτ]; exact h⟩, Finset.mem_univ _, ?_⟩
      rw [hQeq]
      simp only
      rw [hτ, Finset.union_comm]
    · exact ⟨⟨idx F ℓ, h⟩, Finset.mem_univ _, hQeq.symm⟩
  · have hfilter : F.parts.filter (· ⊆ blk F i.1 ∪ blk F (τ i.1)) =
        {blk F i.1, blk F (τ i.1)} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hP, hsub⟩
        obtain ⟨ℓ, hℓ⟩ := F.nonempty_of_mem_parts hP
        rcases Finset.mem_union.1 (hsub hℓ) with h | h
        · left
          rw [← F.part_eq_of_mem hP hℓ, ← blk_idx, mem_blk_iff.1 h]
        · right
          rw [← F.part_eq_of_mem hP hℓ, ← blk_idx, mem_blk_iff.1 h]
      · rintro (rfl | rfl)
        · exact ⟨blk_mem _, Finset.subset_union_left⟩
        · exact ⟨blk_mem _, Finset.subset_union_right⟩
    have hne : blk F i.1 ≠ blk F (τ i.1) := fun h => (ne_of_lt i.2) (blk_injective h)
    rw [lw, ite_eq_right (union_not_mem i), hfilter, Finset.sum_pair hne, bsum_blk_pt,
      bsum_blk_pt, zpt_lt, zpt_tau T _ y hτ, abs_neg]
    ring

/-! ### The free coordinates of `G_τ`

`Free G_τ ≃ Free F ⊕ {pairs}`: for a pair of matched blocks, the smallest element of the block
whose smallest element is larger is free in `G_τ` but not in `F`. -/

variable (F τ) in
/-- Of the two matched blocks `i < τ i`, the one whose smallest element is larger. -/
def up (i : {i // i < τ i}) : Fin F.parts.card :=
  if rep F (τ i.1) < rep F i.1 then i.1 else τ i.1

lemma up_spec (hτ : Function.Involutive τ) (i : {i // i < τ i}) :
    (up F τ i = i.1 ∨ up F τ i = τ i.1) ∧ rep F (τ (up F τ i)) < rep F (up F τ i) := by
  unfold up
  split_ifs with h
  · exact ⟨Or.inl rfl, h⟩
  · refine ⟨Or.inr rfl, ?_⟩
    rw [hτ]
    have hne : rep F i.1 ≠ rep F (τ i.1) := fun h' => (ne_of_lt i.2) (rep_injective h')
    exact lt_of_le_of_ne (not_lt.1 h) hne

lemma up_eq_of (hτ : Function.Involutive τ) (i : {i // i < τ i}) {j : Fin F.parts.card}
    (hj : j = i.1 ∨ j = τ i.1) (hlt : rep F (τ j) < rep F j) : up F τ i = j := by
  unfold up
  rcases hj with rfl | rfl
  · rw [ite_eq_left hlt]
  · rw [hτ] at hlt
    rw [ite_eq_right (not_lt.2 hlt.le)]

lemma val_eq_min_up (hτ : Function.Involutive τ) (i : {i // i < τ i}) :
    i.1 = min (up F τ i) (τ (up F τ i)) := by
  rcases (up_spec hτ i).1 with h | h <;> rw [h]
  · exact (min_eq_left i.2.le).symm
  · rw [hτ, min_comm]
    exact (min_eq_left i.2.le).symm

lemma rep_up_free (hτ : Function.Involutive τ) (i : {i // i < τ i}) :
    IsFree (Gτ F τ).parts (rep F (up F τ i)) := by
  rw [isFree_Gτ_iff hτ]
  exact ⟨rep F (τ (up F τ i)), Or.inr (by rw [idx_rep, idx_rep]), (up_spec hτ i).2⟩

variable (τ) in
/-- `Free F ⊕ {pairs} → Free G_τ`. -/
def emb (hτ : Function.Involutive τ) : Free F ⊕ {i // i < τ i} → Free (Gτ F τ) :=
  Sum.elim (fun a => ⟨a.1, isFree_mono (pairing_Gτ hτ).1 a.2⟩)
    (fun i => ⟨rep F (up F τ i), rep_up_free hτ i⟩)

lemma emb_bijective (hτ : Function.Involutive τ) : Function.Bijective (emb τ hτ) := by
  constructor
  · rintro (a | i) (b | i') h <;> simp only [emb, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (h ▸ a.2) (not_free_rep _)
    · exact absurd (h ▸ b.2) (not_free_rep _)
    · refine congrArg Sum.inr (Subtype.ext ?_)
      rw [val_eq_min_up hτ i, val_eq_min_up hτ i', rep_injective h]
  · rintro ⟨ℓ, hℓ⟩
    by_cases hF : IsFree F.parts ℓ
    · exact ⟨Sum.inl ⟨ℓ, hF⟩, rfl⟩
    · have hrep : ℓ = rep F (idx F ℓ) := by
        rw [isFree_iff_ne_rep, not_not] at hF
        exact hF
      obtain ⟨ℓ', hidx, hlt⟩ := (isFree_Gτ_iff hτ ℓ).1 hℓ
      have hidx' : idx F ℓ' = τ (idx F ℓ) :=
        hidx.resolve_left fun h => hF ((isFree_F_iff ℓ).2 ⟨ℓ', h, hlt⟩)
      have hne : τ (idx F ℓ) ≠ idx F ℓ := fun h => hF ((isFree_F_iff ℓ).2 ⟨ℓ', hidx'.trans h, hlt⟩)
      have hlt' : rep F (τ (idx F ℓ)) < rep F (idx F ℓ) :=
        calc rep F (τ (idx F ℓ)) ≤ ℓ' := rep_le (mem_blk_iff.2 hidx')
          _ < ℓ := hlt
          _ = rep F (idx F ℓ) := hrep
      obtain ⟨i, hi⟩ : ∃ i : {i // i < τ i}, idx F ℓ = i.1 ∨ idx F ℓ = τ i.1 := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact ⟨⟨τ (idx F ℓ), by rw [hτ]; exact h⟩, Or.inr (hτ _).symm⟩
        · exact ⟨⟨idx F ℓ, h⟩, Or.inl rfl⟩
      refine ⟨Sum.inr i, Subtype.ext ?_⟩
      simp only [emb, Sum.elim_inr]
      rw [up_eq_of hτ i hi hlt', ← hrep]

/-! ### The measure preserving change of variables -/

variable (τ) in
/-- `(Free F → ℝ) × ({pairs} → ℝ) ≃ (Free G_τ → ℝ)`, through `emb`. -/
def Ψ (hτ : Function.Involutive τ) (p : (Free F → ℝ) × ({i // i < τ i} → ℝ)) :
    Free (Gτ F τ) → ℝ :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.ofBijective _ (emb_bijective hτ))
    ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p)

lemma measurePreserving_Ψ (hτ : Function.Involutive τ) :
    MeasurePreserving (Ψ τ hτ) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ)

lemma Ψ_emb (hτ : Function.Involutive τ) (v : Free F → ℝ) (w : {i // i < τ i} → ℝ)
    (x : Free F ⊕ {i // i < τ i}) : Ψ τ hτ (v, w) (emb τ hτ x) = Sum.elim v w x := by
  have : emb τ hτ x = Equiv.ofBijective _ (emb_bijective hτ) x := rfl
  rw [this, Ψ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
  cases x <;> rfl

variable (τ) in
/-- The sign with which `y_i` enters the new free coordinate of the pair `i`. -/
def sgn (i : {i // i < τ i}) : ℝ := if up F τ i = i.1 then -1 else 1

variable (τ) in
/-- The sum of the other coordinates of the block containing the new free coordinate. -/
def Lf (i : {i // i < τ i}) (v : Free F → ℝ) : ℝ :=
  ∑ u : Free F, if u.1 ∈ blk F (up F τ i) then v u else 0

variable (τ) in
/-- The change of variables `(y, v) ↦ z`: the free coordinates of `Φ(y, v)` in `U_{G_τ}`. -/
def Θ (hτ : Function.Involutive τ) (p : ({i // i < τ i} → ℝ) × (Free F → ℝ)) :
    Free (Gτ F τ) → ℝ :=
  Ψ τ hτ (p.2, fun i => sgn τ i * p.1 i - Lf τ i p.2)

lemma measurePreserving_affine {s : ℝ} (hs : s = 1 ∨ s = -1) (a : ℝ) :
    MeasurePreserving (fun r : ℝ => s * r - a) volume volume := by
  rcases hs with rfl | rfl
  · simpa using measurePreserving_sub_right volume a
  · have := (measurePreserving_sub_right volume a).comp (Measure.measurePreserving_neg volume)
    simpa [Function.comp_def] using this

lemma continuous_Lf (i : {i // i < τ i}) : Continuous (Lf (F := F) τ i) := by
  refine continuous_finsetSum _ fun u _ => ?_
  split_ifs
  · exact continuous_apply u
  · exact continuous_const

lemma measurePreserving_Θ (hτ : Function.Involutive τ) :
    MeasurePreserving (Θ τ hτ) (volume.prod volume) volume := by
  have hg : ∀ v : Free F → ℝ, MeasurePreserving
      (fun w : {i // i < τ i} → ℝ => fun i => sgn τ i * w i - Lf τ i v) volume volume := by
    intro v
    refine volume_preserving_pi (f := fun i r => sgn τ i * r - Lf τ i v) fun i => ?_
    refine measurePreserving_affine ?_ _
    unfold sgn
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hgm : Measurable (Function.uncurry fun (v : Free F → ℝ) (w : {i // i < τ i} → ℝ) =>
      fun i => sgn τ i * w i - Lf τ i v) := by
    refine Continuous.measurable (continuous_pi fun i => ?_)
    exact (continuous_const.mul ((continuous_apply i).comp continuous_snd)).sub
      ((continuous_Lf i).comp continuous_fst)
  have hS := (MeasurePreserving.id (volume : Measure (Free F → ℝ))).skew_product hgm
    (Filter.Eventually.of_forall fun v => (hg v).map_eq)
  exact ((measurePreserving_Ψ hτ).comp hS).comp Measure.measurePreserving_swap

/-- The coordinates of `Θ(y, v)` are those of `Φ(y, v)`. -/
lemma Θ_apply (hτ : Function.Involutive τ) (T : ℝ) (y : {i // i < τ i} → ℝ) (v : Free F → ℝ)
    (ℓ : Free (Gτ F τ)) : Θ τ hτ (y, v) ℓ = pt F τ T y v ℓ.1 := by
  obtain ⟨x, rfl⟩ := (emb_bijective hτ).2 ℓ
  rw [Θ, Ψ_emb]
  rcases x with a | i
  · exact (fiberPt_free F _ 0 v a).symm
  · simp only [Sum.elim_inr, emb]
    rw [pt, fiberPt_not_free F _ _ _ (not_free_rep _), ← blk_idx, idx_rep, tOf_blk]
    congr 1
    unfold sgn
    rcases (up_spec hτ i).1 with h | h
    · rw [ite_eq_left h, h, zpt_lt]
      ring
    · rw [ite_eq_right (by rw [h]; exact (ne_of_lt i.2).symm), h, zpt_tau T _ y hτ]
      ring

lemma embG_Θ (hτ : Function.Involutive τ) (T : ℝ) (y : {i // i < τ i} → ℝ)
    (v : Free F → ℝ) : embG (Gτ F τ) (Θ τ hτ (y, v)) = pt F τ T y v := by
  have : Θ τ hτ (y, v) = fun ℓ => pt F τ T y v ℓ.1 := funext (Θ_apply hτ T y v)
  rw [this, embG_restrict _ fun Q hQ => bsum_Gτ_pt hτ T y v hQ]

lemma continuous_pw (F G : Partn c) : Continuous fun u => (pw F G u : ℂ) := by
  refine Complex.continuous_ofReal.comp (continuous_finsetProd _ fun Q _ => ?_)
  unfold lw
  split_ifs
  · exact continuous_const
  · exact (continuous_finsetSum _ fun P _ =>
      (continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ).abs).div_const 2

/-- **The term of one matching** `τ`: `∫ ∏|y_t| χ_F(Z(y)) dy = ∫_{U_{G_τ}} pw · χ`. -/
theorem term_eq {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) (hτ : Function.Involutive τ) (T : ℝ) :
    ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * pushF F χ (Zpt T ∅ ∅ (fun _ => 1) τ y) =
      subInt (Gτ F τ) (fun u => (pw F (Gτ F τ) u : ℂ)) χ := by
  set G := Gτ F τ
  set g : (Free G → ℝ) → ℂ := fun z => (pw F G (embG G z) : ℂ) * χ (embG G z) with hg_def
  have hg : Integrable g := integrable_subInt G (continuous_pw F G) hχ
  have hΘ := measurePreserving_Θ hτ
  have hgΘ : Integrable (g ∘ Θ τ hτ) (volume.prod volume) := hΘ.integrable_comp_of_integrable hg
  calc ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * pushF F χ (Zpt T ∅ ∅ (fun _ => 1) τ y)
      = ∫ y, ∫ v, (g ∘ Θ τ hτ) (y, v) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [pushF_eq]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        simp only [Function.comp, hg_def, G, embG_Θ hτ T y v, pw_pt hτ T y v]
        rfl
    _ = ∫ p, (g ∘ Θ τ hτ) p ∂(volume.prod volume) := (integral_prod _ hgΘ).symm
    _ = ∫ z, g z ∂(Measure.map (Θ τ hτ) (volume.prod volume)) :=
        (integral_map hΘ.measurable.aemeasurable (hΘ.map_eq ▸ hg.aestronglyMeasurable)).symm
    _ = subInt G (fun u => (pw F G u : ℂ)) χ := by
        rw [hΘ.map_eq]
        rfl

end Pairs

/-- `MP T 1 1 χ_F = Σ_{G pairing the blocks of F} ∫_{U_G} ∏_t |y_t| χ`. -/
theorem MP_one_pushF {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) (F : Partn c) (T : ℝ) :
    MP T 1 1 (pushF F χ) = ∑ G ∈ pairings F, subInt G (fun u => (pw F G u : ℂ)) χ := by
  rw [Pairs.MP_one_one]
  refine Finset.sum_bij (fun τ _ => Pairs.Gτ F τ) (fun τ hτ => ?_) (fun τ₁ h₁ τ₂ h₂ h => ?_)
    (fun G hG => ?_) (fun τ hτ => ?_)
  · simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Pairs.pairing_Gτ (Pairs.involutive_of_mem_matchings hτ)
  · exact Pairs.Gτ_injective (Pairs.involutive_of_mem_matchings h₁)
      (Pairs.involutive_of_mem_matchings h₂) h
  · simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    exact ⟨_, Pairs.mem_matchings_of_involutive (by simpa using Pairs.τG_involutive hG),
      Pairs.Gτ_τG hG⟩
  · exact Pairs.term_eq hχ (Pairs.involutive_of_mem_matchings hτ) T

end TwistedCorrelations.Proof.RS41
