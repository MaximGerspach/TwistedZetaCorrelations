/-
  Section 5 of the paper, proof of Proposition 5.2 [Prop4.2]: rearranging the main terms,
  `MPtil = MP`.

  Exchange the order of summation as in the paper: `(𝒮, 𝓘, 𝓙)` with `𝓘 ⊆ 𝒮₊`, `𝓙 ⊆ 𝒮₋`,
  `|𝓘| = |𝓙|` corresponds bijectively to `(𝒜, ℬ, 𝓘, 𝓙)` pairwise disjoint with `|𝓘| = |𝓙|`,
  via `𝒜 = 𝒮₊ \ 𝓘`, `ℬ = 𝒮₋ \ 𝓙` and `𝒮 = Sof 𝒜 ℬ 𝓘 𝓙`.  `Dset 𝒮 𝓘 𝓙 a b` is the set of `m` in
  `MP` for `(𝒜, ℬ)`, and the weight is the same.  For fixed `(𝒜, ℬ, m)` the remaining sum over
  `(𝓘, 𝓙, σ)` is `Sec5.orient`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec5.Orient

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5

namespace RegroupAux

variable {n : ℕ}

lemma plus_Sof (A B I J : Finset (Fin n)) :
    Finset.univ.filter (fun i => Sof A B I J i = Kind.plus) = A ∪ I := by
  ext ℓ
  simp only [Finset.mem_filter_univ]
  simp only [Sof]
  split_ifs with h1 h2 <;> simp_all

lemma minus_Sof {A B I J : Finset (Fin n)} (h : Disjoint (A ∪ I) (B ∪ J)) :
    Finset.univ.filter (fun j => Sof A B I J j = Kind.minus) = B ∪ J := by
  ext ℓ
  simp only [Finset.mem_filter_univ]
  simp only [Sof]
  split_ifs with h1 h2
  · simp only [false_iff]
    exact fun h3 => Finset.disjoint_left.1 h h1 h3
  · simp [h2]
  · simp [h2]

/-- `Sof` inverts `S ↦ (S₊ \ I, S₋ \ J)`. -/
lemma Sof_sdiff {S : Fin n → Kind} {I J : Finset (Fin n)} (hI : ∀ i ∈ I, S i = Kind.plus)
    (hJ : ∀ j ∈ J, S j = Kind.minus) :
    Sof (Finset.univ.filter (fun i => S i = Kind.plus) \ I)
      (Finset.univ.filter (fun j => S j = Kind.minus) \ J) I J = S := by
  funext ℓ
  simp only [Sof, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter_univ]
  by_cases hl : ℓ ∈ I
  · simp [hl, hI ℓ hl]
  by_cases hl' : ℓ ∈ J
  · simp [hl, hl', hJ ℓ hl']
  cases h : S ℓ <;> simp [hl, hl']

/-- For fixed disjoint `𝓘, 𝓙`, the sum over `𝒮` with `𝓘 ⊆ 𝒮₊`, `𝓙 ⊆ 𝒮₋` is the sum over
`(𝒜, ℬ)` disjoint and disjoint from `𝓘 ∪ 𝓙`. -/
lemma sum_S (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) {I J : Finset (Fin n)} (hIJ : Disjoint I J) :
    ∑ S : Fin n → Kind, (if (∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) then
      ∑ m₀ ∈ Dset S I J a b,
        (∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
            (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
          ((-(vonMangoldt (m₀ i) / Real.log T) : ℝ) : ℂ)) * oint T ψ S m₀ I J else 0) =
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B ∧ Disjoint (I ∪ J) (A ∪ B) then
        ∑ m ∈ Fintype.piFinset (fun ℓ => if ℓ ∈ A then a.divisors else
              if ℓ ∈ B then b.divisors else {1}) with
            (∏ i ∈ A, m i) = a ∧ (∏ j ∈ B, m j) = b,
          (∏ i ∈ A ∪ B, ((-(vonMangoldt (m i) / Real.log T) : ℝ) : ℂ)) *
            oint T ψ (Sof A B I J) m I J
      else 0 := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => (Finset.univ.filter (fun i => S i = Kind.plus) \ I,
      Finset.univ.filter (fun j => S j = Kind.minus) \ J)) (fun p => Sof p.1 p.2 I J)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter_univ] at hS ⊢
    refine ⟨Finset.disjoint_left.2 fun x hx hy => ?_, Finset.disjoint_left.2 fun x hx hy => ?_⟩
    · simp only [Finset.mem_sdiff, Finset.mem_filter_univ] at hx hy
      rw [hx.1] at hy
      exact absurd hy.1 (by decide)
    · simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter_univ] at hx hy
      rcases hx with hx | hx
      · rcases hy with hy | hy
        · exact hy.2 hx
        · rw [hS.1 x hx] at hy; exact absurd hy.1 (by decide)
      · rcases hy with hy | hy
        · rw [hS.2 x hx] at hy; exact absurd hy.1 (by decide)
        · exact hy.2 hx
  · rintro ⟨A, B⟩ hp
    simp only [Finset.mem_filter_univ] at hp ⊢
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · simp [Sof, hi]
    · have h1 : j ∉ A ∪ B := Finset.disjoint_left.1 hp.2 (Finset.mem_union_right _ hj)
      have h2 : j ∉ I := Finset.disjoint_right.1 hIJ hj
      simp only [Finset.mem_union, not_or] at h1
      simp [Sof, hj, h1.1, h2]
  · intro S hS
    simp only [Finset.mem_filter_univ] at hS
    exact Sof_sdiff hS.1 hS.2
  · rintro ⟨A, B⟩ hp
    simp only [Finset.mem_filter_univ] at hp
    obtain ⟨hAB, hD⟩ := hp
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right] at hD
    have hdis : Disjoint (A ∪ I) (B ∪ J) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hAB, hD.2.1.symm⟩, hD.1.2, hIJ⟩
    rw [plus_Sof, minus_Sof hdis, Finset.union_sdiff_cancel_right hD.1.1.symm,
      Finset.union_sdiff_cancel_right hD.2.2.symm]
  · intro S hS
    simp only [Finset.mem_filter_univ] at hS
    simp only
    rw [Sof_sdiff hS.1 hS.2]
    rfl

/-- Reordering four sums over a fintype. -/
lemma sum_swap4 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → α → M) :
    ∑ I, ∑ J, ∑ A, ∑ B, f I J A B = ∑ A, ∑ B, ∑ I, ∑ J, f I J A B :=
  calc ∑ I, ∑ J, ∑ A, ∑ B, f I J A B = ∑ I, ∑ A, ∑ J, ∑ B, f I J A B :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ A, ∑ I, ∑ J, ∑ B, f I J A B := Finset.sum_comm
    _ = ∑ A, ∑ I, ∑ B, ∑ J, f I J A B :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ A, ∑ B, ∑ I, ∑ J, f I J A B := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The summand shared by both sides: `Σ_m ∏_{𝒜 ∪ ℬ} (-Λ(m)/log T) · oint` for `𝒮 = Sof 𝒜 ℬ 𝓘 𝓙`. -/
def H (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (A B I J : Finset (Fin n)) : ℂ :=
  ∑ m ∈ Fintype.piFinset (fun ℓ => if ℓ ∈ A then a.divisors else
        if ℓ ∈ B then b.divisors else {1}) with
      (∏ i ∈ A, m i) = a ∧ (∏ j ∈ B, m j) = b,
    (∏ i ∈ A ∪ B, ((-(vonMangoldt (m i) / Real.log T) : ℝ) : ℂ)) * oint T ψ (Sof A B I J) m I J

end RegroupAux

open RegroupAux in
/-- The main terms of Proposition 5.2, rearranged. -/
theorem MPtil_eq {n : ℕ} (T : ℝ) (a b : ℕ) {M σ : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hψ : Tame M ψ)
    (hs : SuppIn σ ψ) (hσ : σ < 2) :
    MPtil T a b ψ = MP T a b ψ := by
  have hL : MPtil T a b ψ = ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if Disjoint A B ∧ (Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card) then
          H T a b ψ A B I J else 0 := by
    unfold MPtil
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : Disjoint I J ∧ I.card = J.card
    · simp only [eq_true h.1, eq_true h.2, and_true, true_and]
      exact sum_S T a b ψ h.1
    · have h1 : ∀ S : Fin n → Kind, ¬((∀ i ∈ I, S i = Kind.plus) ∧
          (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card) := by
        rintro S ⟨hI, hJ, hc⟩
        refine h ⟨Finset.disjoint_left.2 fun x hx hx' => ?_, hc⟩
        exact absurd ((hI x hx).symm.trans (hJ x hx')) (by decide)
      have h2 : ∀ A B : Finset (Fin n), ¬(Disjoint A B ∧
          (Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card)) :=
        fun _ _ hc => h ⟨hc.2.1, hc.2.2.2⟩
      simp only [h1, h2, ↓reduceIte, Finset.sum_const_zero]
  have hR : MP T a b ψ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        if Disjoint A B ∧ (Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card) then
          H T a b ψ A B I J else 0 := by
    unfold MP
    refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
    by_cases hAB : Disjoint A B
    · have key : ∀ m : Fin n → ℕ, (∑ τ ∈ matchings (A ∪ B),
          ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y)) =
          ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
            if Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card then
              oint T ψ (Sof A B I J) m I J else 0 :=
        fun m => (orient T hAB m hψ hs hσ).symm
      simp only [hAB, true_and, ↓reduceIte, key, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
      rfl
    · simp only [hAB, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hL, hR, sum_swap4]

end TwistedCorrelations.Proof.Sec5
