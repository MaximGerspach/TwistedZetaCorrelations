/-
  The regrouping at the start of the proof of Proposition 5.2: the sum over partitions `F`
  of `{1, …, n}` and blocks `S_𝒜`, `S_ℬ` of `F` becomes a sum over `(𝒜, ℬ, 𝒞)` and
  partitions `F_𝒜`, `F_ℬ`, `F_𝒞` of the three sets, with `μ(F) = μ(F_𝒜) μ(F_ℬ) μ(F_𝒞)`.
  Here `F_𝒞` and its pairings are partitions of `{1, …, |𝒞|}`, transported to `𝒞` by the
  increasing enumeration.
-/
import LeanAI.TwistedCorrelations.Proof.P52.Defs

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

namespace Regroup

variable {c : ℕ}

/-! ## The increasing enumeration of `C` -/

section Lift

variable {C : Finset (Fin n)} (hc : C.card = c)

theorem mem_liftC {S : Finset (Fin c)} {x : Fin n} :
    x ∈ liftC hc S ↔ ∃ j ∈ S, C.orderEmbOfFin hc j = x := by
  simp [liftC]

theorem emb_mem_liftC {S : Finset (Fin c)} {j : Fin c} :
    C.orderEmbOfFin hc j ∈ liftC hc S ↔ j ∈ S :=
  Finset.mem_map' _

theorem liftC_subset (S : Finset (Fin c)) : liftC hc S ⊆ C := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := (mem_liftC hc).1 hx
  exact C.orderEmbOfFin_mem hc j

theorem liftC_subset_liftC {S S' : Finset (Fin c)} : liftC hc S ⊆ liftC hc S' ↔ S ⊆ S' :=
  Finset.map_subset_map

theorem liftC_injective : Function.Injective (liftC hc) :=
  Finset.map_injective _

theorem card_liftC (S : Finset (Fin c)) : (liftC hc S).card = S.card :=
  Finset.card_map _

theorem bsum_liftC (S : Finset (Fin c)) (u : Fin n → ℝ) :
    bsum (liftC hc S) u = bsum S (restrictC hc u) := by
  simp [bsum, liftC, restrictC, Finset.sum_map]

/-- `liftC` as an embedding. -/
def liftE : Finset (Fin c) ↪ Finset (Fin n) := ⟨liftC hc, liftC_injective hc⟩

theorem liftE_apply (S : Finset (Fin c)) : liftE hc S = liftC hc S := rfl

theorem exists_emb {x : Fin n} (hx : x ∈ C) : ∃ i, C.orderEmbOfFin hc i = x := by
  have : x ∈ Set.range (C.orderEmbOfFin hc) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  exact this

theorem emb_symm {x : Fin n} (hx : x ∈ C) :
    C.orderEmbOfFin hc ((C.orderIsoOfFin hc).symm ⟨x, hx⟩) = x := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem symm_emb (i : Fin c) (h : C.orderEmbOfFin hc i ∈ C) :
    (C.orderIsoOfFin hc).symm ⟨C.orderEmbOfFin hc i, h⟩ = i := by
  rw [OrderIso.symm_apply_eq]
  rfl

end Lift

/-! ## Restriction of a partition to `C` -/

section Res

variable {C : Finset (Fin n)} (hc : C.card = c)

/-- The partition of `{1, …, c}` induced by `F` through the increasing enumeration of `C`. -/
def resC (F : Partn n) : Partn c := by
  classical exact Finpartition.ofSetoid (Setoid.ker fun i => F.part (C.orderEmbOfFin hc i))

theorem mem_part_resC {F : Partn n} {i j : Fin c} :
    j ∈ (resC hc F).part i ↔ C.orderEmbOfFin hc j ∈ F.part (C.orderEmbOfFin hc i) := by
  classical
  unfold resC
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def,
    F.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _), eq_comm]

theorem liftC_part_resC {F : Partn n} {i : Fin c} (h : F.part (C.orderEmbOfFin hc i) ⊆ C) :
    liftC hc ((resC hc F).part i) = F.part (C.orderEmbOfFin hc i) := by
  ext x
  rw [mem_liftC]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_part_resC hc).1 hj
  · intro hx
    obtain ⟨j, rfl⟩ := exists_emb hc (h hx)
    exact ⟨j, (mem_part_resC hc).2 hx, rfl⟩

end Res

/-! ## General facts on partitions -/

section Gen

variable {m : ℕ}

theorem le_iff_part {F G : Partn m} : F ≤ G ↔ ∀ ℓ, F.part ℓ ⊆ G.part ℓ := by
  constructor
  · exact fun h ℓ => RegroupL.part_subset_part h ℓ
  · intro h P hP
    obtain ⟨ℓ, hℓ⟩ := F.nonempty_of_mem_parts hP
    refine ⟨G.part ℓ, RegroupL.part_mem_parts G ℓ, ?_⟩
    rw [← F.part_eq_of_mem hP hℓ]
    exact h ℓ

theorem filter_subset_self {s : Finset (Fin m)} (P : Finpartition s) {Q : Finset (Fin m)}
    (hQ : Q ∈ P.parts) : P.parts.filter (· ⊆ Q) = {Q} := by
  ext X
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hX, hXQ⟩
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hX
    exact P.eq_of_mem_parts hX hQ hx (hXQ hx)
  · rintro rfl
    exact ⟨hQ, subset_rfl⟩

theorem eq_empty_of_subset_compl {s P : Finset (Fin m)} (h1 : P ⊆ s) (h2 : P ⊆ sᶜ) : P = ∅ := by
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  exact Finset.mem_compl.1 (h2 hx) (h1 hx)

end Gen

/-! ## Gluing -/

section Glue

variable {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
  (hc : ((A ∪ B)ᶜ).card = c)

theorem notMem_A_of_C {ℓ : Fin n} (h : ℓ ∈ (A ∪ B)ᶜ) : ℓ ∉ A := fun h' =>
  Finset.mem_compl.1 h (Finset.mem_union_left _ h')

theorem notMem_B_of_C {ℓ : Fin n} (h : ℓ ∈ (A ∪ B)ᶜ) : ℓ ∉ B := fun h' =>
  Finset.mem_compl.1 h (Finset.mem_union_right _ h')

theorem mem_C_of {ℓ : Fin n} (hA : ℓ ∉ A) (hB : ℓ ∉ B) : ℓ ∈ (A ∪ B)ᶜ := by
  simp [hA, hB]

theorem gluePart_of_mem_A (G : Partn c) {ℓ : Fin n} (h : ℓ ∈ A) :
    gluePart FA FB hc G ℓ = FA.part ℓ := by
  unfold gluePart
  exact ite_eq_left h

theorem gluePart_of_mem_B (hAB : Disjoint A B) (G : Partn c) {ℓ : Fin n} (h : ℓ ∈ B) :
    gluePart FA FB hc G ℓ = FB.part ℓ := by
  unfold gluePart
  rw [ite_eq_right (Finset.disjoint_right.1 hAB h), ite_eq_left h]

theorem gluePart_emb (G : Partn c) (i : Fin c) :
    gluePart FA FB hc G ((A ∪ B)ᶜ.orderEmbOfFin hc i) = liftC hc (G.part i) := by
  have h := (A ∪ B)ᶜ.orderEmbOfFin_mem hc i
  unfold gluePart
  rw [ite_eq_right (notMem_A_of_C h), ite_eq_right (notMem_B_of_C h), dite_eq_left h,
    symm_emb]

theorem mem_gluePart_self (G : Partn c) (ℓ : Fin n) : ℓ ∈ gluePart FA FB hc G ℓ := by
  by_cases hA : ℓ ∈ A
  · rw [gluePart_of_mem_A FA FB hc G hA]
    exact FA.mem_part_self.2 hA
  by_cases hB : ℓ ∈ B
  · unfold gluePart
    rw [ite_eq_right hA, ite_eq_left hB]
    exact FB.mem_part_self.2 hB
  obtain ⟨i, rfl⟩ := exists_emb hc (mem_C_of hA hB)
  rw [gluePart_emb, emb_mem_liftC]
  exact RegroupL.mem_part G i

theorem gluePart_eq_of_mem (hAB : Disjoint A B) (G : Partn c) {ℓ ℓ' : Fin n}
    (h : ℓ' ∈ gluePart FA FB hc G ℓ) : gluePart FA FB hc G ℓ' = gluePart FA FB hc G ℓ := by
  by_cases hA : ℓ ∈ A
  · rw [gluePart_of_mem_A FA FB hc G hA] at h ⊢
    have h' : ℓ' ∈ A := FA.part_subset ℓ h
    rw [gluePart_of_mem_A FA FB hc G h']
    exact FA.part_eq_of_mem (FA.part_mem.2 hA) h
  by_cases hB : ℓ ∈ B
  · rw [gluePart_of_mem_B FA FB hc hAB G hB] at h ⊢
    have h' : ℓ' ∈ B := FB.part_subset ℓ h
    rw [gluePart_of_mem_B FA FB hc hAB G h']
    exact FB.part_eq_of_mem (FB.part_mem.2 hB) h
  obtain ⟨i, rfl⟩ := exists_emb hc (mem_C_of hA hB)
  rw [gluePart_emb] at h ⊢
  obtain ⟨j, hj, rfl⟩ := (mem_liftC hc).1 h
  rw [gluePart_emb, RegroupL.part_eq_part_of_mem hj]

theorem part_glue (hAB : Disjoint A B) (G : Partn c) (ℓ : Fin n) :
    (glue FA FB hc G).part ℓ = gluePart FA FB hc G ℓ := by
  classical
  ext ℓ'
  unfold glue
  rw [Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  constructor
  · intro h
    rw [h]
    exact mem_gluePart_self FA FB hc G ℓ'
  · intro h
    exact (gluePart_eq_of_mem FA FB hc hAB G h).symm

theorem part_glue_A (hAB : Disjoint A B) (G : Partn c) {ℓ : Fin n} (h : ℓ ∈ A) :
    (glue FA FB hc G).part ℓ = FA.part ℓ := by
  rw [part_glue FA FB hc hAB, gluePart_of_mem_A FA FB hc G h]

theorem part_glue_B (hAB : Disjoint A B) (G : Partn c) {ℓ : Fin n} (h : ℓ ∈ B) :
    (glue FA FB hc G).part ℓ = FB.part ℓ := by
  rw [part_glue FA FB hc hAB, gluePart_of_mem_B FA FB hc hAB G h]

theorem part_glue_emb (hAB : Disjoint A B) (G : Partn c) (i : Fin c) :
    (glue FA FB hc G).part ((A ∪ B)ᶜ.orderEmbOfFin hc i) = liftC hc (G.part i) := by
  rw [part_glue FA FB hc hAB, gluePart_emb]

theorem parts_glue (hAB : Disjoint A B) (G : Partn c) :
    (glue FA FB hc G).parts = FA.parts ∪ FB.parts ∪ G.parts.map (liftE hc) := by
  ext P
  simp only [Finset.mem_union, Finset.mem_map, liftE_apply]
  constructor
  · intro hP
    obtain ⟨ℓ, hℓ⟩ := (glue FA FB hc G).nonempty_of_mem_parts hP
    rw [← (glue FA FB hc G).part_eq_of_mem hP hℓ, part_glue FA FB hc hAB]
    by_cases hA : ℓ ∈ A
    · left; left
      rw [gluePart_of_mem_A FA FB hc G hA]
      exact FA.part_mem.2 hA
    by_cases hB : ℓ ∈ B
    · left; right
      rw [gluePart_of_mem_B FA FB hc hAB G hB]
      exact FB.part_mem.2 hB
    obtain ⟨i, rfl⟩ := exists_emb hc (mem_C_of hA hB)
    right
    rw [gluePart_emb]
    exact ⟨G.part i, RegroupL.part_mem_parts G i, rfl⟩
  · rintro ((hP | hP) | ⟨Q, hQ, rfl⟩)
    · obtain ⟨ℓ, hℓ⟩ := FA.nonempty_of_mem_parts hP
      have hA : ℓ ∈ A := FA.le hP hℓ
      rw [← FA.part_eq_of_mem hP hℓ, ← part_glue_A FA FB hc hAB G hA]
      exact RegroupL.part_mem_parts _ ℓ
    · obtain ⟨ℓ, hℓ⟩ := FB.nonempty_of_mem_parts hP
      have hB : ℓ ∈ B := FB.le hP hℓ
      rw [← FB.part_eq_of_mem hP hℓ, ← part_glue_B FA FB hc hAB G hB]
      exact RegroupL.part_mem_parts _ ℓ
    · obtain ⟨i, hi⟩ := G.nonempty_of_mem_parts hQ
      rw [← G.part_eq_of_mem hQ hi, ← part_glue_emb FA FB hc hAB G i]
      exact RegroupL.part_mem_parts _ _

theorem mem_parts_glue_A (hAB : Disjoint A B) (G : Partn c) {P : Finset (Fin n)}
    (hP : P ∈ FA.parts) : P ∈ (glue FA FB hc G).parts := by
  rw [parts_glue FA FB hc hAB]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ hP)

theorem mem_parts_glue_B (hAB : Disjoint A B) (G : Partn c) {P : Finset (Fin n)}
    (hP : P ∈ FB.parts) : P ∈ (glue FA FB hc G).parts := by
  rw [parts_glue FA FB hc hAB]
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hP)

theorem mem_parts_glue_lift (hAB : Disjoint A B) (G : Partn c) {Q : Finset (Fin c)}
    (hQ : Q ∈ G.parts) : liftC hc Q ∈ (glue FA FB hc G).parts := by
  rw [parts_glue FA FB hc hAB]
  exact Finset.mem_union_right _ (Finset.mem_map_of_mem _ hQ)

/-- A block of `F_𝒜` or `F_ℬ` is not contained in a lifted set. -/
theorem not_subset_liftC {P : Finset (Fin n)} (hP : P ∈ FA.parts ∪ FB.parts)
    (Q : Finset (Fin c)) : ¬ P ⊆ liftC hc Q := by
  intro h
  have hsub : P ⊆ A ∪ B := by
    rcases Finset.mem_union.1 hP with hP | hP
    · exact (FA.le hP).trans Finset.subset_union_left
    · exact (FB.le hP).trans Finset.subset_union_right
  have hne : P.Nonempty := by
    rcases Finset.mem_union.1 hP with hP | hP
    · exact FA.nonempty_of_mem_parts hP
    · exact FB.nonempty_of_mem_parts hP
  have := eq_empty_of_subset_compl hsub (h.trans (liftC_subset hc Q))
  rw [this] at hne
  exact Finset.not_nonempty_empty hne

/-- A block of `F_𝒜` or `F_ℬ` is not a lifted set. -/
theorem ne_liftC {P : Finset (Fin n)} (hP : P ∈ FA.parts ∪ FB.parts) (Q : Finset (Fin c)) :
    P ≠ liftC hc Q := by
  intro h
  exact not_subset_liftC FA FB hc hP Q (by rw [h])

theorem disjoint_parts (hAB : Disjoint A B) : Disjoint FA.parts FB.parts := by
  rw [Finset.disjoint_left]
  intro P hA hB
  obtain ⟨ℓ, hℓ⟩ := FA.nonempty_of_mem_parts hA
  exact Finset.disjoint_left.1 hAB (FA.le hA hℓ) (FB.le hB hℓ)

theorem disjoint_parts_lift (G : Partn c) :
    Disjoint (FA.parts ∪ FB.parts) (G.parts.map (liftE hc)) := by
  rw [Finset.disjoint_left]
  intro P hP hP'
  obtain ⟨Q, -, rfl⟩ := Finset.mem_map.1 hP'
  exact ne_liftC FA FB hc hP Q rfl

theorem muPart_glue (hAB : Disjoint A B) (G : Partn c) :
    muPart (glue FA FB hc G) = muPart FA * muPart FB * muPart G := by
  unfold muPart
  rw [parts_glue FA FB hc hAB, Finset.prod_union (disjoint_parts_lift FA FB hc G),
    Finset.prod_union (disjoint_parts FA FB hAB), Finset.prod_map]
  simp only [liftE_apply, card_liftC]

theorem glue_le_glue_iff (hAB : Disjoint A B) (F G : Partn c) :
    glue FA FB hc F ≤ glue FA FB hc G ↔ F ≤ G := by
  rw [le_iff_part, le_iff_part]
  constructor
  · intro h i
    have := h ((A ∪ B)ᶜ.orderEmbOfFin hc i)
    rwa [part_glue_emb FA FB hc hAB, part_glue_emb FA FB hc hAB, liftC_subset_liftC] at this
  · intro h ℓ
    by_cases hA : ℓ ∈ A
    · rw [part_glue_A FA FB hc hAB F hA, part_glue_A FA FB hc hAB G hA]
    by_cases hB : ℓ ∈ B
    · rw [part_glue_B FA FB hc hAB F hB, part_glue_B FA FB hc hAB G hB]
    obtain ⟨i, rfl⟩ := exists_emb hc (mem_C_of hA hB)
    rw [part_glue_emb FA FB hc hAB, part_glue_emb FA FB hc hAB, liftC_subset_liftC]
    exact h i

theorem filter_glue_lift (hAB : Disjoint A B) (F : Partn c) (Q : Finset (Fin c)) :
    (glue FA FB hc F).parts.filter (· ⊆ liftC hc Q) = (F.parts.filter (· ⊆ Q)).map (liftE hc) := by
  ext P
  rw [Finset.mem_filter, parts_glue FA FB hc hAB, Finset.mem_union, Finset.mem_map]
  simp only [Finset.mem_map, Finset.mem_filter, liftE_apply]
  constructor
  · rintro ⟨hP | ⟨R, hR, rfl⟩, hPQ⟩
    · exact absurd hPQ (not_subset_liftC FA FB hc hP Q)
    · exact ⟨R, ⟨hR, (liftC_subset_liftC hc).1 hPQ⟩, rfl⟩
  · rintro ⟨R, ⟨hR, hRQ⟩, rfl⟩
    exact ⟨Or.inr ⟨R, hR, rfl⟩, (liftC_subset_liftC hc).2 hRQ⟩

theorem pairing_glue_iff (hAB : Disjoint A B) (F G : Partn c) :
    Pairing (glue FA FB hc F) (glue FA FB hc G) ↔ Pairing F G := by
  unfold Pairing
  rw [glue_le_glue_iff FA FB hc hAB]
  apply and_congr_right
  intro _
  constructor
  · intro h Q hQ
    have := h (liftC hc Q) (mem_parts_glue_lift FA FB hc hAB G hQ)
    rwa [filter_glue_lift FA FB hc hAB, Finset.card_map] at this
  · intro h Q hQ
    rw [parts_glue FA FB hc hAB, Finset.mem_union, Finset.mem_union, Finset.mem_map] at hQ
    rcases hQ with (hQ | hQ) | ⟨R, hR, rfl⟩
    · rw [filter_subset_self _ (mem_parts_glue_A FA FB hc hAB F hQ), Finset.card_singleton]
      omega
    · rw [filter_subset_self _ (mem_parts_glue_B FA FB hc hAB F hQ), Finset.card_singleton]
      omega
    · rw [liftE_apply, filter_glue_lift FA FB hc hAB, Finset.card_map]
      exact h R hR

theorem liftC_mem_parts_glue_iff (hAB : Disjoint A B) (F : Partn c) (Q : Finset (Fin c)) :
    liftC hc Q ∈ (glue FA FB hc F).parts ↔ Q ∈ F.parts := by
  rw [parts_glue FA FB hc hAB, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (h | ⟨R, hR, h⟩)
    · exact absurd rfl (ne_liftC FA FB hc h Q)
    · rw [liftE_apply] at h
      rwa [← liftC_injective hc h]
  · intro h
    exact Or.inr ⟨Q, h, rfl⟩

theorem lw_glue_lift (hAB : Disjoint A B) (F : Partn c) (Q : Finset (Fin c)) (u : Fin n → ℝ) :
    lw (glue FA FB hc F) (liftC hc Q) u = lw F Q (restrictC hc u) := by
  unfold lw
  rw [filter_glue_lift FA FB hc hAB, Finset.sum_map]
  simp only [liftE_apply, bsum_liftC, liftC_mem_parts_glue_iff FA FB hc hAB]

theorem pw_glue (hAB : Disjoint A B) (F G : Partn c) (u : Fin n → ℝ) :
    pw (glue FA FB hc F) (glue FA FB hc G) u = pw F G (restrictC hc u) := by
  unfold pw
  rw [parts_glue FA FB hc hAB G, Finset.prod_union (disjoint_parts_lift FA FB hc G),
    Finset.prod_map]
  rw [Finset.prod_eq_one, one_mul]
  · simp only [liftE_apply, lw_glue_lift FA FB hc hAB]
  · intro Q hQ
    have hQ' : Q ∈ (glue FA FB hc F).parts := by
      rw [parts_glue FA FB hc hAB]
      exact Finset.mem_union_left _ hQ
    unfold lw
    exact ite_eq_left hQ'

theorem resC_glue (hAB : Disjoint A B) (G : Partn c) : resC hc (glue FA FB hc G) = G := by
  apply RegroupL.partn_ext_part
  intro i
  ext j
  rw [mem_part_resC, part_glue_emb FA FB hc hAB, emb_mem_liftC]

theorem glue_resC (hAB : Disjoint A B) (G : Partn n) (hGA : ∀ ℓ ∈ A, G.part ℓ = FA.part ℓ)
    (hGB : ∀ ℓ ∈ B, G.part ℓ = FB.part ℓ) : glue FA FB hc (resC hc G) = G := by
  apply RegroupL.partn_ext_part
  intro ℓ
  by_cases hA : ℓ ∈ A
  · rw [part_glue_A FA FB hc hAB _ hA, hGA ℓ hA]
  by_cases hB : ℓ ∈ B
  · rw [part_glue_B FA FB hc hAB _ hB, hGB ℓ hB]
  obtain ⟨i, rfl⟩ := exists_emb hc (mem_C_of hA hB)
  rw [part_glue_emb FA FB hc hAB, liftC_part_resC]
  have hiC := (A ∪ B)ᶜ.orderEmbOfFin_mem hc i
  intro x hx
  have h1 : G.part x = G.part ((A ∪ B)ᶜ.orderEmbOfFin hc i) := RegroupL.part_eq_part_of_mem hx
  have h2 : (A ∪ B)ᶜ.orderEmbOfFin hc i ∈ G.part x := h1 ▸ RegroupL.mem_part G _
  apply mem_C_of
  · intro hxA
    rw [hGA x hxA] at h2
    exact notMem_A_of_C hiC (FA.part_subset x h2)
  · intro hxB
    rw [hGB x hxB] at h2
    exact notMem_B_of_C hiC (FB.part_subset x h2)

theorem mem_pairingsFix {F G : Partn n} {S : Finset (Finset (Fin n))} :
    G ∈ pairingsFix F S ↔ Pairing F G ∧ ∀ P ∈ S, P ∈ G.parts := by
  unfold pairingsFix
  rw [Finset.mem_filter, RegroupL.mem_pairings]

/-- The pairings of `F = glue F_𝒜 F_ℬ F_𝒞` that fix the blocks of `F_𝒜` and `F_ℬ` are the
glued pairings of `F_𝒞`. -/
theorem sum_pairingsFix (hAB : Disjoint A B) (FC : Partn c) (t : Finset (Fin n) → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) :
    ∑ G ∈ pairingsFix (glue FA FB hc FC) (FA.parts ∪ FB.parts),
        affInt G t (fun u => (pw (glue FA FB hc FC) G u : ℂ)) ψ =
      ∑ G ∈ pairings FC, affInt (glue FA FB hc G) t (fun u => (pw FC G (restrictC hc u) : ℂ)) ψ := by
  have hfix : ∀ G ∈ pairingsFix (glue FA FB hc FC) (FA.parts ∪ FB.parts),
      glue FA FB hc (resC hc G) = G := by
    intro G hG
    obtain ⟨-, hS⟩ := mem_pairingsFix.1 hG
    apply glue_resC FA FB hc hAB
    · intro ℓ hℓ
      exact G.part_eq_of_mem (hS _ (Finset.mem_union_left _ (FA.part_mem.2 hℓ)))
        (FA.mem_part_self.2 hℓ)
    · intro ℓ hℓ
      exact G.part_eq_of_mem (hS _ (Finset.mem_union_right _ (FB.part_mem.2 hℓ)))
        (FB.mem_part_self.2 hℓ)
  symm
  apply Finset.sum_nbij' (fun G => glue FA FB hc G) (fun G => resC hc G)
  · intro G hG
    refine mem_pairingsFix.2 ⟨(pairing_glue_iff FA FB hc hAB FC G).2
      (RegroupL.mem_pairings.1 hG), ?_⟩
    intro P hP
    rcases Finset.mem_union.1 hP with hP | hP
    · exact mem_parts_glue_A FA FB hc hAB G hP
    · exact mem_parts_glue_B FA FB hc hAB G hP
  · intro G hG
    have h1 := (mem_pairingsFix.1 hG).1
    rw [← hfix G hG] at h1
    exact RegroupL.mem_pairings.2 ((pairing_glue_iff FA FB hc hAB FC _).1 h1)
  · intro G _
    exact resC_glue FA FB hc hAB G
  · intro G hG
    exact hfix G hG
  · intro G _
    simp only [pw_glue FA FB hc hAB]

end Glue

/-! ## The bijection `(F, S_𝒜, S_ℬ) ↔ (F_𝒜, F_ℬ, F_𝒞)` -/

section Outer

/-- The partition of `A` whose blocks are the blocks `S` of `F`, when `⋃ S = A`. -/
def mkPart (F : Partn n) (S : Finset (Finset (Fin n))) (hS : S ⊆ F.parts)
    {A : Finset (Fin n)} (hA : S.sup id = A) : Finpartition A where
  parts := S
  supIndep := F.supIndep.subset hS
  sup_parts := hA
  bot_notMem := fun h => F.bot_notMem (hS h)

theorem part_mkPart (F : Partn n) (S : Finset (Finset (Fin n))) (hS : S ⊆ F.parts)
    {A : Finset (Fin n)} (hA : S.sup id = A) {ℓ : Fin n} (hℓ : ℓ ∈ A) :
    (mkPart F S hS hA).part ℓ = F.part ℓ := by
  rw [← hA] at hℓ
  obtain ⟨P, hP, hℓP⟩ := Finset.mem_sup.1 hℓ
  rw [(mkPart F S hS hA).part_eq_of_mem hP hℓP, F.part_eq_of_mem (hS hP) hℓP]

/-- The triples `(F, S_𝒜, S_ℬ)`. -/
abbrev Tr (n : ℕ) : Type := Partn n × Finset (Finset (Fin n)) × Finset (Finset (Fin n))

/-- The triples `(F, S_𝒜, S_ℬ)` with `S_𝒜, S_ℬ ⊆ F`, `⋃ S_𝒜 = A` and `⋃ S_ℬ = B`. -/
def Tset (A B : Finset (Fin n)) : Finset (Tr n) :=
  Finset.univ.filter fun x =>
    x.2.1 ⊆ x.1.parts ∧ x.2.2 ⊆ x.1.parts ∧ x.2.1.sup id = A ∧ x.2.2.sup id = B

theorem sum_Tset {M : Type*} [AddCommMonoid M] {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (f : Partn n → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → M) :
    ∑ x ∈ Tset A B, f x.1 x.2.1 x.2.2 =
      ∑ FA : Finpartition A, ∑ FB : Finpartition B, ∑ FC : Partn ((A ∪ B)ᶜ.card),
        f (glue FA FB rfl FC) FA.parts FB.parts := by
  simp only [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij' (fun y _ => (glue y.1 y.2.1 rfl y.2.2, y.1.parts, y.2.1.parts))
    (fun x hx => (mkPart x.1 x.2.1 (Finset.mem_filter.1 hx).2.1 (Finset.mem_filter.1 hx).2.2.2.1,
      mkPart x.1 x.2.2 (Finset.mem_filter.1 hx).2.2.1 (Finset.mem_filter.1 hx).2.2.2.2,
      resC rfl x.1)) ?_ ?_ ?_ ?_ ?_
  · intro y _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, y.1.sup_parts, y.2.1.sup_parts⟩
    · intro P hP
      exact mem_parts_glue_A _ _ rfl hAB _ hP
    · intro P hP
      exact mem_parts_glue_B _ _ rfl hAB _ hP
  · intro x _
    exact Finset.mem_univ _
  · intro y _
    exact Prod.ext (Finpartition.ext rfl) (Prod.ext (Finpartition.ext rfl) (resC_glue _ _ rfl hAB _))
  · intro x hx
    refine Prod.ext ?_ rfl
    have hx' := (Finset.mem_filter.1 hx).2
    exact glue_resC _ _ rfl hAB x.1 (fun ℓ hℓ => (part_mkPart x.1 x.2.1 hx'.1 hx'.2.2.1 hℓ).symm)
      (fun ℓ hℓ => (part_mkPart x.1 x.2.2 hx'.2.1 hx'.2.2.2 hℓ).symm)
  · intro y _
    rfl

theorem disjoint_of_disjoint_sup (F : Partn n) {SA SB : Finset (Finset (Fin n))}
    (hA : SA ⊆ F.parts) (hAB : Disjoint (SA.sup id) (SB.sup id)) : Disjoint SA SB := by
  rw [Finset.disjoint_left]
  intro P hPA hPB
  obtain ⟨x, hx⟩ := F.nonempty_of_mem_parts (hA hPA)
  exact Finset.disjoint_left.1 hAB (Finset.mem_sup.2 ⟨P, hPA, hx⟩) (Finset.mem_sup.2 ⟨P, hPB, hx⟩)

theorem disjoint_sup (F : Partn n) {SA SB : Finset (Finset (Fin n))} (hA : SA ⊆ F.parts)
    (hB : SB ⊆ F.parts) (hd : Disjoint SA SB) : Disjoint (SA.sup id) (SB.sup id) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  obtain ⟨P, hP, hxP⟩ := Finset.mem_sup.1 hxA
  obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_sup.1 hxB
  have : P = Q := F.eq_of_mem_parts (hA hP) (hB hQ) hxP hxQ
  subst this
  exact Finset.disjoint_left.1 hd hP hQ

theorem sum_outer {M : Type*} [AddCommMonoid M]
    (h : Partn n → Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → M) :
    ∑ F : Partn n, ∑ SA ∈ F.parts.powerset, ∑ SB ∈ F.parts.powerset,
      (if Disjoint SA SB then h F SA SB else 0) =
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then ∑ x ∈ Tset A B, h x.1 x.2.1 x.2.2 else 0 := by
  let T0 : Finset (Tr n) := Finset.univ.filter fun x => x.2.1 ⊆ x.1.parts ∧ x.2.2 ⊆ x.1.parts
  let k : Partn n → Finset (Finset (Fin n)) × Finset (Finset (Fin n)) → M :=
    fun F q => if Disjoint q.1 q.2 then h F q.1 q.2 else 0
  have hmem : ∀ p : Tr n, p ∈ T0 ↔ p.1 ∈ Finset.univ ∧
      p.2 ∈ p.1.parts.powerset ×ˢ p.1.parts.powerset := by
    intro p
    simp [T0]
  calc ∑ F : Partn n, ∑ SA ∈ F.parts.powerset, ∑ SB ∈ F.parts.powerset,
        (if Disjoint SA SB then h F SA SB else 0)
      = ∑ F : Partn n, ∑ q ∈ F.parts.powerset ×ˢ F.parts.powerset, k F q := by
        simp only [Finset.sum_product, k]
    _ = ∑ x ∈ T0, k x.1 x.2 := (Finset.sum_finset_product' T0 Finset.univ _ hmem).symm
    _ = ∑ p : Finset (Fin n) × Finset (Fin n),
          ∑ x ∈ T0 with (x.2.1.sup id, x.2.2.sup id) = p, k x.1 x.2 :=
        (Finset.sum_fiberwise T0 _ _).symm
    _ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
          ∑ x ∈ T0 with (x.2.1.sup id, x.2.2.sup id) = (A, B), k x.1 x.2 :=
        Fintype.sum_prod_type _
    _ = _ := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
        have hset : T0.filter (fun x => (x.2.1.sup id, x.2.2.sup id) = (A, B)) = Tset A B := by
          ext x
          simp only [T0, Tset, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
          tauto
        rw [hset]
        split_ifs with hAB
        · refine Finset.sum_congr rfl fun x hx => ?_
          obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hx
          refine ite_eq_left (disjoint_of_disjoint_sup x.1 h1 ?_)
          rw [h3, h4]
          exact hAB
        · refine Finset.sum_eq_zero fun x hx => ?_
          obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hx
          refine ite_eq_right fun hd => hAB ?_
          rw [← h3, ← h4]
          exact disjoint_sup x.1 h1 h2 hd

end Outer

end Regroup

/-- The regrouping of Proposition 5.2. -/
theorem regroup52 (ψ : (Fin n → ℝ) → ℂ) (T : ℝ) (a b : ℕ) :
    ∑ F : Partn n, (muPart F : ℂ) * ∑ SA ∈ F.parts.powerset, ∑ SB ∈ F.parts.powerset,
      (if Disjoint SA SB then
        ∑ mA ∈ mSet a SA, ∑ mB ∈ mSet b SB, coef T SA mA * coef T SB mB *
          ∑ G ∈ pairingsFix F (SA ∪ SB),
            affInt G (tBlk T SA SB mA mB) (fun u => (pw F G u : ℂ)) ψ
      else 0) =
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if Disjoint A B then
        ∑ FA : Finpartition A, ∑ FB : Finpartition B, ((muPart FA : ℂ) * (muPart FB : ℂ)) *
          ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
            coef T FA.parts mA * coef T FB.parts mB *
              ∑ FC : Partn ((A ∪ B)ᶜ.card), (muPart FC : ℂ) * ∑ G ∈ pairings FC,
                affInt (glue FA FB rfl G) (tBlk T FA.parts FB.parts mA mB)
                  (fun u => (pw FC G (restrictC rfl u) : ℂ)) ψ
      else 0 := by
  have hL : ∀ F : Partn n, (muPart F : ℂ) * ∑ SA ∈ F.parts.powerset, ∑ SB ∈ F.parts.powerset,
      (if Disjoint SA SB then
        ∑ mA ∈ mSet a SA, ∑ mB ∈ mSet b SB, coef T SA mA * coef T SB mB *
          ∑ G ∈ pairingsFix F (SA ∪ SB),
            affInt G (tBlk T SA SB mA mB) (fun u => (pw F G u : ℂ)) ψ
      else 0) = ∑ SA ∈ F.parts.powerset, ∑ SB ∈ F.parts.powerset,
      (if Disjoint SA SB then (muPart F : ℂ) *
        ∑ mA ∈ mSet a SA, ∑ mB ∈ mSet b SB, coef T SA mA * coef T SB mB *
          ∑ G ∈ pairingsFix F (SA ∪ SB),
            affInt G (tBlk T SA SB mA mB) (fun u => (pw F G u : ℂ)) ψ
      else 0) := by
    intro F
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  simp only [hL]
  rw [Regroup.sum_outer]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  split_ifs with hAB
  swap
  · rfl
  rw [Regroup.sum_Tset hAB (fun F SA SB => (muPart F : ℂ) *
        ∑ mA ∈ mSet a SA, ∑ mB ∈ mSet b SB, coef T SA mA * coef T SB mB *
          ∑ G ∈ pairingsFix F (SA ∪ SB),
            affInt G (tBlk T SA SB mA mB) (fun u => (pw F G u : ℂ)) ψ)]
  refine Finset.sum_congr rfl fun FA _ => Finset.sum_congr rfl fun FB _ => ?_
  simp only [Regroup.muPart_glue FA FB rfl hAB, Regroup.sum_pairingsFix FA FB rfl hAB,
    Finset.mul_sum, Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mB _ => ?_
  refine Finset.sum_congr rfl fun FC _ => ?_
  refine Finset.sum_congr rfl fun G _ => ?_
  ring

end TwistedCorrelations.Proof.P52
