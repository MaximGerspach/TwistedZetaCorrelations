/-
  "Pulling the integration over the variables `w_ℓ` with `ℓ ∈ 𝒜 ∪ ℬ` to the inside" in the
  proof of Proposition 5.2: an integral over `U_G` (`G` a partition of `𝒞`) of the
  function `φ_{𝒜,ℬ}`-term is an integral over the affine subspace of the glued partition.

  Write `C = (A ∪ B)ᶜ`, enumerated increasingly by `C.orderEmbOfFin hc`.
  * The blocks of `glue FA FB hc G` are the blocks of `FA`, of `FB`, and the images
    `liftC hc Q` of the blocks `Q` of `G` (`part_glue`, `parts_glue`).
  * Since the enumeration is increasing, its free coordinates are those of
    `FA.parts ∪ FB.parts` together with the images of those of `G` (`freeEquiv`).
  * Under the corresponding splitting of the free coordinates, the point of the affine subspace
    of the glued partition is the point of `fiberInt` (`affPt_glue_joinEquiv`), and Fubini's
    theorem gives `subInt_fiberInt`.

  The helper lemmas are in the namespace `Fubini`, to avoid clashes with the other files.
-/
import LeanAI.TwistedCorrelations.Proof.P52.Defs

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

namespace Fubini

/-! ## The increasing enumeration of `C` -/

section Enum

variable {C : Finset (Fin n)} {c : ℕ} (hc : C.card = c)

theorem orderIsoOfFin_symm_orderEmbOfFin (i : Fin c) :
    (C.orderIsoOfFin hc).symm ⟨C.orderEmbOfFin hc i, C.orderEmbOfFin_mem hc i⟩ = i := by
  have : (⟨C.orderEmbOfFin hc i, C.orderEmbOfFin_mem hc i⟩ : C) = C.orderIsoOfFin hc i :=
    Subtype.ext (Finset.coe_orderIsoOfFin_apply C hc i).symm
  rw [this, OrderIso.symm_apply_apply]

theorem orderEmbOfFin_orderIsoOfFin_symm {ℓ : Fin n} (h : ℓ ∈ C) :
    C.orderEmbOfFin hc ((C.orderIsoOfFin hc).symm ⟨ℓ, h⟩) = ℓ := by
  rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

theorem exists_orderEmbOfFin_eq {ℓ : Fin n} (h : ℓ ∈ C) : ∃ i, C.orderEmbOfFin hc i = ℓ :=
  ⟨_, orderEmbOfFin_orderIsoOfFin_symm hc h⟩

theorem embedC_orderEmbOfFin (v : Fin c → ℝ) (i : Fin c) :
    embedC C hc v (C.orderEmbOfFin hc i) = v i := by
  rw [embedC, dite_eq_left (C.orderEmbOfFin_mem hc i), orderIsoOfFin_symm_orderEmbOfFin]

theorem embedC_of_notMem (v : Fin c → ℝ) {ℓ : Fin n} (h : ℓ ∉ C) : embedC C hc v ℓ = 0 := by
  rw [embedC, dite_eq_right h]

theorem restrictC_apply (u : Fin n → ℝ) (i : Fin c) :
    restrictC hc u i = u (C.orderEmbOfFin hc i) :=
  rfl

/-- `restrictC` is a left inverse of `embedC`. -/
theorem restrictC_embedC (v : Fin c → ℝ) : restrictC hc (embedC C hc v) = v :=
  funext fun i => embedC_orderEmbOfFin hc v i

theorem continuous_restrictC : Continuous (restrictC (n := n) hc) :=
  continuous_pi fun _ => continuous_apply _

theorem mem_liftC {S : Finset (Fin c)} {ℓ : Fin n} :
    ℓ ∈ liftC hc S ↔ ∃ i ∈ S, C.orderEmbOfFin hc i = ℓ := by
  simp [liftC]

theorem orderEmbOfFin_mem_liftC {S : Finset (Fin c)} {i : Fin c} :
    C.orderEmbOfFin hc i ∈ liftC hc S ↔ i ∈ S := by
  simp [liftC]

theorem liftC_subset (S : Finset (Fin c)) : liftC hc S ⊆ C := by
  intro ℓ h
  obtain ⟨i, -, rfl⟩ := (mem_liftC hc).1 h
  exact C.orderEmbOfFin_mem hc i

theorem liftC_injective : Function.Injective (liftC hc) :=
  Finset.map_injective _

theorem sum_liftC {M : Type*} [AddCommMonoid M] (S : Finset (Fin c)) (f : Fin n → M) :
    ∑ ℓ ∈ liftC hc S, f ℓ = ∑ i ∈ S, f (C.orderEmbOfFin hc i) :=
  Finset.sum_map _ _ _

end Enum

/-! ## `fiberPt` for an arbitrary family of blocks -/

section FiberPt

variable {Ps : Finset (Finset (Fin n))} {t : Finset (Fin n) → ℝ} {w : Fin n → ℝ}
  {v : {ℓ // IsFree Ps ℓ} → ℝ}

theorem fiberPt_of_isFree {ℓ : Fin n} (h : IsFree Ps ℓ) : fiberPt Ps t w v ℓ = v ⟨ℓ, h⟩ := by
  rw [fiberPt, dite_eq_left h]

theorem fiberPt_of_forall_notMem {ℓ : Fin n} (h : ∀ P ∈ Ps, ℓ ∉ P) :
    fiberPt Ps t w v ℓ = w ℓ := by
  have hf : ¬ IsFree Ps ℓ := fun ⟨P, hP, hℓ, _⟩ => h P hP hℓ
  have he : ¬ ∃ P ∈ Ps, ℓ ∈ P := fun ⟨P, hP, hℓ⟩ => h P hP hℓ
  rw [fiberPt, dite_eq_right hf, ite_eq_right he]

theorem fiberPt_of_filter_eq {ℓ : Fin n} (h : ¬ IsFree Ps ℓ) {P : Finset (Fin n)}
    (hP : Ps.filter (ℓ ∈ ·) = {P}) :
    fiberPt Ps t w v ℓ = t P - ∑ u : {ℓ // IsFree Ps ℓ}, if u.1 ∈ P then v u else 0 := by
  have hmem : P ∈ Ps.filter (ℓ ∈ ·) := hP ▸ Finset.mem_singleton_self P
  have hex : ∃ P ∈ Ps, ℓ ∈ P := ⟨P, (Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2⟩
  rw [fiberPt, dite_eq_right h, ite_eq_left hex, hP, Finset.sum_singleton]

variable (Ps t w) in
theorem continuous_fiberPt : Continuous (fiberPt Ps t w) := by
  refine continuous_pi fun ℓ => ?_
  unfold fiberPt
  split_ifs
  · exact continuous_apply _
  · refine continuous_finsetSum _ fun P _ => continuous_const.sub ?_
    refine continuous_finsetSum _ fun u _ => ?_
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  · exact continuous_const

variable (Ps t w) in
/-- `fiberPt Ps t w` is a closed embedding: restricting to the free coordinates is a continuous
left inverse. -/
theorem isClosedEmbedding_fiberPt : Topology.IsClosedEmbedding (fiberPt Ps t w) := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun u (i : {ℓ // IsFree Ps ℓ}) => u i.1) ?_
    (continuous_pi fun i => continuous_apply _) (continuous_fiberPt Ps t w)
  intro v
  funext i
  exact fiberPt_of_isFree i.2

end FiberPt

/-! ## The glued partition -/

section Glue

variable {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) {c : ℕ}
  (hc : ((A ∪ B)ᶜ).card = c) (G : Partn c)

theorem orderEmbOfFin_notMem_union (i : Fin c) : ((A ∪ B)ᶜ).orderEmbOfFin hc i ∉ A ∪ B :=
  Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ hc i)

theorem gluePart_of_mem_left {ℓ : Fin n} (h : ℓ ∈ A) : gluePart FA FB hc G ℓ = FA.part ℓ := by
  rw [gluePart, ite_eq_left h]

theorem gluePart_of_mem_right (hAB : Disjoint A B) {ℓ : Fin n} (h : ℓ ∈ B) :
    gluePart FA FB hc G ℓ = FB.part ℓ := by
  rw [gluePart, ite_eq_right (Finset.disjoint_right.1 hAB h), ite_eq_left h]

theorem gluePart_orderEmbOfFin (i : Fin c) :
    gluePart FA FB hc G (((A ∪ B)ᶜ).orderEmbOfFin hc i) = liftC hc (G.part i) := by
  have h := Finset.orderEmbOfFin_mem _ hc i
  have h' := orderEmbOfFin_notMem_union hc i
  rw [Finset.mem_union, not_or] at h'
  rw [gluePart, ite_eq_right h'.1, ite_eq_right h'.2, dite_eq_left h,
    orderIsoOfFin_symm_orderEmbOfFin]

theorem mem_gluePart_self (ℓ : Fin n) : ℓ ∈ gluePart FA FB hc G ℓ := by
  by_cases hA : ℓ ∈ A
  · rw [gluePart_of_mem_left FA FB hc G hA]
    exact FA.mem_part hA
  by_cases hB : ℓ ∈ B
  · rw [gluePart, ite_eq_right hA, ite_eq_left hB]
    exact FB.mem_part hB
  have hC : ℓ ∈ (A ∪ B)ᶜ := by simp [hA, hB]
  obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hc hC
  rw [gluePart_orderEmbOfFin, orderEmbOfFin_mem_liftC]
  exact RegroupL.mem_part G i

theorem gluePart_eq_of_mem (hAB : Disjoint A B) {ℓ ℓ' : Fin n}
    (h : ℓ' ∈ gluePart FA FB hc G ℓ) : gluePart FA FB hc G ℓ' = gluePart FA FB hc G ℓ := by
  by_cases hA : ℓ ∈ A
  · rw [gluePart_of_mem_left FA FB hc G hA] at h ⊢
    rw [gluePart_of_mem_left FA FB hc G (FA.part_subset ℓ h)]
    exact FA.part_eq_of_mem (FA.part_mem.2 hA) h
  by_cases hB : ℓ ∈ B
  · rw [gluePart_of_mem_right FA FB hc G hAB hB] at h ⊢
    rw [gluePart_of_mem_right FA FB hc G hAB (FB.part_subset ℓ h)]
    exact FB.part_eq_of_mem (FB.part_mem.2 hB) h
  have hC : ℓ ∈ (A ∪ B)ᶜ := by simp [hA, hB]
  obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hc hC
  rw [gluePart_orderEmbOfFin] at h ⊢
  obtain ⟨j, hj, rfl⟩ := (mem_liftC hc).1 h
  rw [gluePart_orderEmbOfFin, RegroupL.part_eq_part_of_mem hj]

/-- The block of the glued partition through `ℓ` is `gluePart … ℓ`. -/
theorem part_glue (hAB : Disjoint A B) (ℓ : Fin n) :
    (glue FA FB hc G).part ℓ = gluePart FA FB hc G ℓ := by
  classical
  ext ℓ'
  rw [glue, Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def]
  constructor
  · intro h
    rw [h]
    exact mem_gluePart_self FA FB hc G ℓ'
  · intro h
    exact (gluePart_eq_of_mem FA FB hc G hAB h).symm

theorem mem_parts_glue_iff (hAB : Disjoint A B) {Q : Finset (Fin n)} :
    Q ∈ (glue FA FB hc G).parts ↔ ∃ ℓ, gluePart FA FB hc G ℓ = Q := by
  constructor
  · intro hQ
    obtain ⟨ℓ, hℓ⟩ := (glue FA FB hc G).nonempty_of_mem_parts hQ
    exact ⟨ℓ, (part_glue FA FB hc G hAB ℓ).symm.trans ((glue FA FB hc G).part_eq_of_mem hQ hℓ)⟩
  · rintro ⟨ℓ, rfl⟩
    rw [← part_glue FA FB hc G hAB]
    exact (glue FA FB hc G).part_mem.2 (Finset.mem_univ ℓ)

/-- The blocks of the glued partition: those of `F_𝒜`, of `F_ℬ`, and the images of those of
`G`. -/
theorem parts_glue (hAB : Disjoint A B) :
    (glue FA FB hc G).parts = FA.parts ∪ FB.parts ∪ G.parts.image (liftC hc) := by
  ext Q
  rw [mem_parts_glue_iff FA FB hc G hAB, Finset.mem_union, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨ℓ, rfl⟩
    by_cases hA : ℓ ∈ A
    · left; left
      rw [gluePart_of_mem_left FA FB hc G hA]
      exact FA.part_mem.2 hA
    by_cases hB : ℓ ∈ B
    · left; right
      rw [gluePart_of_mem_right FA FB hc G hAB hB]
      exact FB.part_mem.2 hB
    have hC : ℓ ∈ (A ∪ B)ᶜ := by simp [hA, hB]
    obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hc hC
    right
    exact ⟨G.part i, RegroupL.part_mem_parts G i, (gluePart_orderEmbOfFin FA FB hc G i).symm⟩
  · rintro ((hQ | hQ) | ⟨Q', hQ', rfl⟩)
    · obtain ⟨ℓ, hℓ⟩ := FA.nonempty_of_mem_parts hQ
      exact ⟨ℓ, (gluePart_of_mem_left FA FB hc G (FA.le hQ hℓ)).trans (FA.part_eq_of_mem hQ hℓ)⟩
    · obtain ⟨ℓ, hℓ⟩ := FB.nonempty_of_mem_parts hQ
      exact ⟨ℓ, (gluePart_of_mem_right FA FB hc G hAB (FB.le hQ hℓ)).trans
        (FB.part_eq_of_mem hQ hℓ)⟩
    · obtain ⟨i, hi⟩ := G.nonempty_of_mem_parts hQ'
      exact ⟨_, (gluePart_orderEmbOfFin FA FB hc G i).trans (by rw [G.part_eq_of_mem hQ' hi])⟩

/-! ### The blocks `FA.parts ∪ FB.parts` of `fiberInt` -/

theorem subset_union_of_mem {P : Finset (Fin n)} (hP : P ∈ FA.parts ∪ FB.parts) : P ⊆ A ∪ B := by
  rcases Finset.mem_union.1 hP with h | h
  · exact (FA.le h).trans Finset.subset_union_left
  · exact (FB.le h).trans Finset.subset_union_right

theorem mem_union_of_isFree {ℓ : Fin n} (h : IsFree (FA.parts ∪ FB.parts) ℓ) : ℓ ∈ A ∪ B := by
  obtain ⟨P, hP, hℓ, -⟩ := h
  exact subset_union_of_mem FA FB hP hℓ

theorem eq_gluePart_of_mem (hAB : Disjoint A B) {P : Finset (Fin n)}
    (hP : P ∈ FA.parts ∪ FB.parts) {ℓ : Fin n} (hℓ : ℓ ∈ P) : P = gluePart FA FB hc G ℓ := by
  rcases Finset.mem_union.1 hP with h | h
  · rw [gluePart_of_mem_left FA FB hc G (FA.le h hℓ), FA.part_eq_of_mem h hℓ]
  · rw [gluePart_of_mem_right FA FB hc G hAB (FB.le h hℓ), FB.part_eq_of_mem h hℓ]

theorem gluePart_mem_union (hAB : Disjoint A B) {ℓ : Fin n} (hℓ : ℓ ∈ A ∪ B) :
    gluePart FA FB hc G ℓ ∈ FA.parts ∪ FB.parts := by
  rcases Finset.mem_union.1 hℓ with h | h
  · rw [gluePart_of_mem_left FA FB hc G h]
    exact Finset.mem_union_left _ (FA.part_mem.2 h)
  · rw [gluePart_of_mem_right FA FB hc G hAB h]
    exact Finset.mem_union_right _ (FB.part_mem.2 h)

theorem filter_mem_union (hAB : Disjoint A B) {ℓ : Fin n} (hℓ : ℓ ∈ A ∪ B) :
    (FA.parts ∪ FB.parts).filter (ℓ ∈ ·) = {gluePart FA FB hc G ℓ} := by
  ext P
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hP, hℓP⟩
    exact eq_gluePart_of_mem FA FB hc G hAB hP hℓP
  · rintro rfl
    exact ⟨gluePart_mem_union FA FB hc G hAB hℓ, mem_gluePart_self FA FB hc G ℓ⟩

/-! ### Free coordinates of the glued partition -/

theorem isFree_union_iff (hAB : Disjoint A B) {ℓ : Fin n} (hℓ : ℓ ∈ A ∪ B) :
    IsFree (FA.parts ∪ FB.parts) ℓ ↔ ∃ ℓ' ∈ gluePart FA FB hc G ℓ, ℓ' < ℓ := by
  constructor
  · rintro ⟨P, hP, hℓP, h⟩
    rwa [← eq_gluePart_of_mem FA FB hc G hAB hP hℓP]
  · intro h
    exact ⟨_, gluePart_mem_union FA FB hc G hAB hℓ, mem_gluePart_self FA FB hc G ℓ, h⟩

theorem isFree_glue_iff (hAB : Disjoint A B) (ℓ : Fin n) :
    IsFree (glue FA FB hc G).parts ℓ ↔ ∃ ℓ' ∈ gluePart FA FB hc G ℓ, ℓ' < ℓ := by
  rw [Pairs.isFree_iff, part_glue FA FB hc G hAB]

/-- On `𝒜 ∪ ℬ`, the free coordinates of the glued partition are those of `F_𝒜 ∪ F_ℬ`. -/
theorem isFree_glue_iff_of_mem (hAB : Disjoint A B) {ℓ : Fin n} (hℓ : ℓ ∈ A ∪ B) :
    IsFree (glue FA FB hc G).parts ℓ ↔ IsFree (FA.parts ∪ FB.parts) ℓ := by
  rw [isFree_glue_iff FA FB hc G hAB, isFree_union_iff FA FB hc G hAB hℓ]

/-- On `𝒞`, the free coordinates of the glued partition are the images of those of `G`. -/
theorem isFree_glue_orderEmbOfFin (hAB : Disjoint A B) (i : Fin c) :
    IsFree (glue FA FB hc G).parts (((A ∪ B)ᶜ).orderEmbOfFin hc i) ↔ IsFree G.parts i := by
  rw [isFree_glue_iff FA FB hc G hAB, gluePart_orderEmbOfFin, Pairs.isFree_iff]
  constructor
  · rintro ⟨ℓ', h, hlt⟩
    obtain ⟨j, hj, rfl⟩ := (mem_liftC hc).1 h
    exact ⟨j, hj, ((A ∪ B)ᶜ.orderEmbOfFin hc).lt_iff_lt.1 hlt⟩
  · rintro ⟨j, hj, hlt⟩
    exact ⟨_, (orderEmbOfFin_mem_liftC hc).2 hj, ((A ∪ B)ᶜ.orderEmbOfFin hc).lt_iff_lt.2 hlt⟩

/-- `Free(F_𝒜 ∪ F_ℬ) ⊕ Free G → Free(glue)`. -/
def freeMap (hAB : Disjoint A B) :
    {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} ⊕ Free G → Free (glue FA FB hc G) :=
  Sum.elim
    (fun a => ⟨a.1, (isFree_glue_iff_of_mem FA FB hc G hAB (mem_union_of_isFree FA FB a.2)).2 a.2⟩)
    (fun j => ⟨((A ∪ B)ᶜ).orderEmbOfFin hc j.1,
      (isFree_glue_orderEmbOfFin FA FB hc G hAB j.1).2 j.2⟩)

theorem freeMap_bijective (hAB : Disjoint A B) : Function.Bijective (freeMap FA FB hc G hAB) := by
  constructor
  · rintro (a | j) (b | j') h <;>
      simp only [freeMap, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (h ▸ mem_union_of_isFree FA FB a.2) (orderEmbOfFin_notMem_union hc j'.1)
    · exact absurd (h ▸ mem_union_of_isFree FA FB b.2) (orderEmbOfFin_notMem_union hc j.1)
    · exact congrArg Sum.inr (Subtype.ext (((A ∪ B)ᶜ.orderEmbOfFin hc).injective h))
  · rintro ⟨ℓ, hℓ⟩
    by_cases h : ℓ ∈ A ∪ B
    · exact ⟨Sum.inl ⟨ℓ, (isFree_glue_iff_of_mem FA FB hc G hAB h).1 hℓ⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hc (Finset.mem_compl.2 h)
      exact ⟨Sum.inr ⟨i, (isFree_glue_orderEmbOfFin FA FB hc G hAB i).1 hℓ⟩, rfl⟩

/-- `Free(glue) ≃ Free(F_𝒜 ∪ F_ℬ) ⊕ Free G`. -/
def freeEquiv (hAB : Disjoint A B) :
    {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} ⊕ Free G ≃ Free (glue FA FB hc G) :=
  Equiv.ofBijective _ (freeMap_bijective FA FB hc G hAB)

/-- The free coordinates of the glued partition, from those of `F_𝒜 ∪ F_ℬ` and of `G`. -/
def joinEquiv (hAB : Disjoint A B) :
    (({ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) × (Free G → ℝ)) ≃ᵐ
      (Free (glue FA FB hc G) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (freeEquiv FA FB hc G hAB))

theorem measurePreserving_joinEquiv (hAB : Disjoint A B) :
    MeasurePreserving (joinEquiv FA FB hc G hAB) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ)

theorem joinEquiv_freeMap (hAB : Disjoint A B) (x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ)
    (z : Free G → ℝ) (s : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} ⊕ Free G) :
    joinEquiv FA FB hc G hAB (x, z) (freeMap FA FB hc G hAB s) = Sum.elim x z s := by
  have : freeMap FA FB hc G hAB s = freeEquiv FA FB hc G hAB s := rfl
  rw [this, joinEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  cases s <;> rfl

/-- A sum over the free coordinates of the glued partition, split into the two kinds. -/
theorem sum_joinEquiv (hAB : Disjoint A B) (x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ)
    (z : Free G → ℝ) (S : Finset (Fin n)) :
    (∑ u : Free (glue FA FB hc G), if u.1 ∈ S then joinEquiv FA FB hc G hAB (x, z) u else 0) =
      (∑ a : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ}, if a.1 ∈ S then x a else 0) +
        ∑ j : Free G, if ((A ∪ B)ᶜ).orderEmbOfFin hc j.1 ∈ S then z j else 0 := by
  rw [← (freeEquiv FA FB hc G hAB).sum_comp, Fintype.sum_sum_type]
  have h : ∀ s, freeEquiv FA FB hc G hAB s = freeMap FA FB hc G hAB s := fun _ => rfl
  simp only [h, joinEquiv_freeMap]
  rfl

/-- At the coordinates in `𝒞`, the point of `fiberInt` is the point `w`. -/
theorem fiberPt_union_orderEmbOfFin (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) (i : Fin c) :
    fiberPt (FA.parts ∪ FB.parts) t w x (((A ∪ B)ᶜ).orderEmbOfFin hc i) =
      w (((A ∪ B)ᶜ).orderEmbOfFin hc i) :=
  fiberPt_of_forall_notMem fun _ hP h =>
    orderEmbOfFin_notMem_union hc i (subset_union_of_mem FA FB hP h)

theorem restrictC_fiberPt_union (t : Finset (Fin n) → ℝ) (v : Fin c → ℝ)
    (x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) :
    restrictC hc (fiberPt (FA.parts ∪ FB.parts) t (embedC _ hc v) x) = v :=
  funext fun i => (fiberPt_union_orderEmbOfFin FA FB hc t _ x i).trans (embedC_orderEmbOfFin hc v i)

/-- **The splitting of the affine subspace of the glued partition**: with free coordinates `x`
on `𝒜 ∪ ℬ` and `z` on `𝒞`, its point is the point of `fiberInt` over the point `embG G z` of
`U_G`.  (The lifted blocks have `t = 0`.) -/
theorem affPt_glue_joinEquiv (hAB : Disjoint A B) {t : Finset (Fin n) → ℝ}
    (ht : ∀ P, P ∉ FA.parts → P ∉ FB.parts → t P = 0)
    (x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) (z : Free G → ℝ) :
    affPt (glue FA FB hc G) t (joinEquiv FA FB hc G hAB (x, z)) =
      fiberPt (FA.parts ∪ FB.parts) t (embedC _ hc (embG G z)) x := by
  funext ℓ
  by_cases hℓ : ℓ ∈ A ∪ B
  · by_cases hf : IsFree (FA.parts ∪ FB.parts) ℓ
    · have hg := (isFree_glue_iff_of_mem FA FB hc G hAB hℓ).2 hf
      rw [affPt, fiberPt_of_isFree hg, fiberPt_of_isFree hf]
      exact joinEquiv_freeMap FA FB hc G hAB x z (Sum.inl ⟨ℓ, hf⟩)
    · have hg : ¬ IsFree (glue FA FB hc G).parts ℓ := fun h =>
        hf ((isFree_glue_iff_of_mem FA FB hc G hAB hℓ).1 h)
      rw [affPt, Pairs.fiberPt_not_free _ _ _ _ hg,
        fiberPt_of_filter_eq hf (filter_mem_union FA FB hc G hAB hℓ), part_glue FA FB hc G hAB,
        sum_joinEquiv]
      have h0 : ∀ j : Free G,
          (if ((A ∪ B)ᶜ).orderEmbOfFin hc j.1 ∈ gluePart FA FB hc G ℓ then z j else 0) = 0 :=
        fun j => ite_eq_right fun h => orderEmbOfFin_notMem_union hc j.1
          (subset_union_of_mem FA FB (gluePart_mem_union FA FB hc G hAB hℓ) h)
      simp only [h0, Finset.sum_const_zero, add_zero]
  · obtain ⟨i, rfl⟩ := exists_orderEmbOfFin_eq hc (Finset.mem_compl.2 hℓ)
    rw [fiberPt_union_orderEmbOfFin, embedC_orderEmbOfFin]
    by_cases hf : IsFree G.parts i
    · have hg := (isFree_glue_orderEmbOfFin FA FB hc G hAB i).2 hf
      rw [affPt, fiberPt_of_isFree hg, embG_of_isFree G z hf]
      exact joinEquiv_freeMap FA FB hc G hAB x z (Sum.inr ⟨i, hf⟩)
    · have hg : ¬ IsFree (glue FA FB hc G).parts (((A ∪ B)ᶜ).orderEmbOfFin hc i) := fun h =>
        hf ((isFree_glue_orderEmbOfFin FA FB hc G hAB i).1 h)
      have hmem : ((A ∪ B)ᶜ).orderEmbOfFin hc i ∈ liftC hc (G.part i) :=
        (orderEmbOfFin_mem_liftC hc).2 (RegroupL.mem_part G i)
      have ht0 : t (liftC hc (G.part i)) = 0 := by
        refine ht _ (fun h => ?_) (fun h => ?_)
        · exact orderEmbOfFin_notMem_union hc i (Finset.mem_union_left _ (FA.le h hmem))
        · exact orderEmbOfFin_notMem_union hc i (Finset.mem_union_right _ (FB.le h hmem))
      rw [affPt, Pairs.fiberPt_not_free _ _ _ _ hg, part_glue FA FB hc G hAB,
        gluePart_orderEmbOfFin, embG_of_not_isFree G z hf, ht0, sum_joinEquiv]
      have h0 : ∀ a : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ},
          (if a.1 ∈ liftC hc (G.part i) then x a else 0) = 0 :=
        fun a => ite_eq_right fun h =>
          Finset.mem_compl.1 (liftC_subset hc _ h) (mem_union_of_isFree FA FB a.2)
      simp only [h0, orderEmbOfFin_mem_liftC, Finset.sum_const_zero, zero_add, zero_sub]

end Glue

end Fubini

/-- Fubini for the glued partition `F_𝒜 ∪ F_ℬ ∪ G`. -/
theorem subInt_fiberInt {A B : Finset (Fin n)} (hAB : Disjoint A B) (FA : Finpartition A)
    (FB : Finpartition B) (t : Finset (Fin n) → ℝ)
    (ht : ∀ P, P ∉ FA.parts → P ∉ FB.parts → t P = 0) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c)
    (G : Partn c) {ρ : (Fin c → ℝ) → ℂ} (hρ : Continuous ρ) {ψ : (Fin n → ℝ) → ℂ}
    (hψ : IsTest ψ) :
    subInt G ρ (fun v => fiberInt (FA.parts ∪ FB.parts) t ψ (embedC _ hc v)) =
      affInt (glue FA FB hc G) t (fun u => ρ (restrictC hc u)) ψ := by
  set Φ := Fubini.joinEquiv FA FB hc G hAB
  set g : (Free (glue FA FB hc G) → ℝ) → ℂ := fun z' =>
    ρ (restrictC hc (affPt (glue FA FB hc G) t z')) * ψ (affPt (glue FA FB hc G) t z')
    with hg_def
  have hcont : Continuous (affPt (glue FA FB hc G) t) := Fubini.continuous_fiberPt _ _ _
  have hemb : Topology.IsClosedEmbedding (affPt (glue FA FB hc G) t) :=
    Fubini.isClosedEmbedding_fiberPt _ _ _
  have hg : Integrable g := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hρ.comp ((Fubini.continuous_restrictC hc).comp hcont)).mul
        (hψ.1.continuous.comp hcont)) ?_
    exact (hψ.2.comp_isClosedEmbedding hemb).mul_left
  have hΦ : MeasurePreserving Φ volume volume := Fubini.measurePreserving_joinEquiv FA FB hc G hAB
  have hgΦ : Integrable (g ∘ Φ) (volume.prod volume) := hΦ.integrable_comp_of_integrable hg
  have key : ∀ x z, g (Φ (x, z)) =
      ρ (embG G z) * ψ (fiberPt (FA.parts ∪ FB.parts) t (embedC _ hc (embG G z)) x) := by
    intro x z
    simp only [hg_def, Φ, Fubini.affPt_glue_joinEquiv FA FB hc G hAB ht,
      Fubini.restrictC_fiberPt_union]
  calc subInt G ρ (fun v => fiberInt (FA.parts ∪ FB.parts) t ψ (embedC _ hc v))
      = ∫ z : Free G → ℝ, ∫ x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ, g (Φ (x, z)) := by
        unfold subInt fiberInt
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [key]
        exact (integral_const_mul _ _).symm
    _ = ∫ p, (g ∘ Φ) p ∂(volume.prod volume) := (integral_prod_symm _ hgΦ).symm
    _ = ∫ z', g z' := hΦ.integral_comp' g
    _ = affInt (glue FA FB hc G) t (fun u => ρ (restrictC hc u)) ψ := rfl

end TwistedCorrelations.Proof.P52
