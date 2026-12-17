/-
  Corollary 1.3: from `(𝒜, ℬ, F_𝒜, F_ℬ)` to ordered tuples of blocks.  A partition `F_𝒜` with `s`
  blocks has `s!` enumerations; enumerating the blocks of `F_𝒜` and then those of `F_ℬ` gives a
  bijection with the tuples `(P₁, …, P_{s+t})` of pairwise disjoint non-empty sets
  (`𝒜 = P₁ ∪ ⋯ ∪ P_s`, `ℬ = P_{s+1} ∪ ⋯ ∪ P_{s+t}`), and `μ(F_𝒜) μ(F_ℬ) = μ(P)`.  This is the step
  "each `G` arises `binom(r, ω(a))` times" of the proof of the corollary, with the factor
  `ω(a)! ω(b)!` of the convolutions.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor.RegroupAux

open Finset

/-! ### Injective tuples and their images -/

section Inj

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- There are `s!` injective `P : Fin s → α` with image `S` when `|S| = s`. -/
lemma card_inj_image (s : ℕ) (S : Finset α) (hS : S.card = s) :
    (univ.filter (fun P : Fin s → α => Function.Injective P ∧ univ.image P = S)).card =
      s.factorial := by
  have e : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  have hcard : Fintype.card (Fin s ≃ S) = s.factorial := by
    rw [Fintype.card_equiv e, Fintype.card_fin]
  rw [← hcard, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun (f : Fin s ≃ S) _ => fun i => (f i : α)) ?_ ?_ ?_
  · intro f _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i j h => f.injective (Subtype.ext h), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (f i).2
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, by simp⟩
  · intro f _ g _ h
    ext i
    exact congrFun h i
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨hinj, him⟩ := hP
    have hmem : ∀ i, P i ∈ S := fun i => him ▸ Finset.mem_image_of_mem P (Finset.mem_univ i)
    refine ⟨Equiv.ofBijective (fun i => ⟨P i, hmem i⟩)
      ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩, Finset.mem_univ _, rfl⟩
    rintro ⟨x, hx⟩
    rw [← him] at hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩

/-- Summing a function of the image over the injective tuples of length `s`. -/
lemma sum_inj_image {M : Type*} [AddCommMonoid M] (s : ℕ) (g : Finset α → M) :
    ∑ P ∈ univ.filter (fun P : Fin s → α => Function.Injective P), g (univ.image P) =
      s.factorial • ∑ S ∈ univ.filter (fun S : Finset α => S.card = s), g S := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P : Fin s → α => univ.image P)
      (t := univ.filter (fun S : Finset α => S.card = s)), Finset.smul_sum]
  · refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.mem_filter] at hS
    rw [Finset.sum_congr rfl (g := fun _ => g S), Finset.sum_const, Finset.filter_filter,
      card_inj_image s S hS.2]
    intro P hP
    rw [(Finset.mem_filter.mp hP).2]
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rw [Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin]

end Inj

/-! ### Finite partitions as sets of parts -/

section Part

variable {n : ℕ}

/-- A set of non-empty, pairwise disjoint sets. -/
def Valid (S : Finset (Finset (Fin n))) : Prop :=
  (∀ X ∈ S, X.Nonempty) ∧ ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → Disjoint X Y

instance : DecidablePred (Valid (n := n)) := fun _ => by unfold Valid; infer_instance

/-- The partition of `⋃ S` with parts `S`. -/
def toFinpartition (S : Finset (Finset (Fin n))) (hS : Valid S) : Finpartition (S.sup id) where
  parts := S
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun X hX Y hY h => hS.2 X hX Y hY h
  sup_parts := rfl
  bot_notMem := fun h => by simpa using hS.1 ⊥ h

lemma valid_parts {A : Finset (Fin n)} (F : Finpartition A) : Valid F.parts :=
  ⟨fun _ hX => Finset.nonempty_iff_ne_empty.mpr (F.ne_bot hX),
    fun _ hX _ hY h => F.disjoint hX hY h⟩

/-- A sum over `(A, F_A)` with `|F_A| = s` is a sum over the sets of parts. -/
lemma sum_finpartition {M : Type*} [AddCommMonoid M] (s : ℕ)
    (φ : Finset (Fin n) → Finset (Finset (Fin n)) → M) :
    ∑ A : Finset (Fin n), ∑ FA ∈ univ.filter (fun FA : Finpartition A => FA.parts.card = s),
      φ A FA.parts =
    ∑ S ∈ univ.filter (fun S : Finset (Finset (Fin n)) => S.card = s ∧ Valid S),
      φ (S.sup id) S := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => x.2.parts) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx, valid_parts x.2⟩
  · rintro ⟨A₁, F₁⟩ _ ⟨A₂, F₂⟩ _ h
    simp only at h
    have hA : A₁ = A₂ := by rw [← F₁.sup_parts, ← F₂.sup_parts, h]
    subst hA
    have : F₁ = F₂ := Finpartition.ext h
    subst this
    rfl
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨⟨S.sup id, toFinpartition S hS.2⟩, by simp [toFinpartition, hS.1], rfl⟩
  · rintro ⟨A, F⟩ _
    simp only
    rw [F.sup_parts]

end Part

/-! ### Block tuples -/

section Block

variable {n : ℕ}

/-- `μ` of a set of parts. -/
def mS (S : Finset (Finset (Fin n))) : ℂ :=
  ∏ X ∈ S, ((-1 : ℂ) ^ (X.card - 1) * ((X.card - 1).factorial : ℂ))

lemma muPart_eq {A : Finset (Fin n)} (F : Finpartition A) : (muPart F : ℂ) = mS F.parts := by
  unfold muPart mS
  push_cast
  rfl

lemma block_injective {r : ℕ} {P : Fin r → Finset (Fin n)} (h : IsBlockTuple P) :
    Function.Injective P := by
  intro i j hij
  by_contra hne
  have := h.2 i j hne
  rw [hij, disjoint_self, Finset.bot_eq_empty] at this
  exact (h.1 j).ne_empty this

lemma block_iff {r : ℕ} (P : Fin r → Finset (Fin n)) :
    IsBlockTuple P ↔ Function.Injective P ∧ Valid (univ.image P) := by
  constructor
  · intro h
    refine ⟨block_injective h, ?_, ?_⟩
    · intro X hX
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
      exact h.1 i
    · intro X hX Y hY hXY
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hY
      exact h.2 i j fun hij => hXY (hij ▸ rfl)
  · rintro ⟨hinj, hne, hdisj⟩
    exact ⟨fun i => hne _ (Finset.mem_image_of_mem P (Finset.mem_univ i)),
      fun i j hij => hdisj _ (Finset.mem_image_of_mem P (Finset.mem_univ i)) _
        (Finset.mem_image_of_mem P (Finset.mem_univ j)) (hinj.ne hij)⟩

lemma block_append_iff {s t : ℕ} (P₁ : Fin s → Finset (Fin n)) (P₂ : Fin t → Finset (Fin n)) :
    IsBlockTuple (Fin.append P₁ P₂) ↔
      IsBlockTuple P₁ ∧ IsBlockTuple P₂ ∧ Disjoint (univ.sup P₁) (univ.sup P₂) := by
  constructor
  · rintro ⟨hne, hd⟩
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, ⟨fun i => ?_, fun i j hij => ?_⟩, ?_⟩
    · simpa using hne (Fin.castAdd t i)
    · simpa using hd (Fin.castAdd t i) (Fin.castAdd t j) (by simpa using hij)
    · simpa using hne (Fin.natAdd s i)
    · simpa using hd (Fin.natAdd s i) (Fin.natAdd s j) (by simpa using hij)
    · rw [Finset.disjoint_sup_left]
      intro i _
      rw [Finset.disjoint_sup_right]
      intro j _
      have := hd (Fin.castAdd t i) (Fin.natAdd s j) (fun h => by
        have := congrArg Fin.val h
        simp at this
        omega)
      simpa using this
  · rintro ⟨⟨hne₁, hd₁⟩, ⟨hne₂, hd₂⟩, hd⟩
    have h12 : ∀ i j, Disjoint (P₁ i) (P₂ j) := fun i j =>
      Finset.disjoint_sup_right.mp (Finset.disjoint_sup_left.mp hd (Finset.mem_univ i))
        (Finset.mem_univ j)
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · cases i using Fin.addCases with
      | left i => simpa using hne₁ i
      | right i => simpa using hne₂ i
    · cases i using Fin.addCases with
      | left i =>
        cases j using Fin.addCases with
        | left j => simpa using hd₁ i j (fun h => hij (h ▸ rfl))
        | right j => simpa using h12 i j
      | right i =>
        cases j using Fin.addCases with
        | left j => simpa using (h12 j i).symm
        | right j => simpa using hd₂ i j (fun h => hij (h ▸ rfl))

lemma muTuple_append {s t : ℕ} (P₁ : Fin s → Finset (Fin n)) (P₂ : Fin t → Finset (Fin n))
    (h₁ : Function.Injective P₁) (h₂ : Function.Injective P₂) :
    muTuple (Fin.append P₁ P₂) = mS (univ.image P₁) * mS (univ.image P₂) := by
  unfold muTuple mS
  rw [Fin.prod_univ_add, Finset.prod_image (fun _ _ _ _ h => h₁ h),
    Finset.prod_image (fun _ _ _ _ h => h₂ h)]
  simp only [Fin.append_left, Fin.append_right]

lemma image_append {s t : ℕ} (P₁ : Fin s → Finset (Fin n)) (P₂ : Fin t → Finset (Fin n)) :
    univ.image (Fin.append P₁ P₂) = univ.image P₁ ∪ univ.image P₂ := by
  ext X
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simp⟩
    | right i => exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd t i, by simp⟩
    · exact ⟨Fin.natAdd s i, by simp⟩

/-- The summand in terms of the two sets of parts. -/
def Fst (Y : Finset (Finset (Fin n)) → ℂ) (S T : Finset (Finset (Fin n))) : ℂ :=
  if Valid S ∧ Valid T ∧ Disjoint (S.sup id) (T.sup id) then mS S * mS T * Y (S ∪ T) else 0

end Block

end TwistedCorrelations.Proof.Cor.RegroupAux

namespace TwistedCorrelations.Proof.Cor

open Finset RegroupAux

theorem regroup {n : ℕ} (s t : ℕ) (Y : Finset (Finset (Fin n)) → ℂ) :
    ((s.factorial : ℂ) * (t.factorial : ℂ)) * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (if Disjoint A B then
        ∑ FA ∈ Finset.univ.filter (fun FA : Finpartition A => FA.parts.card = s),
        ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
          (muPart FA : ℂ) * (muPart FB : ℂ) * Y (FA.parts ∪ FB.parts)
      else 0) =
    ∑ P ∈ Finset.univ.filter (fun P : Fin (s + t) → Finset (Fin n) => IsBlockTuple P),
      muTuple P * Y (Finset.univ.image P) := by
  -- the left side as a sum over the sets of parts
  have hL : ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (if Disjoint A B then
        ∑ FA ∈ Finset.univ.filter (fun FA : Finpartition A => FA.parts.card = s),
        ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
          (muPart FA : ℂ) * (muPart FB : ℂ) * Y (FA.parts ∪ FB.parts)
      else 0) =
      ∑ S ∈ univ.filter (fun S : Finset (Finset (Fin n)) => S.card = s ∧ Valid S),
      ∑ T ∈ univ.filter (fun T : Finset (Finset (Fin n)) => T.card = t ∧ Valid T),
        if Disjoint (S.sup id) (T.sup id) then mS S * mS T * Y (S ∪ T) else 0 := by
    calc _ = ∑ A : Finset (Fin n),
          ∑ FA ∈ Finset.univ.filter (fun FA : Finpartition A => FA.parts.card = s),
          ∑ B : Finset (Fin n),
          ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
            if Disjoint A B then mS FA.parts * mS FB.parts * Y (FA.parts ∪ FB.parts)
            else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs with h
          · simp only [muPart_eq]
          · simp
      _ = ∑ S ∈ univ.filter (fun S : Finset (Finset (Fin n)) => S.card = s ∧ Valid S),
          ∑ B : Finset (Fin n),
          ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
            if Disjoint (S.sup id) B then mS S * mS FB.parts * Y (S ∪ FB.parts) else 0 :=
          sum_finpartition s (fun A S => ∑ B : Finset (Fin n),
            ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
              if Disjoint A B then mS S * mS FB.parts * Y (S ∪ FB.parts) else 0)
      _ = _ := Finset.sum_congr rfl fun S _ =>
          sum_finpartition t (fun B T =>
            if Disjoint (S.sup id) B then mS S * mS T * Y (S ∪ T) else 0)
  -- the right side as a sum over pairs of injective tuples
  have hR : ∑ P ∈ Finset.univ.filter (fun P : Fin (s + t) → Finset (Fin n) => IsBlockTuple P),
      muTuple P * Y (Finset.univ.image P) =
      ∑ P₁ ∈ univ.filter (fun P : Fin s → Finset (Fin n) => Function.Injective P),
      ∑ P₂ ∈ univ.filter (fun P : Fin t → Finset (Fin n) => Function.Injective P),
        Fst Y (univ.image P₁) (univ.image P₂) := by
    rw [Finset.sum_filter]
    rw [← Fintype.sum_equiv (Fin.appendEquiv s t)
      (fun p => if IsBlockTuple (Fin.append p.1 p.2) then
        muTuple (Fin.append p.1 p.2) * Y (univ.image (Fin.append p.1 p.2)) else 0) _
      (fun p => by simp only [Fin.appendEquiv]; rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun P₁ _ => ?_
    rw [Finset.sum_filter]
    by_cases h₁ : Function.Injective P₁
    · simp only [h₁, ↓reduceIte]
      refine Finset.sum_congr rfl fun P₂ _ => ?_
      by_cases h₂ : Function.Injective P₂
      · simp only [h₂, ↓reduceIte]
        have hiff : IsBlockTuple (Fin.append P₁ P₂) ↔ Valid (univ.image P₁) ∧
            Valid (univ.image P₂) ∧ Disjoint ((univ.image P₁).sup id) ((univ.image P₂).sup id) := by
          rw [block_append_iff, block_iff P₁, block_iff P₂, Finset.sup_image, Finset.sup_image]
          simp only [h₁, h₂, true_and, Function.id_comp]
        rw [muTuple_append _ _ h₁ h₂, image_append, Fst]
        exact if_congr hiff rfl rfl
      · have hb : ¬ IsBlockTuple (Fin.append P₁ P₂) := fun h =>
          h₂ (block_injective ((block_append_iff _ _).mp h).2.1)
        simp only [h₂, hb, ↓reduceIte]
    · simp only [h₁, ↓reduceIte]
      refine Finset.sum_eq_zero fun P₂ _ => ?_
      have hb : ¬ IsBlockTuple (Fin.append P₁ P₂) := fun h =>
        h₁ (block_injective ((block_append_iff _ _).mp h).1)
      simp only [hb, ↓reduceIte]
  -- counting the enumerations
  have hR2 : ∑ P₁ ∈ univ.filter (fun P : Fin s → Finset (Fin n) => Function.Injective P),
      ∑ P₂ ∈ univ.filter (fun P : Fin t → Finset (Fin n) => Function.Injective P),
        Fst Y (univ.image P₁) (univ.image P₂) =
      ((s.factorial : ℂ) * (t.factorial : ℂ)) *
        ∑ S ∈ univ.filter (fun S : Finset (Finset (Fin n)) => S.card = s),
        ∑ T ∈ univ.filter (fun T : Finset (Finset (Fin n)) => T.card = t), Fst Y S T := by
    rw [Finset.sum_congr rfl fun P₁ _ => sum_inj_image t (fun T => Fst Y (univ.image P₁) T),
      ← Finset.smul_sum,
      sum_inj_image s (fun S => ∑ T ∈ univ.filter (fun T : Finset (Finset (Fin n)) =>
        T.card = t), Fst Y S T)]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hL, hR, hR2]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  by_cases hS : Valid S
  · by_cases hc : S.card = s
    · simp only [hS, hc, and_self, ↓reduceIte]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : Valid T <;> simp [Fst, hS, hT]
    · simp [hc]
  · simp [Fst, hS]

end TwistedCorrelations.Proof.Cor
