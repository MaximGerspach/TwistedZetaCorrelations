/-
  Corollaries 1.3, 1.4: symmetry ("for symmetric `φ` the integral only depends on the sizes of the
  blocks").  For a tuple of blocks `P` with sizes `ns`, let `π` be the permutation of `{1, …, n}`
  that maps `P_i` onto the `i`-th standard block and `𝒞` onto the last `c` coordinates, increasingly
  on each of these sets.  `π` maps the smallest element of each block to the smallest element of
  its image, so it maps the free coordinates of `fiberInt` (`IsFree`) to free coordinates, and
  `fiberPt` for the standard blocks at `embedC (stdC n c) v` is `fiberPt` for `P` at
  `embedC (tupleC P) v` composed with `π⁻¹`.  Reindexing the integral over the free coordinates
  (a measure-preserving `MeasurableEquiv.piCongrLeft`) and the symmetry of `ψ` give the claim.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor.SymAux

open TwistedCorrelations.Proof

/-! ### A permutation increasing on the fibres of two labellings -/

section FiberPerm

variable {α β : Type*} [Fintype α] [LinearOrder α] [DecidableEq β] (f g : α → β)
  (h : ∀ b, Fintype.card {x // f x = b} = Fintype.card {x // g x = b})

/-- The increasing bijection between the fibres of `f` and `g` over `b`. -/
def fiberIso (b : β) : {x // f x = b} ≃o {x // g x = b} :=
  (Fintype.orderIsoFinOfCardEq _ (h b)).symm.trans (Fintype.orderIsoFinOfCardEq _ rfl)

/-- The permutation mapping each fibre of `f` increasingly onto the fibre of `g`. -/
def fiberPerm : Equiv.Perm α :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun b => (fiberIso f g h b).toEquiv).trans (Equiv.sigmaFiberEquiv g))

lemma fiberPerm_apply (b : β) (x : {x // f x = b}) :
    fiberPerm f g h x.1 = (fiberIso f g h b x).1 := by
  obtain ⟨x, rfl⟩ := x
  rfl

lemma fiberPerm_label (x : α) : g (fiberPerm f g h x) = f x := by
  rw [fiberPerm_apply f g h (f x) ⟨x, rfl⟩]
  exact (fiberIso f g h _ _).2

lemma fiberPerm_lt_iff {x y : α} (hxy : f x = f y) :
    fiberPerm f g h x < fiberPerm f g h y ↔ x < y := by
  rw [fiberPerm_apply f g h (f y) ⟨x, hxy⟩, fiberPerm_apply f g h (f y) ⟨y, rfl⟩]
  exact (fiberIso f g h _).lt_iff_lt

end FiberPerm

/-! ### `fiberInt` is invariant under permutations increasing on the blocks -/

section Perm

variable {n : ℕ}

lemma isFree_image_iff (σ : Equiv.Perm (Fin n)) {Ps : Finset (Finset (Fin n))}
    (hmono : ∀ P ∈ Ps, ∀ x ∈ P, ∀ y ∈ P, σ x < σ y ↔ x < y) (ℓ : Fin n) :
    IsFree (Ps.image (Finset.map σ.toEmbedding)) (σ ℓ) ↔ IsFree Ps ℓ := by
  constructor
  · rintro ⟨Q, hQ, hℓQ, ℓ', hℓ'Q, hlt⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hℓQ
    rw [Finset.mem_map_equiv] at hℓ'Q
    refine ⟨P, hP, hℓQ, σ.symm ℓ', hℓ'Q, ?_⟩
    rw [← hmono P hP _ hℓ'Q _ hℓQ, Equiv.apply_symm_apply]
    exact hlt
  · rintro ⟨P, hP, hℓP, ℓ', hℓ'P, hlt⟩
    refine ⟨P.map σ.toEmbedding, Finset.mem_image_of_mem _ hP, ?_, σ ℓ', ?_,
      (hmono P hP _ hℓ'P _ hℓP).2 hlt⟩
    · rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact hℓP
    · rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact hℓ'P

/-- The bijection between the free coordinates induced by `σ`. -/
def freeEquiv (σ : Equiv.Perm (Fin n)) {Ps : Finset (Finset (Fin n))}
    (hmono : ∀ P ∈ Ps, ∀ x ∈ P, ∀ y ∈ P, σ x < σ y ↔ x < y) :
    {ℓ // IsFree Ps ℓ} ≃ {ℓ // IsFree (Ps.image (Finset.map σ.toEmbedding)) ℓ} :=
  σ.subtypeEquiv fun ℓ => (isFree_image_iff σ hmono ℓ).symm

lemma fiberPt_perm (σ : Equiv.Perm (Fin n)) {Ps : Finset (Finset (Fin n))}
    (hmono : ∀ P ∈ Ps, ∀ x ∈ P, ∀ y ∈ P, σ x < σ y ↔ x < y)
    {t t' : Finset (Fin n) → ℝ} (ht : ∀ P ∈ Ps, t' (P.map σ.toEmbedding) = t P)
    {w w' : Fin n → ℝ} (hw : ∀ ℓ, w' (σ ℓ) = w ℓ) (v : {ℓ // IsFree Ps ℓ} → ℝ) (ℓ : Fin n) :
    fiberPt (Ps.image (Finset.map σ.toEmbedding)) t' w'
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (freeEquiv σ hmono) v) (σ ℓ) =
      fiberPt Ps t w v ℓ := by
  set e := freeEquiv σ hmono with he_def
  have he : ∀ u, MeasurableEquiv.piCongrLeft (fun _ => ℝ) e v (e u) = v u := fun u =>
    MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => ℝ) v u
  by_cases hf : IsFree Ps ℓ
  · have hf' := (isFree_image_iff σ hmono ℓ).2 hf
    rw [fiberPt, dite_eq_left hf', fiberPt, dite_eq_left hf]
    exact he ⟨ℓ, hf⟩
  · have hf' : ¬ IsFree (Ps.image (Finset.map σ.toEmbedding)) (σ ℓ) := fun h' =>
      hf ((isFree_image_iff σ hmono ℓ).1 h')
    rw [fiberPt, dite_eq_right hf', fiberPt, dite_eq_right hf]
    by_cases hb : ∃ P ∈ Ps, ℓ ∈ P
    · have hb' : ∃ Q ∈ Ps.image (Finset.map σ.toEmbedding), σ ℓ ∈ Q := by
        obtain ⟨P, hP, hℓ⟩ := hb
        refine ⟨_, Finset.mem_image_of_mem _ hP, ?_⟩
        rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]; exact hℓ
      rw [ite_eq_left hb', ite_eq_left hb, Finset.sum_filter, Finset.sum_filter, Finset.sum_image]
      · refine Finset.sum_congr rfl fun P hP => ?_
        have hiff : σ ℓ ∈ P.map σ.toEmbedding ↔ ℓ ∈ P := by
          rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
        by_cases hℓP : ℓ ∈ P
        · rw [ite_eq_left (hiff.2 hℓP), ite_eq_left hℓP, ht P hP, ← e.sum_comp]
          congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          have hu : (e u).1 ∈ P.map σ.toEmbedding ↔ u.1 ∈ P := by
            change σ u.1 ∈ _ ↔ _
            rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
          by_cases huP : u.1 ∈ P
          · rw [ite_eq_left (hu.2 huP), ite_eq_left huP, he u]
          · rw [ite_eq_right (mt hu.1 huP), ite_eq_right huP]
        · rw [ite_eq_right (mt hiff.1 hℓP), ite_eq_right hℓP]
      · intro P _ Q _ hPQ
        exact Finset.map_injective _ hPQ
    · have hb' : ¬ ∃ Q ∈ Ps.image (Finset.map σ.toEmbedding), σ ℓ ∈ Q := by
        rintro ⟨Q, hQ, hℓQ⟩
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
        rw [Finset.mem_map_equiv, Equiv.symm_apply_apply] at hℓQ
        exact hb ⟨P, hP, hℓQ⟩
      rw [ite_eq_right hb', ite_eq_right hb, hw]

lemma fiberInt_perm {ψ : (Fin n → ℝ) → ℂ} (hsym : IsSymmetric ψ) (σ : Equiv.Perm (Fin n))
    {Ps : Finset (Finset (Fin n))} (hmono : ∀ P ∈ Ps, ∀ x ∈ P, ∀ y ∈ P, σ x < σ y ↔ x < y)
    {t t' : Finset (Fin n) → ℝ} (ht : ∀ P ∈ Ps, t' (P.map σ.toEmbedding) = t P)
    {w w' : Fin n → ℝ} (hw : ∀ ℓ, w' (σ ℓ) = w ℓ) :
    fiberInt (Ps.image (Finset.map σ.toEmbedding)) t' ψ w' = fiberInt Ps t ψ w := by
  unfold fiberInt
  rw [← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (freeEquiv σ hmono)).integral_comp']
  congr 1
  funext v
  have key : fiberPt (Ps.image (Finset.map σ.toEmbedding)) t' w'
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (freeEquiv σ hmono) v) ∘ σ =
      fiberPt Ps t w v := funext fun ℓ => fiberPt_perm σ hmono ht hw v ℓ
  rw [← key, hsym]

end Perm

/-! ### The labellings of a block tuple and of the standard tuple -/

section Labels

variable {n r : ℕ}

/-- The index of the block of `P` containing `ℓ`, or `none`. -/
def labP (P : Fin r → Finset (Fin n)) (ℓ : Fin n) : Option ℕ :=
  if h : ∃ i, ℓ ∈ P i then some (h.choose : ℕ) else none

/-- The index of the standard block containing `ℓ`, or `none`. -/
def labS {c : ℕ} (ns : Composition (n - c)) (ℓ : Fin n) : Option ℕ :=
  if h : (ℓ : ℕ) < n - c then some (ns.index ⟨ℓ, h⟩ : ℕ) else none

lemma mem_tupleC {P : Fin r → Finset (Fin n)} {ℓ : Fin n} : ℓ ∈ tupleC P ↔ ∀ i, ℓ ∉ P i := by
  simp only [tupleC, Finset.mem_compl, Finset.mem_sup, Finset.mem_univ, true_and, not_exists]

lemma labP_eq_some_iff {P : Fin r → Finset (Fin n)} (hP : IsBlockTuple P) (ℓ : Fin n)
    (i : Fin r) : labP P ℓ = some (i : ℕ) ↔ ℓ ∈ P i := by
  unfold labP
  split_ifs with h
  · rw [Option.some_inj]
    constructor
    · intro hi
      have := h.choose_spec
      rwa [Fin.ext hi] at this
    · intro hℓ
      by_contra hne
      exact Finset.disjoint_left.1 (hP.2 _ _ fun e => hne (congrArg _ e)) h.choose_spec hℓ
  · simp only [false_iff]
    exact fun hℓ => h ⟨i, hℓ⟩

lemma labP_eq_none_iff (P : Fin r → Finset (Fin n)) (ℓ : Fin n) :
    labP P ℓ = none ↔ ℓ ∈ tupleC P := by
  rw [mem_tupleC]
  unfold labP
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simp only [true_iff]
    exact fun i hi => h ⟨i, hi⟩

lemma labP_lt {P : Fin r → Finset (Fin n)} {ℓ : Fin n} {k : ℕ} (h : labP P ℓ = some k) :
    k < r := by
  unfold labP at h
  split_ifs at h with h'
  rw [Option.some_inj] at h
  exact h ▸ (h'.choose).2

lemma labS_eq_some_iff {c : ℕ} (ns : Composition (n - c)) (ℓ : Fin n) (i : Fin ns.length) :
    labS ns ℓ = some (i : ℕ) ↔ ℓ ∈ stdBlock ns i := by
  unfold labS stdBlock
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · rw [Option.some_inj, ← Fin.ext_iff]
    exact ⟨fun hi => ⟨h, hi⟩, fun ⟨_, hi⟩ => hi⟩
  · simp only [false_iff, not_exists]
    exact fun h' => absurd h' h

lemma labS_eq_none_iff {c : ℕ} (ns : Composition (n - c)) (ℓ : Fin n) :
    labS ns ℓ = none ↔ ℓ ∈ stdC n c := by
  unfold labS stdC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · simp only [false_iff, not_le]
    exact h
  · simp only [true_iff]
    exact not_lt.1 h

lemma labS_lt {c : ℕ} {ns : Composition (n - c)} {ℓ : Fin n} {k : ℕ} (h : labS ns ℓ = some k) :
    k < ns.length := by
  unfold labS at h
  split_ifs at h with h'
  rw [Option.some_inj] at h
  exact h ▸ (ns.index _).2

lemma card_stdBlock {c : ℕ} (ns : Composition (n - c)) (i : Fin ns.length) :
    (stdBlock ns i).card = ns.blocksFun i := by
  have : stdBlock ns i = Finset.univ.map
      ((ns.embedding i).toEmbedding.trans (Fin.castLEEmb (Nat.sub_le n c))) := by
    ext l
    simp only [stdBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.trans_apply]
    constructor
    · rintro ⟨hl, hi⟩
      have hmem : (⟨l, hl⟩ : Fin (n - c)) ∈ Set.range (ns.embedding i) :=
        ns.mem_range_embedding_iff'.2 hi.symm
      obtain ⟨k, hk⟩ := hmem
      refine ⟨k, ?_⟩
      ext
      simp [hk]
    · rintro ⟨k, hk⟩
      subst hk
      exact ⟨(ns.embedding i k).2,
        (congrArg ns.index (Fin.ext rfl)).trans (ns.index_embedding i k)⟩
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma length_eq {c : ℕ} {P : Fin r → Finset (Fin n)} {ns : Composition (n - c)}
    (hns : ns.blocks = List.ofFn fun i => (P i).card) : ns.length = r := by
  rw [Composition.length, hns, List.length_ofFn]

lemma blocksFun_eq {c : ℕ} {P : Fin r → Finset (Fin n)} {ns : Composition (n - c)}
    (hns : ns.blocks = List.ofFn fun i => (P i).card) (k : ℕ) (hk : k < r)
    (hk' : k < ns.length) : ns.blocksFun ⟨k, hk'⟩ = (P ⟨k, hk⟩).card := by
  have h1 := congrArg (fun l : List ℕ => l[k]?) (ns.ofFn_blocksFun.trans hns)
  simp only [List.getElem?_ofFn] at h1
  simpa [hk, hk'] using h1

lemma card_fiber {c : ℕ} {P : Fin r → Finset (Fin n)} (hP : IsBlockTuple P)
    (hc : (tupleC P).card = c) {ns : Composition (n - c)}
    (hns : ns.blocks = List.ofFn fun i => (P i).card) (hc' : (stdC n c).card = c)
    (b : Option ℕ) :
    Fintype.card {x // labP P x = b} = Fintype.card {x // labS ns x = b} := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  rcases b with _ | k
  · rw [Finset.filter_congr (fun x _ => labP_eq_none_iff P x),
      Finset.filter_congr (fun x _ => labS_eq_none_iff ns x)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hc, hc']
  · by_cases hk : k < r
    · have hk' : k < ns.length := (length_eq hns).symm ▸ hk
      rw [Finset.filter_congr (fun x _ => labP_eq_some_iff hP x ⟨k, hk⟩),
        Finset.filter_congr (fun x _ => labS_eq_some_iff ns x ⟨k, hk'⟩)]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [card_stdBlock, blocksFun_eq hns k hk hk']
    · rw [Finset.filter_false_of_mem, Finset.filter_false_of_mem]
      · intro x _ hx
        exact hk ((length_eq hns) ▸ labS_lt hx)
      · intro x _ hx
        exact hk (labP_lt hx)

end Labels

end TwistedCorrelations.Proof.Cor.SymAux

namespace TwistedCorrelations.Proof.Cor

theorem chiS_tuple_eq_std {n r : ℕ} {ψ : (Fin n → ℝ) → ℂ} (hsym : IsSymmetric ψ)
    {P : Fin r → Finset (Fin n)} (hP : IsBlockTuple P) {c : ℕ} (hc : (tupleC P).card = c)
    (ns : Composition (n - c)) (hns : ns.blocks = List.ofFn fun i => (P i).card)
    (hc' : (stdC n c).card = c) (τ : ℝ) :
    chiS (Finset.univ.image P) (tConst (Finset.univ.image P) τ) ψ (tupleC P) hc =
      chiS (Finset.univ.image (stdBlock ns)) (tConst (Finset.univ.image (stdBlock ns)) τ) ψ
        (stdC n c) hc' := by
  open SymAux in
  set σ := fiberPerm (labP P) (labS ns) (card_fiber hP hc hns hc') with hσ
  have hlab : ∀ x, labS ns (σ x) = labP P x := fiberPerm_label _ _ _
  have hlen := length_eq hns
  -- `σ` maps `P i` onto the `i`-th standard block
  have hmap : ∀ i, (P i).map σ.toEmbedding = stdBlock ns (Fin.cast hlen.symm i) := by
    intro i
    ext x
    rw [Finset.mem_map_equiv, ← labP_eq_some_iff hP, ← labS_eq_some_iff, Fin.val_cast,
      ← hlab, Equiv.apply_symm_apply]
  have hQ : Finset.univ.image (stdBlock ns) =
      (Finset.univ.image P).image (Finset.map σ.toEmbedding) := by
    rw [Finset.image_image]
    ext Q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hmap]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.cast hlen j, by simp⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
  have hmono : ∀ Q ∈ Finset.univ.image P, ∀ x ∈ Q, ∀ y ∈ Q, σ x < σ y ↔ x < y := by
    intro Q hQ x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hQ
    exact fiberPerm_lt_iff _ _ _
      (((labP_eq_some_iff hP x i).2 hx).trans ((labP_eq_some_iff hP y i).2 hy).symm)
  -- `σ` maps `tupleC P` increasingly onto `stdC n c`
  have hC : ∀ j : Fin c, σ ((tupleC P).orderEmbOfFin hc j) = (stdC n c).orderEmbOfFin hc' j := by
    have := Finset.orderEmbOfFin_unique hc' (f := fun j => σ ((tupleC P).orderEmbOfFin hc j))
      (fun j => by
        rw [← labS_eq_none_iff ns, hlab, labP_eq_none_iff]
        exact Finset.orderEmbOfFin_mem _ _ _)
      (fun j j' hjj' => by
        refine (fiberPerm_lt_iff _ _ _ ?_).2 (((tupleC P).orderEmbOfFin hc).strictMono hjj')
        rw [(labP_eq_none_iff P _).2 (Finset.orderEmbOfFin_mem _ _ _),
          (labP_eq_none_iff P _).2 (Finset.orderEmbOfFin_mem _ _ _)])
    exact fun j => congrFun this j
  have hw : ∀ v ℓ, embedC (stdC n c) hc' v (σ ℓ) = embedC (tupleC P) hc v ℓ := by
    intro v ℓ
    by_cases hℓ : ℓ ∈ tupleC P
    · have hσℓ : σ ℓ ∈ stdC n c := by
        rw [← labS_eq_none_iff ns, hlab, labP_eq_none_iff]; exact hℓ
      unfold embedC
      rw [dite_eq_left hℓ, dite_eq_left hσℓ]
      congr 1
      rw [OrderIso.symm_apply_eq]
      apply Subtype.ext
      rw [Finset.coe_orderIsoOfFin_apply, ← hC, ← Finset.coe_orderIsoOfFin_apply,
        OrderIso.apply_symm_apply]
    · have hσℓ : σ ℓ ∉ stdC n c := by
        rw [← labS_eq_none_iff ns, hlab, labP_eq_none_iff]; exact hℓ
      unfold embedC
      rw [dite_eq_right hℓ, dite_eq_right hσℓ]
  funext v
  unfold chiS
  rw [hQ]
  symm
  refine fiberInt_perm hsym σ hmono (fun Q hQ' => ?_) (hw v)
  have hQ'' : Q.map σ.toEmbedding ∈ (Finset.univ.image P).image (Finset.map σ.toEmbedding) :=
    Finset.mem_image_of_mem _ hQ'
  simp only [tConst, ite_eq_left hQ', ite_eq_left hQ'']

end TwistedCorrelations.Proof.Cor
