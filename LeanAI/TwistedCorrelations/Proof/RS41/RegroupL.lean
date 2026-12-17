/-
  Regrouping the left side of [RS1, Theorem 4.1] according to the partition `G`
  ([RS1, Proposition 4.1, (4.25)]).

  For fixed `G`, the partitions `F` paired by `G` correspond to the choices, for every block `Q`
  of `G`, of a set `A_Q ⊆ Q` that contains `min Q`: `A_Q` is the block of `F` containing
  `min Q`, and the other block of `F` inside `Q`, if any, is `Q \ A_Q`.  Under this
  correspondence the term `μ(F) ∏_Q lw F Q` of `F` is the product over `Q` of the term of
  `A_Q` in `X_Q`, so that `Σ_F μ(F) ∏_Q lw F Q = ∏_Q X_Q` (4.25).

  The helper lemmas are in the namespace `RegroupL`, to avoid clashes with the other files.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Basic

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

namespace RegroupL

/-! ## Linearity of `subInt` -/

/-- `subInt` is linear in the density: a finite linear combination of continuous densities. -/
theorem sum_mul_subInt {ι : Type*} (s : Finset ι) (a : ι → ℂ) {ρ : ι → (Fin c → ℝ) → ℂ}
    (hρ : ∀ i ∈ s, Continuous (ρ i)) {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) (G : Partn c) :
    ∑ i ∈ s, a i * subInt G (ρ i) χ = subInt G (fun u => ∑ i ∈ s, a i * ρ i u) χ := by
  unfold subInt
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum s fun i hi => (integrable_subInt G (hρ i hi) hχ).const_mul (a i)]
  congr 1
  funext z
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

/-! ## Blocks of partitions of `Fin c` -/

theorem part_mem_parts (F : Partn c) (a : Fin c) : F.part a ∈ F.parts :=
  F.part_mem.2 (Finset.mem_univ a)

theorem mem_part (F : Partn c) (a : Fin c) : a ∈ F.part a :=
  F.mem_part_self.2 (Finset.mem_univ a)

theorem part_eq_part_of_mem {F : Partn c} {a b : Fin c} (h : a ∈ F.part b) :
    F.part a = F.part b :=
  F.part_eq_of_mem (part_mem_parts F b) h

/-- Two partitions of `Fin c` with the same blocks `part a` are equal. -/
theorem partn_ext_part {F F' : Partn c} (h : ∀ a, F.part a = F'.part a) : F = F' := by
  apply Finpartition.ext
  ext P
  constructor
  · intro hP
    obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hP
    rw [← F.part_eq_of_mem hP ha, h]
    exact part_mem_parts F' a
  · intro hP
    obtain ⟨a, ha⟩ := F'.nonempty_of_mem_parts hP
    rw [← F'.part_eq_of_mem hP ha, ← h]
    exact part_mem_parts F a

/-- If `F` refines `G`, the block of `F` containing `a` lies in the block of `G` containing `a`. -/
theorem part_subset_part {F G : Partn c} (h : F ≤ G) (a : Fin c) : F.part a ⊆ G.part a := by
  obtain ⟨Q, hQ, hsub⟩ := h (part_mem_parts F a)
  rwa [G.part_eq_of_mem hQ (hsub (mem_part F a))]

/-- If `F` refines `G`, the block of `F` containing an element of a block `Q` of `G` lies in
`Q`. -/
theorem part_subset_of_mem {F G : Partn c} (h : F ≤ G) {Q : Finset (Fin c)} (hQ : Q ∈ G.parts)
    {a : Fin c} (ha : a ∈ Q) : F.part a ⊆ Q := by
  have := part_subset_part h a
  rwa [G.part_eq_of_mem hQ ha] at this

/-- The partition of `Fin c` whose block containing `a` is `B a`. -/
def ofBlocks (B : Fin c → Finset (Fin c)) (h1 : ∀ a, a ∈ B a)
    (h2 : ∀ a b, a ∈ B b → B a = B b) : Partn c :=
  Finpartition.ofExistsUnique (Finset.univ.image B) (fun _ _ => Finset.subset_univ _)
    (fun a _ => ⟨B a, ⟨Finset.mem_image_of_mem B (Finset.mem_univ a), h1 a⟩, fun t ht => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ht.1
      exact (h2 a b ht.2).symm⟩)
    (fun h => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      have := h1 a
      rw [ha] at this
      exact Finset.notMem_empty a this)

theorem parts_ofBlocks (B : Fin c → Finset (Fin c)) (h1 : ∀ a, a ∈ B a)
    (h2 : ∀ a b, a ∈ B b → B a = B b) : (ofBlocks B h1 h2).parts = Finset.univ.image B :=
  rfl

theorem part_ofBlocks (B : Fin c → Finset (Fin c)) (h1 : ∀ a, a ∈ B a)
    (h2 : ∀ a b, a ∈ B b → B a = B b) (a : Fin c) : (ofBlocks B h1 h2).part a = B a :=
  (ofBlocks B h1 h2).part_eq_of_mem
    (by rw [parts_ofBlocks]; exact Finset.mem_image_of_mem B (Finset.mem_univ a)) (h1 a)

/-! ## The blocks of `F` inside a block of `G` -/

theorem mem_pairings {F G : Partn c} : G ∈ pairings F ↔ Pairing F G := by
  unfold pairings
  simp

theorem mem_pairedBy {F G : Partn c} : F ∈ pairedBy G ↔ Pairing F G := by
  unfold pairedBy
  simp

/-- In a block `Q` of `G`, every block of `F` is `A = F.part (min Q)` or `Q \ A`. -/
theorem part_eq_or {F G : Partn c} (hFG : Pairing F G) {Q : Finset (Fin c)} (hQ : Q ∈ G.parts)
    {a : Fin c} (ha : a ∈ Q) :
    F.part a = F.part (Q.min' ⟨a, ha⟩) ∨ F.part a = Q \ F.part (Q.min' ⟨a, ha⟩) := by
  set m := Q.min' ⟨a, ha⟩
  have hm : m ∈ Q := Finset.min'_mem _ _
  have hsub : ∀ x ∈ Q, F.part x ⊆ Q := fun x hx => part_subset_of_mem hFG.1 hQ hx
  by_cases hAB : F.part a = F.part m
  · exact Or.inl hAB
  right
  have hpair : F.parts.filter (· ⊆ Q) = {F.part a, F.part m} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro X hX
      rw [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.2 ⟨part_mem_parts F a, hsub a ha⟩
      · exact Finset.mem_filter.2 ⟨part_mem_parts F m, hsub m hm⟩
    · rw [Finset.card_pair_eq_two_iff.2 hAB]
      exact hFG.2 Q hQ
  apply Finset.Subset.antisymm
  · intro x hx
    refine Finset.mem_sdiff.2 ⟨hsub a ha hx, fun hxm => hAB ?_⟩
    exact (part_eq_part_of_mem hx).symm.trans (part_eq_part_of_mem hxm)
  · intro x hx
    obtain ⟨hxQ, hxm⟩ := Finset.mem_sdiff.1 hx
    have hxF : F.part x ∈ F.parts.filter (· ⊆ Q) :=
      Finset.mem_filter.2 ⟨part_mem_parts F x, hsub x hxQ⟩
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hxF with h | h
    · rw [← h]
      exact mem_part F x
    · have h1 := mem_part F x
      rw [h] at h1
      exact absurd h1 hxm

theorem mem_parts_iff_eq {F : Partn c} {Q : Finset (Fin c)} (hne : Q.Nonempty) :
    Q ∈ F.parts ↔ F.part (Q.min' hne) = Q := by
  constructor
  · intro h
    exact F.part_eq_of_mem h (Finset.min'_mem _ _)
  · intro h
    rw [← h]
    exact part_mem_parts F _

/-- The blocks of `F` inside `Q` when `F.part (min Q) = Q`. -/
theorem filter_subset_eq_single {F G : Partn c} (hFG : Pairing F G) {Q : Finset (Fin c)}
    (hQ : Q ∈ G.parts) (hne : Q.Nonempty) (hA : F.part (Q.min' hne) = Q) :
    F.parts.filter (· ⊆ Q) = {Q} := by
  ext X
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hX, hXQ⟩
    obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hX
    rw [← F.part_eq_of_mem hX ha]
    rcases part_eq_or hFG hQ (hXQ ha) with h | h
    · rw [h]
      exact hA
    · exfalso
      have h1 := mem_part F a
      rw [h, hA, Finset.sdiff_self] at h1
      exact Finset.notMem_empty a h1
  · rintro rfl
    exact ⟨(mem_parts_iff_eq hne).2 hA, subset_rfl⟩

/-- The blocks of `F` inside `Q` when `A = F.part (min Q) ≠ Q`: `A` and `Q \ A`. -/
theorem filter_subset_eq_pair {F G : Partn c} (hFG : Pairing F G) {Q : Finset (Fin c)}
    (hQ : Q ∈ G.parts) (hne : Q.Nonempty) (hA : F.part (Q.min' hne) ≠ Q) :
    F.parts.filter (· ⊆ Q) = {F.part (Q.min' hne), Q \ F.part (Q.min' hne)} := by
  have hm : Q.min' hne ∈ Q := Finset.min'_mem _ _
  have hAQ : F.part (Q.min' hne) ⊆ Q := part_subset_of_mem hFG.1 hQ hm
  ext X
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hX, hXQ⟩
    obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hX
    rw [← F.part_eq_of_mem hX ha]
    exact part_eq_or hFG hQ (hXQ ha)
  · rintro (rfl | rfl)
    · exact ⟨part_mem_parts F _, hAQ⟩
    · refine ⟨?_, Finset.sdiff_subset⟩
      obtain ⟨a, ha⟩ : (Q \ F.part (Q.min' hne)).Nonempty := by
        rw [Finset.sdiff_nonempty]
        exact fun h => hA (Finset.Subset.antisymm hAQ h)
      obtain ⟨haQ, haA⟩ := Finset.mem_sdiff.1 ha
      rcases part_eq_or hFG hQ haQ with h | h
      · exfalso
        have h1 := mem_part F a
        rw [h] at h1
        exact haA h1
      · rw [← h]
        exact part_mem_parts F a

/-- `μ(F) = ∏_{Q ∈ G} ∏_{P ∈ F, P ⊆ Q} μ(|P|)` when `F` refines `G`. -/
theorem muPart_eq_prod {F G : Partn c} (h : F ≤ G) :
    muPart F = ∏ Q ∈ G.parts, ∏ P ∈ F.parts.filter (· ⊆ Q), mu1 P.card := by
  have hU : F.parts = G.parts.biUnion fun Q => F.parts.filter (· ⊆ Q) := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hP
      obtain ⟨Q, hQ, hPQ⟩ := h hP
      exact ⟨Q, hQ, hP, hPQ⟩
    · rintro ⟨Q, -, hP, -⟩
      exact hP
  rw [← Finset.prod_biUnion]
  · rw [← hU]
    rfl
  · intro Q hQ Q' hQ' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP hP'
    rw [Finset.mem_filter] at hP hP'
    obtain ⟨a, ha⟩ := F.nonempty_of_mem_parts hP.1
    exact hne (G.eq_of_mem_parts hQ hQ' (hP.2 ha) (hP'.2 ha))

/-! ## The factorisation (4.25) -/

/-- The term of `A` in `X_Q`. -/
def xterm (Q A : Finset (Fin c)) (u : Fin c → ℝ) : ℝ :=
  ((mu1 A.card * mu1 (Q \ A).card : ℤ) : ℝ) *
    (if A = Q then 1 else (|bsum A u| + |bsum (Q \ A) u|) / 2)

/-- The sets `A` in `X_Q`: the subsets of `Q` that contain `min Q`. -/
def adm (Q : Finset (Fin c)) : Finset (Finset (Fin c)) := by
  classical exact Q.powerset.filter (fun A => ∃ h : Q.Nonempty, Q.min' h ∈ A)

theorem Xloc_eq (Q : Finset (Fin c)) (u : Fin c → ℝ) :
    Xloc Q u = ∑ A ∈ adm Q, xterm Q A u :=
  rfl

/-- One block `Q` of `G`: the factor of `Q` in `μ(F) ∏_Q lw F Q` is the term of
`A = F.part (min Q)` in `X_Q`. -/
theorem block_factor {F G : Partn c} (hFG : Pairing F G) {Q : Finset (Fin c)}
    (hQ : Q ∈ G.parts) (hne : Q.Nonempty) (u : Fin c → ℝ) :
    (∏ P ∈ F.parts.filter (· ⊆ Q), (mu1 P.card : ℝ)) * lw F Q u =
      xterm Q (F.part (Q.min' hne)) u := by
  unfold xterm lw
  by_cases hA : F.part (Q.min' hne) = Q
  · rw [filter_subset_eq_single hFG hQ hne hA, Finset.prod_singleton,
      ite_eq_left ((mem_parts_iff_eq hne).2 hA), hA]
    simp [mu1]
  · have hQF : Q ∉ F.parts := fun h => hA ((mem_parts_iff_eq hne).1 h)
    have hne' : F.part (Q.min' hne) ≠ Q \ F.part (Q.min' hne) := by
      intro h
      have h1 := mem_part F (Q.min' hne)
      have h2 := h1
      rw [h] at h2
      exact (Finset.mem_sdiff.1 h2).2 h1
    rw [filter_subset_eq_pair hFG hQ hne hA, Finset.prod_pair hne', ite_eq_right hQF,
      ite_eq_right hA, Finset.sum_pair hne']
    push_cast
    ring

/-- The block of `G` containing `a`, as an element of `G.parts`. -/
def gblk (G : Partn c) (a : Fin c) : G.parts :=
  ⟨G.part a, part_mem_parts G a⟩

theorem gblk_eq {G : Partn c} {Q : G.parts} {a : Fin c} (ha : a ∈ Q.1) : gblk G a = Q :=
  Subtype.ext (G.part_eq_of_mem Q.2 ha)

/-- The block containing `a` of the partition `pairF G x`, where `x Q` is the block containing
`min Q`, for every block `Q` of `G`. -/
def pblk (G : Partn c) (x : G.parts → Finset (Fin c)) (a : Fin c) : Finset (Fin c) :=
  if a ∈ x (gblk G a) then x (gblk G a) ∩ G.part a else G.part a \ x (gblk G a)

theorem mem_pblk_self (G : Partn c) (x : G.parts → Finset (Fin c)) (a : Fin c) :
    a ∈ pblk G x a := by
  unfold pblk
  split_ifs with h
  · exact Finset.mem_inter.2 ⟨h, mem_part G a⟩
  · exact Finset.mem_sdiff.2 ⟨mem_part G a, h⟩

theorem pblk_subset (G : Partn c) (x : G.parts → Finset (Fin c)) (a : Fin c) :
    pblk G x a ⊆ G.part a := by
  unfold pblk
  split_ifs
  · exact Finset.inter_subset_right
  · exact Finset.sdiff_subset

theorem pblk_eq_of_mem {G : Partn c} {x : G.parts → Finset (Fin c)} {a b : Fin c}
    (h : a ∈ pblk G x b) : pblk G x a = pblk G x b := by
  have hG : G.part a = G.part b := part_eq_part_of_mem (pblk_subset G x b h)
  have hg : gblk G a = gblk G b := Subtype.ext hG
  unfold pblk at h ⊢
  rw [hg, hG]
  by_cases hb : b ∈ x (gblk G b)
  · rw [ite_eq_left hb] at h ⊢
    rw [ite_eq_left (Finset.mem_inter.1 h).1]
  · rw [ite_eq_right hb] at h ⊢
    rw [ite_eq_right (Finset.mem_sdiff.1 h).2]

/-- The partition `F` paired by `G` with the given blocks `x Q ∋ min Q`. -/
def pairF (G : Partn c) (x : G.parts → Finset (Fin c)) : Partn c :=
  ofBlocks (pblk G x) (mem_pblk_self G x) fun _ _ h => pblk_eq_of_mem h

theorem part_pairF (G : Partn c) (x : G.parts → Finset (Fin c)) (a : Fin c) :
    (pairF G x).part a = pblk G x a :=
  part_ofBlocks _ _ _ a

/-- The block of `F` containing `min Q`, for every block `Q` of `G`. -/
def selF (G F : Partn c) (Q : G.parts) : Finset (Fin c) :=
  F.part (Q.1.min' (G.nonempty_of_mem_parts Q.2))

theorem selF_gblk (G F : Partn c) (a : Fin c) :
    selF G F (gblk G a) = F.part ((G.part a).min' ⟨a, mem_part G a⟩) :=
  rfl

theorem selF_mem_adm {F G : Partn c} (h : F ≤ G) (Q : G.parts) : selF G F Q ∈ adm Q.1 := by
  have hm : Q.1.min' (G.nonempty_of_mem_parts Q.2) ∈ Q.1 := Finset.min'_mem _ _
  unfold adm selF
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨part_subset_of_mem h Q.2 hm, G.nonempty_of_mem_parts Q.2, mem_part F _⟩

theorem pairF_mem_pairedBy (G : Partn c) (x : G.parts → Finset (Fin c)) :
    pairF G x ∈ pairedBy G := by
  rw [mem_pairedBy]
  refine ⟨fun P hP => ?_, fun Q hQ => ?_⟩
  · rw [pairF, parts_ofBlocks, Finset.mem_image] at hP
    obtain ⟨a, -, rfl⟩ := hP
    exact ⟨G.part a, part_mem_parts G a, pblk_subset G x a⟩
  · refine (Finset.card_le_card (s := (pairF G x).parts.filter (· ⊆ Q))
      (t := {x ⟨Q, hQ⟩ ∩ Q, Q \ x ⟨Q, hQ⟩}) ?_).trans Finset.card_le_two
    intro P hP
    rw [Finset.mem_filter, pairF, parts_ofBlocks, Finset.mem_image] at hP
    obtain ⟨⟨a, -, rfl⟩, hPQ⟩ := hP
    have haQ : a ∈ Q := hPQ (mem_pblk_self G x a)
    have hg : gblk G a = ⟨Q, hQ⟩ := gblk_eq haQ
    have hG : G.part a = Q := G.part_eq_of_mem hQ haQ
    unfold pblk
    rw [hg, hG]
    split_ifs
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem pairF_selF {F G : Partn c} (hFG : Pairing F G) : pairF G (selF G F) = F := by
  refine partn_ext_part fun a => ?_
  have hQ := part_mem_parts G a
  have ha := mem_part G a
  have hAQ : F.part ((G.part a).min' ⟨a, ha⟩) ⊆ G.part a :=
    part_subset_of_mem hFG.1 hQ (Finset.min'_mem _ _)
  rw [part_pairF]
  unfold pblk
  rw [selF_gblk]
  by_cases h : a ∈ F.part ((G.part a).min' ⟨a, ha⟩)
  · rw [ite_eq_left h, Finset.inter_eq_left.2 hAQ]
    exact (part_eq_part_of_mem h).symm
  · rw [ite_eq_right h]
    rcases part_eq_or hFG hQ ha with h' | h'
    · exact absurd (h' ▸ mem_part F a) h
    · exact h'.symm

theorem selF_pairF (G : Partn c) {x : G.parts → Finset (Fin c)}
    (hx : x ∈ Fintype.piFinset fun Q : G.parts => adm Q.1) : selF G (pairF G x) = x := by
  funext Q
  have hm : Q.1.min' (G.nonempty_of_mem_parts Q.2) ∈ Q.1 := Finset.min'_mem _ _
  have hxQ := Fintype.mem_piFinset.1 hx Q
  unfold adm at hxQ
  rw [Finset.mem_filter, Finset.mem_powerset] at hxQ
  obtain ⟨hsub, _, hmx⟩ := hxQ
  unfold selF
  rw [part_pairF]
  unfold pblk
  rw [gblk_eq hm, G.part_eq_of_mem Q.2 hm, ite_eq_left hmx]
  exact Finset.inter_eq_left.2 hsub

/-- **(4.25)**: `Σ_{F paired by G} μ(F) ∏_{Q ∈ G} lw F Q = ∏_{Q ∈ G} X_Q`, for every `u`. -/
theorem sum_pairedBy_eq_prod (G : Partn c) (u : Fin c → ℝ) :
    ∑ F ∈ pairedBy G, (muPart F : ℝ) * pw F G u = ∏ Q ∈ G.parts, Xloc Q u := by
  rw [← Finset.prod_coe_sort G.parts (fun Q => Xloc Q u)]
  simp only [Xloc_eq]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij' (fun F _ => selF G F) (fun x _ => pairF G x)
    (fun F hF => Fintype.mem_piFinset.2 fun Q => selF_mem_adm (mem_pairedBy.1 hF).1 Q)
    (fun x _ => pairF_mem_pairedBy G x) (fun F hF => pairF_selF (mem_pairedBy.1 hF))
    (fun x hx => selF_pairF G hx) (fun F hF => ?_)
  have hFG := mem_pairedBy.1 hF
  rw [muPart_eq_prod hFG.1, pw]
  simp only [Int.cast_prod]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort G.parts]
  exact Finset.prod_congr rfl fun Q _ =>
    block_factor hFG Q.2 (G.nonempty_of_mem_parts Q.2) u

/-! ## Continuity of the weights -/

theorem continuous_lw (F : Partn c) (Q : Finset (Fin c)) : Continuous (lw F Q) := by
  unfold lw bsum
  split_ifs
  · exact continuous_const
  · fun_prop

theorem continuous_pw (F G : Partn c) : Continuous (pw F G) := by
  unfold pw
  exact continuous_finsetProd _ fun Q _ => continuous_lw F Q

end RegroupL

open RegroupL

/-! ## Proposition 4.1 -/

/-- **[RS1, Proposition 4.1]**: the left side regrouped by `G`, with the factorisation (4.25). -/
theorem regroupL {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) :
    ∑ F : Partn c, (muPart F : ℂ) * ∑ G ∈ pairings F, subInt G (fun u => (pw F G u : ℂ)) χ =
      ∑ G : Partn c, subInt G (fun u => ∏ Q ∈ G.parts, (Xloc Q u : ℂ)) χ := by
  have hswap : (∑ F : Partn c, (muPart F : ℂ) *
        ∑ G ∈ pairings F, subInt G (fun u => (pw F G u : ℂ)) χ) =
      ∑ G : Partn c, ∑ F ∈ pairedBy G,
        (muPart F : ℂ) * subInt G (fun u => (pw F G u : ℂ)) χ := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm' fun F G => by rw [mem_pairings, mem_pairedBy]; simp
  rw [hswap]
  refine Finset.sum_congr rfl fun G _ => ?_
  refine (sum_mul_subInt (pairedBy G) (fun F => (muPart F : ℂ))
    (ρ := fun F u => (pw F G u : ℂ))
    (fun F _ => Complex.continuous_ofReal.comp (continuous_pw F G)) hχ G).trans ?_
  congr 1
  funext u
  rw [← Complex.ofReal_prod, ← sum_pairedBy_eq_prod G u, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  push_cast
  rfl

end TwistedCorrelations.Proof.RS41
