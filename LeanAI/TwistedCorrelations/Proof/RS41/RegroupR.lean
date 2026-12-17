/-
  Regrouping the right side of [RS1, Theorem 4.1] according to the partition of
  `{1, …, c}` into the cycles of `σ` (the end of the proof of [RS1, Proposition 4.2]).

  The permutations `σ` with `orb σ = G` are in bijection with the families of orders `θ_Q`
  (`Q ∈ G`) of the blocks that start at `min Q`: `θ_Q i = σ^i (min Q)`, and conversely `σ` is
  `glue G θ`, which maps `θ_Q i` to `θ_Q (i + 1 mod |Q|)`.  Under this bijection
  `sign σ = ∏_Q (-1)^{|Q|-1}` and `ρ_σ = ∏_Q max(0, 1 - V(u ∘ θ_Q))`, so that
  `Σ_{orb σ = G} sign σ ρ_σ = ∏_Q (-1)^{|Q|-1} Y_Q` (`sum_cycClass_rho`).
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Basic

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

open Equiv

/-! ## Signs of fibrewise permutations -/

/-- A permutation of one fibre of a sigma type, extended by the identity, has the same sign. -/
theorem sign_sigmaCongrRight_mulSingle {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (i : ι) (p : Perm (β i)) :
    Perm.sign (Perm.sigmaCongrRightHom β (Pi.mulSingle i p)) = Perm.sign p := by
  symm
  refine Perm.sign_bij (fun x _ => (⟨i, x⟩ : Σ i, β i)) ?_ ?_ ?_
  · intro x _ _
    simp [Perm.sigmaCongrRightHom_apply]
  · intro x₁ x₂ _ _ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨j, y⟩ hy
    by_cases hj : j = i
    · subst hj
      refine ⟨y, ?_, rfl⟩
      intro h
      apply hy
      simp [Perm.sigmaCongrRightHom_apply, h]
    · exact absurd (by simp [Perm.sigmaCongrRightHom_apply, Pi.mulSingle_eq_of_ne hj]) hy

/-- The sign of a permutation of a sigma type that acts fibrewise is the product of the signs
on the fibres. -/
theorem sign_sigmaCongrRight {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (F : ∀ i, Perm (β i)) :
    Perm.sign (Perm.sigmaCongrRight F) = ∏ i, Perm.sign (F i) := by
  have key : ∀ S : Finset ι, Perm.sign (Perm.sigmaCongrRightHom β
      fun i => if i ∈ S then F i else 1) = ∏ i ∈ S, Perm.sign (F i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, ite_false, Finset.prod_empty]
      exact (congrArg Perm.sign (map_one (Perm.sigmaCongrRightHom β))).trans (map_one _)
    | insert a S ha ih =>
      have hF : (fun i => if i ∈ insert a S then F i else 1) =
          (fun i => if i ∈ S then F i else 1) * Pi.mulSingle a (F a) := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      rw [hF, map_mul, map_mul, ih, sign_sigmaCongrRight_mulSingle, Finset.prod_insert ha,
        mul_comm]
  simpa using key Finset.univ

/-! ## Walking along a cycle of a permutation -/

section Walk

variable {α : Type*} {σ : Perm α} {m : α}

/-- If `σ^d` fixes `m` (`d > 0`), every point `σ^n m` is one of the `σ^r m`, `r < d`. -/
theorem exists_pow_lt_of_pow_eq {d : ℕ} (hd : 0 < d) (hm : (σ ^ d) m = m) (n : ℕ) :
    ∃ r < d, (σ ^ n) m = (σ ^ r) m := by
  refine ⟨n % d, Nat.mod_lt n hd, ?_⟩
  conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul, Perm.mul_apply,
    Perm.pow_apply_eq_self_of_apply_eq_self hm]

/-- If `σ^j m = σ^i m` with `i ≤ j`, then `σ^{j-i}` fixes `m`. -/
theorem pow_sub_apply_eq {i j : ℕ} (hij : i ≤ j) (h : (σ ^ j) m = (σ ^ i) m) :
    (σ ^ (j - i)) m = m := by
  apply (σ ^ i).injective
  rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij, h]

/-- One more step along a cycle of length `k`, in terms of `finRotate`. -/
theorem pow_finRotate_apply {k : ℕ} (hk : (σ ^ k) m = m) (i : Fin k) :
    (σ ^ (finRotate k i : ℕ)) m = σ ((σ ^ (i : ℕ)) m) := by
  rw [← Perm.mul_apply, ← pow_succ']
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.pos; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h
    simpa using hk.symm
  · rfl

/-- If `σ` moves `e i` to `e (i + 1 mod k)`, then `σ^n (e 0) = e n` for `n < k`. -/
theorem pow_apply_of_rotate {k : ℕ} {e : Fin k → α} (he : ∀ i, σ (e i) = e (finRotate k i))
    (h0 : 0 < k) (n : ℕ) (hn : n < k) : (σ ^ n) (e ⟨0, h0⟩) = e ⟨n, hn⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega), he]
    congr 1
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact finRotate_of_lt (by omega)

variable [Fintype α] [DecidableEq α] {Q : Finset α}

/-- On the cycle `Q` of `σ` through `m`, the points `σ^i m`, `i < |Q|`, are distinct. -/
theorem pow_inj_of_cycle (hQ : ∀ y, y ∈ Q ↔ σ.SameCycle m y) {i j : ℕ} (hi : i < Q.card)
    (hj : j < Q.card) (h : (σ ^ i) m = (σ ^ j) m) : i = j := by
  suffices H : ∀ i j, i < j → j < Q.card → (σ ^ i) m = (σ ^ j) m → False by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (H i j hlt hj h).elim
    · exact heq
    · exact (H j i hgt hi h.symm).elim
  intro i j hij hj h
  have hd := pow_sub_apply_eq hij.le h.symm
  have hsub : Q ⊆ (Finset.range (j - i)).image fun r => (σ ^ r) m := by
    intro y hy
    obtain ⟨n, rfl⟩ := ((hQ y).1 hy).exists_nat_pow_eq
    obtain ⟨r, hr, hr'⟩ := exists_pow_lt_of_pow_eq (by omega) hd n
    exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, hr'.symm⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_range] at this
  omega

/-- The points `σ^i m`, `i < |Q|`, exhaust the cycle `Q` of `σ` through `m`. -/
theorem image_pow_eq_of_cycle (hQ : ∀ y, y ∈ Q ↔ σ.SameCycle m y) :
    (Finset.range Q.card).image (fun r => (σ ^ r) m) = Q := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hQ _).2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    exact pow_inj_of_cycle hQ (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h

/-- `σ^{|Q|}` fixes `m`, for the cycle `Q` of `σ` through `m`. -/
theorem pow_card_apply_of_cycle (hQ : ∀ y, y ∈ Q ↔ σ.SameCycle m y) : (σ ^ Q.card) m = m := by
  have hmem : (σ ^ Q.card) m ∈ (Finset.range Q.card).image (fun r => (σ ^ r) m) := by
    rw [image_pow_eq_of_cycle hQ]
    exact (hQ _).2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
  obtain ⟨j, hj, hj'⟩ := Finset.mem_image.1 hmem
  rw [Finset.mem_range] at hj
  have h1 := pow_sub_apply_eq hj.le hj'.symm
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa using h1
  · exfalso
    have := pow_inj_of_cycle hQ (i := Q.card - j) (j := 0) (by omega) (by omega)
      (by rw [h1, pow_zero, Perm.one_apply])
    omega

end Walk

/-! ## The partition `orb σ` into the cycles of `σ` -/

/-- The block of `orb σ` through `a` is the cycle of `σ` through `a`. -/
theorem mem_part_orb {σ : Perm (Fin c)} {a b : Fin c} :
    b ∈ (orb σ).part a ↔ σ.SameCycle a b := by
  classical
  unfold orb
  exact Finpartition.mem_part_ofSetoid_iff_rel

theorem mem_cycClass {G : Partn c} {σ : Perm (Fin c)} : σ ∈ cycClass G ↔ orb σ = G := by
  unfold cycClass
  simp

/-- A partition of `{1, …, c}` is determined by the blocks through the points. -/
theorem partn_ext_part {P P' : Partn c} (h : ∀ a, P.part a = P'.part a) : P = P' := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts ht
    rw [← P.part_eq_of_mem ht ha, h]
    exact P'.part_mem.2 (Finset.mem_univ a)
  · intro ht
    obtain ⟨a, ha⟩ := P'.nonempty_of_mem_parts ht
    rw [← P'.part_eq_of_mem ht ha, ← h]
    exact P.part_mem.2 (Finset.mem_univ a)

/-- `orb σ = G` iff the blocks of `G` are the cycles of `σ`. -/
theorem orb_eq_iff {σ : Perm (Fin c)} {G : Partn c} :
    orb σ = G ↔ ∀ a b, σ.SameCycle a b ↔ b ∈ G.part a := by
  constructor
  · rintro rfl a b
    exact mem_part_orb.symm
  · intro h
    refine partn_ext_part fun a => ?_
    ext b
    rw [mem_part_orb, h]

/-! ## Gluing orders of the blocks into a permutation -/

variable {G : Partn c}

/-- The elements of `{1, …, c}`, listed block by block. -/
def blockEquiv (G : Partn c) : (Σ Q : G.parts, Q.1) ≃ Fin c :=
  G.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)

/-- The elements of `{1, …, c}`, listed block by block, each block `Q` in the order `θ_Q`. -/
def ordEquiv (G : Partn c) (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) :
    (Σ Q : G.parts, Fin Q.1.card) ≃ Fin c :=
  (Equiv.sigmaCongrRight θ).trans (blockEquiv G)

theorem ordEquiv_apply (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (Q : G.parts)
    (i : Fin Q.1.card) : ordEquiv G θ ⟨Q, i⟩ = (θ Q i : Fin c) := rfl

/-- The permutation whose cycles are the blocks `Q` of `G`, each traversed in the order `θ_Q`:
it maps `θ_Q i` to `θ_Q (i + 1 mod |Q|)`. -/
def glue (G : Partn c) (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) : Perm (Fin c) :=
  (ordEquiv G θ).permCongr (Perm.sigmaCongrRight fun Q => finRotate Q.1.card)

theorem glue_apply (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (Q : G.parts) (i : Fin Q.1.card) :
    glue G θ (θ Q i) = θ Q (finRotate _ i) := by
  show glue G θ (ordEquiv G θ ⟨Q, i⟩) = ordEquiv G θ ⟨Q, finRotate _ i⟩
  rw [glue, permCongr_apply, symm_apply_apply]
  rfl

/-- The sign of `glue G θ` is `∏_Q (-1)^{|Q|-1}`. -/
theorem sign_glue (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) :
    Perm.sign (glue G θ) = ∏ Q ∈ G.parts, (-1) ^ (Q.card - 1) := by
  rw [glue, Perm.sign_permCongr, sign_sigmaCongrRight, ← Finset.prod_coe_sort G.parts]
  simp [sign_finRotate]

theorem part_ordEquiv (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (Q : G.parts)
    (i : Fin Q.1.card) : G.part (θ Q i : Fin c) = Q.1 :=
  G.part_eq_of_mem Q.2 (θ Q i).2

theorem exists_ordEquiv (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (x : Fin c) :
    ∃ (Q : G.parts) (i : Fin Q.1.card), (θ Q i : Fin c) = x := by
  obtain ⟨⟨Q, i⟩, h⟩ := (ordEquiv G θ).surjective x
  exact ⟨Q, i, h⟩

theorem glue_pow_apply (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (Q : G.parts)
    (h0 : 0 < Q.1.card) (n : ℕ) (hn : n < Q.1.card) :
    (glue G θ ^ n) (θ Q ⟨0, h0⟩) = θ Q ⟨n, hn⟩ :=
  pow_apply_of_rotate (e := fun i => (θ Q i : Fin c)) (fun i => glue_apply θ Q i) h0 n hn

theorem part_glue_pow (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (n : ℕ) (x : Fin c) :
    G.part ((glue G θ ^ n) x) = G.part x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    obtain ⟨Q, i, hx⟩ := exists_ordEquiv θ ((glue G θ ^ n) x)
    rw [← hx, glue_apply, part_ordEquiv, ← ih, ← hx, part_ordEquiv]

/-- The cycles of `glue G θ` are the blocks of `G`. -/
theorem orb_glue (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) : orb (glue G θ) = G := by
  rw [orb_eq_iff]
  intro a b
  obtain ⟨Q, i, rfl⟩ := exists_ordEquiv θ a
  rw [part_ordEquiv]
  have h0 : 0 < Q.1.card := i.pos
  have hcyc : ∀ j : Fin Q.1.card, (glue G θ).SameCycle (θ Q ⟨0, h0⟩) (θ Q j) := by
    intro j
    rw [← glue_pow_apply θ Q h0 j j.2]
    exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have := G.mem_part (Finset.mem_univ ((glue G θ ^ n) (θ Q i)))
    rwa [part_glue_pow, part_ordEquiv] at this
  · intro hb
    obtain ⟨j, hj⟩ := (θ Q).surjective ⟨b, hb⟩
    have hb' : b = (θ Q j : Fin c) := by rw [hj]
    rw [hb']
    exact (hcyc i).symm.trans (hcyc j)

/-- `walkRange f K` only depends on `f 1, …, f (K+1)`. -/
theorem walkRange_congr {f g : ℕ → ℝ} {K : ℕ} (h : ∀ j, 1 ≤ j → j ≤ K + 1 → f j = g j) :
    walkRange f K = walkRange g K := by
  unfold walkRange
  have h' : ∀ i ∈ Finset.range (K + 1), f (i + 1) = g (i + 1) := fun i hi =>
    h _ (by omega) (by simp at hi; omega)
  rw [Finset.sup'_congr _ rfl h', Finset.inf'_congr _ rfl h']

/-- The walk along the cycle started at `e 0`, in terms of the order `e` of the cycle. -/
theorem pathSum_eq_psum {σ : Perm (Fin c)} {u : Fin c → ℝ} {k : ℕ} {e : Fin k → Fin c}
    (h0 : 0 < k) (he : ∀ n (hn : n < k), (σ ^ n) (e ⟨0, h0⟩) = e ⟨n, hn⟩) {j : ℕ} (hj : j ≤ k) :
    pathSum σ u (e ⟨0, h0⟩) j = psum (fun i => u (e i)) j := by
  unfold pathSum psum
  have hmap : (Finset.univ.filter fun i : Fin k => (i : ℕ) < j).map Fin.valEmbedding =
      Finset.range j := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hn
      exact ⟨⟨n, by omega⟩, hn, rfl⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.valEmbedding_apply, he i i.2]

/-- The factor of a block of `glue G θ`, for an order `θ_Q` starting at `min Q`. -/
theorem cycW_glue (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (Q : G.parts)
    (hθ : θ Q ∈ ordsMin Q.1) (u : Fin c → ℝ) :
    cycW (glue G θ) Q.1 u = max 0 (1 - Vord fun i => u (θ Q i)) := by
  unfold ordsMin at hθ
  obtain ⟨hne, h0, hmin⟩ := (Finset.mem_filter.1 hθ).2
  rw [cycW, dite_eq_left_of_eq_true (eq_true hne), ← hmin, Vord]
  congr 2
  apply walkRange_congr
  intro j _ hj2
  exact pathSum_eq_psum (e := fun i => (θ Q i : Fin c)) h0 (glue_pow_apply θ Q h0) (by omega)

theorem rho_glue (θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1) (hθ : ∀ Q, θ Q ∈ ordsMin Q.1)
    (u : Fin c → ℝ) :
    rho (glue G θ) u = ∏ Q : G.parts, max 0 (1 - Vord fun i => u (θ Q i)) := by
  rw [rho, orb_glue, ← Finset.prod_coe_sort G.parts]
  exact Finset.prod_congr rfl fun Q _ => cycW_glue θ Q (hθ Q) u

/-- `glue G` is injective on the families of orders starting at the smallest elements. -/
theorem glue_injOn :
    Set.InjOn (glue G) (Fintype.piFinset fun Q : G.parts => ordsMin Q.1 : Set _) := by
  intro θ hθ θ' hθ' h
  rw [Finset.mem_coe, Fintype.mem_piFinset] at hθ hθ'
  funext Q
  ext i
  have hm := hθ Q
  have hm' := hθ' Q
  unfold ordsMin at hm hm'
  obtain ⟨hne, h0, hmin⟩ := (Finset.mem_filter.1 hm).2
  obtain ⟨_, _, hmin'⟩ := (Finset.mem_filter.1 hm').2
  have e1 : (θ Q i : Fin c) = (glue G θ ^ (i : ℕ)) (θ Q ⟨0, h0⟩) :=
    (glue_pow_apply θ Q h0 i i.2).symm
  have e2 : (θ' Q i : Fin c) = (glue G θ' ^ (i : ℕ)) (θ' Q ⟨0, h0⟩) :=
    (glue_pow_apply θ' Q h0 i i.2).symm
  rw [e1, e2, h, hmin, hmin']

/-! ## Every permutation with cycles `G` is glued from orders of the blocks -/

/-- The order `i ↦ σ^i m` of the cycle `Q` of `σ` through `m`. -/
def cycOrd (σ : Perm (Fin c)) (Q : Finset (Fin c)) (m : Fin c)
    (hQ : ∀ y, y ∈ Q ↔ σ.SameCycle m y) : Fin Q.card ≃ Q :=
  Equiv.ofBijective
    (fun i => ⟨(σ ^ (i : ℕ)) m, (hQ _).2 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j h => Fin.ext (pow_inj_of_cycle hQ i.2 j.2 (congrArg Subtype.val h)), ?_⟩
      simp)

theorem cycOrd_apply (σ : Perm (Fin c)) (Q : Finset (Fin c)) (m : Fin c)
    (hQ : ∀ y, y ∈ Q ↔ σ.SameCycle m y) (i : Fin Q.card) :
    (cycOrd σ Q m hQ i : Fin c) = (σ ^ (i : ℕ)) m := rfl

/-- Every permutation whose cycles are the blocks of `G` is `glue G θ` for a family of orders
`θ_Q` starting at `min Q`: `θ_Q i = σ^i (min Q)`. -/
theorem exists_glue_eq {σ : Perm (Fin c)} (hσ : orb σ = G) :
    ∃ θ ∈ Fintype.piFinset (fun Q : G.parts => ordsMin Q.1), glue G θ = σ := by
  have hQ : ∀ Q : G.parts, ∀ y,
      y ∈ Q.1 ↔ σ.SameCycle (Q.1.min' (G.nonempty_of_mem_parts Q.2)) y := by
    intro Q y
    rw [← mem_part_orb, hσ, G.part_eq_of_mem Q.2 (Finset.min'_mem _ _)]
  let θ : ∀ Q : G.parts, Fin Q.1.card ≃ Q.1 := fun Q => cycOrd σ Q.1 _ (hQ Q)
  refine ⟨θ, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro Q
    unfold ordsMin
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, G.nonempty_of_mem_parts Q.2,
      Finset.card_pos.2 (G.nonempty_of_mem_parts Q.2), ?_⟩
    show (σ ^ 0) _ = _
    simp
  · refine Equiv.ext fun x => ?_
    obtain ⟨Q, i, rfl⟩ := exists_ordEquiv θ x
    rw [glue_apply]
    exact pow_finRotate_apply (pow_card_apply_of_cycle (hQ Q)) i

/-! ## The signed sum over the permutations with cycles `G` -/

/-- **Step b**: the signed sum of the densities `ρ_σ` over the permutations `σ` whose cycles
are the blocks of `G` is `∏_{Q ∈ G} (-1)^{|Q|-1} Y_Q`. -/
theorem sum_cycClass_rho (G : Partn c) (u : Fin c → ℝ) :
    ∑ σ ∈ cycClass G, ((Perm.sign σ : ℤ) : ℝ) * rho σ u = ∏ Q ∈ G.parts, Yloc Q u := by
  symm
  calc ∏ Q ∈ G.parts, Yloc Q u
      = ∏ Q : G.parts, ∑ θ ∈ ordsMin Q.1,
          (-1 : ℝ) ^ (Q.1.card - 1) * max 0 (1 - Vord fun i => u (θ i)) := by
        rw [← Finset.prod_coe_sort G.parts]
        refine Finset.prod_congr rfl fun Q _ => ?_
        rw [Yloc, Finset.mul_sum]
    _ = ∑ θ ∈ Fintype.piFinset (fun Q : G.parts => ordsMin Q.1), ∏ Q : G.parts,
          (-1 : ℝ) ^ (Q.1.card - 1) * max 0 (1 - Vord fun i => u (θ Q i)) :=
        Finset.prod_univ_sum _ _
    _ = ∑ σ ∈ cycClass G, ((Perm.sign σ : ℤ) : ℝ) * rho σ u := by
        refine Finset.sum_nbij (glue G) ?_ glue_injOn ?_ ?_
        · intro θ _
          rw [mem_cycClass]
          exact orb_glue θ
        · intro σ hσ
          obtain ⟨θ, hθ, rfl⟩ := exists_glue_eq (mem_cycClass.1 hσ)
          exact ⟨θ, hθ, rfl⟩
        · intro θ hθ
          rw [Fintype.mem_piFinset] at hθ
          rw [rho_glue θ hθ, sign_glue, Finset.prod_mul_distrib, ← Finset.prod_coe_sort G.parts]
          push_cast
          rfl

/-! ## Regrouping the integrals -/

/-- The density `ρ_σ` is continuous. -/
theorem continuous_rho (σ : Perm (Fin c)) : Continuous (rho σ) := by
  unfold rho
  refine continuous_finsetProd _ fun Q _ => ?_
  unfold cycW
  split_ifs with h
  · refine continuous_const.max (continuous_const.sub ?_)
    unfold walkRange pathSum
    fun_prop
  · exact continuous_const

/-- **[RS1, Proposition 4.2]**, last step: the right side regrouped by the cycles of `σ`. -/
theorem regroupR {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) :
    ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        subInt (orb σ) (fun u => (rho σ u : ℂ)) χ =
      ∑ G : Partn c, subInt G (fun u => ∏ Q ∈ G.parts, (Yloc Q u : ℂ)) χ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ orb]
  refine Finset.sum_congr rfl fun G _ => ?_
  have hcls : (Finset.univ.filter fun σ : Perm (Fin c) => orb σ = G) = cycClass G := by
    ext σ
    simp [mem_cycClass]
  rw [hcls]
  calc ∑ σ ∈ cycClass G, ((Perm.sign σ : ℤ) : ℂ) * subInt (orb σ) (fun u => (rho σ u : ℂ)) χ
      = ∑ σ ∈ cycClass G, ∫ z : Free G → ℝ,
          ((Perm.sign σ : ℤ) : ℂ) * ((rho σ (embG G z) : ℂ) * χ (embG G z)) := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [mem_cycClass.1 hσ, subInt, integral_const_mul]
    _ = ∫ z : Free G → ℝ, ∑ σ ∈ cycClass G,
          ((Perm.sign σ : ℤ) : ℂ) * ((rho σ (embG G z) : ℂ) * χ (embG G z)) := by
        rw [integral_finsetSum]
        intro σ _
        exact (integrable_subInt G (Complex.continuous_ofReal.comp (continuous_rho σ)) hχ).const_mul _
    _ = subInt G (fun u => ∏ Q ∈ G.parts, (Yloc Q u : ℂ)) χ := by
        unfold subInt
        congr 1
        funext z
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        have hc := congrArg (fun x : ℝ => (x : ℂ)) (sum_cycClass_rho G (embG G z))
        push_cast at hc
        rw [hc]

end TwistedCorrelations.Proof.RS41
