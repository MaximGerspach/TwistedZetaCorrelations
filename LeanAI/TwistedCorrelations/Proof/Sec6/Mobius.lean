/-
  Section 6 of the paper: Möbius inversion over set partitions [21april.1].

  For a tuple `w : Fin n → ZeroIndex` let `F ≤ ker w` mean that `w` is constant on the blocks
  of `F`.  Then `C_F = Σ'_{F ≤ ker w} term w` and the theorem follows from
  `Σ_{F ≤ ker w} μ(F) = [w injective]`.  This identity is proved with permutations:
  `μ(F) = Σ_{σ : cycles of σ = blocks of F} sign σ`, so that
  `Σ_{F ≤ ker w} μ(F) = Σ_{σ : w ∘ σ = w} sign σ`; if `w a = w b` with `a ≠ b`, then
  `σ ↦ (a b) σ` is a sign-reversing involution of `{σ : w ∘ σ = w}`, and if `w` is injective
  only `σ = 1` is left.
-/
import LeanAI.TwistedCorrelations.Proof.Sec6.Basic
import LeanAI.TwistedCorrelations.Proof.RS41.RegroupR

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Mobius

open Equiv

/-! ## Counting the cyclic orders of a block -/

/-- There are `(|α| - 1)!` bijections `α ≃ β` with a prescribed value at a given point. -/
theorem card_equiv_apply_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (a : α) (b : β) (h : Fintype.card α = Fintype.card β) :
    Fintype.card {θ : α ≃ β // θ a = b} = (Fintype.card α - 1).factorial := by
  have e1 : {θ : α ≃ β // θ a = b} ≃ {e : Option {x // x ≠ a} ≃ β // e none = b} :=
    Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.optionSubtypeNe a).symm (Equiv.refl β))
      (fun θ => by simp [Equiv.equivCongr])
  have hc : Fintype.card {x // x ≠ a} = Fintype.card {y // y ≠ b} := by
    simp [Fintype.card_subtype_compl, h]
  rw [Fintype.card_congr (e1.trans (Equiv.optionSubtype b)),
    Fintype.card_equiv (Fintype.equivOfCardEq hc)]
  simp [Fintype.card_subtype_compl]

/-- `|ordsMin Q| = (|Q| - 1)!`: the orders of `Q` starting at `min Q`. -/
theorem card_ordsMin {c : ℕ} {Q : Finset (Fin c)} (hQ : Q.Nonempty) :
    (RS41.ordsMin Q).card = (Q.card - 1).factorial := by
  have h0 : 0 < Q.card := Finset.card_pos.2 hQ
  have hset : RS41.ordsMin Q = Finset.univ.filter
      (fun θ : Fin Q.card ≃ Q => θ ⟨0, h0⟩ = ⟨Q.min' hQ, Q.min'_mem hQ⟩) := by
    unfold RS41.ordsMin
    ext θ
    simp [Subtype.ext_iff, hQ, h0]
  rw [hset, ← Fintype.card_subtype, card_equiv_apply_eq _ _ (by simp), Fintype.card_fin]

theorem rho_zero {c : ℕ} (σ : Perm (Fin c)) : RS41.rho σ 0 = 1 := by
  simp [RS41.rho, RS41.cycW, RS41.walkRange, RS41.pathSum]

theorem Yloc_zero {c : ℕ} (Q : Finset (Fin c)) :
    RS41.Yloc Q 0 = (-1) ^ (Q.card - 1) * ((RS41.ordsMin Q).card : ℝ) := by
  simp [RS41.Yloc, RS41.Vord, RS41.walkRange, RS41.psum]

/-- `μ(G) = Σ_{σ : orb σ = G} sign σ`. -/
theorem sum_cycClass_sign {n : ℕ} (G : Partn n) :
    ∑ σ ∈ RS41.cycClass G, (Perm.sign σ : ℤ) = muPart G := by
  have h := RS41.sum_cycClass_rho G 0
  simp only [rho_zero, mul_one, Yloc_zero] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sum, h, muPart, Int.cast_prod]
  refine Finset.prod_congr rfl fun Q hQ => ?_
  rw [card_ordsMin (G.nonempty_of_mem_parts hQ)]
  push_cast
  ring

/-! ## The Möbius identity `Σ_{F ≤ ker w} μ(F) = [w injective]` -/

/-- The tuples `w` that are constant on the blocks of `F`, i.e. with `F ≤ ker w`. -/
def blockConst {n : ℕ} {α : Type*} (F : Partn n) : Set (Fin n → α) :=
  {w | ∀ ℓ ℓ', ℓ' ∈ F.part ℓ → w ℓ' = w ℓ}

/-- `w` is constant on the cycles of `σ` iff `w ∘ σ = w`. -/
theorem mem_blockConst_orb {n : ℕ} {α : Type*} {σ : Perm (Fin n)} {w : Fin n → α} :
    w ∈ blockConst (RS41.orb σ) ↔ ∀ x, w (σ x) = w x := by
  constructor
  · intro h x
    exact h x (σ x) (RS41.mem_part_orb.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
  · intro h ℓ ℓ' hℓ
    have hpow : ∀ k : ℕ, w ((σ ^ k) ℓ) = w ℓ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, h, ih]
    obtain ⟨k, rfl⟩ := (RS41.mem_part_orb.1 hℓ).exists_nat_pow_eq
    exact hpow k

theorem sum_sum_cycClass {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Perm (Fin n) → M) :
    ∑ F : Partn n, ∑ σ ∈ RS41.cycClass F, f σ = ∑ σ, f σ := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ RS41.orb f]
  refine Finset.sum_congr rfl fun G _ => Finset.sum_congr ?_ fun _ _ => rfl
  ext σ
  simp [RS41.mem_cycClass]

open Classical in
/-- `Σ_{F ≤ ker w} μ(F) = Σ_{σ : w ∘ σ = w} sign σ`. -/
theorem sum_muPart_eq_sum_sign {n : ℕ} {α : Type*} (w : Fin n → α) :
    ∑ F : Partn n, (if w ∈ blockConst F then muPart F else 0) =
      ∑ σ : Perm (Fin n), if ∀ x, w (σ x) = w x then (Perm.sign σ : ℤ) else 0 := by
  rw [← sum_sum_cycClass]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← sum_cycClass_sign]
  have : ∀ σ ∈ RS41.cycClass F, (if ∀ x, w (σ x) = w x then (Perm.sign σ : ℤ) else 0) =
      if w ∈ blockConst F then (Perm.sign σ : ℤ) else 0 := by
    intro σ hσ
    rw [← RS41.mem_cycClass.1 hσ]
    exact if_congr mem_blockConst_orb.symm rfl rfl
  rw [Finset.sum_congr rfl this]
  split_ifs <;> simp

open Classical in
/-- The signed count of the permutations `σ` with `w ∘ σ = w` is `[w injective]`. -/
theorem sum_sign_stab {n : ℕ} {α : Type*} (w : Fin n → α) :
    ∑ σ : Perm (Fin n), (if ∀ x, w (σ x) = w x then (Perm.sign σ : ℤ) else 0) =
      if Function.Injective w then 1 else 0 := by
  split_ifs with hw
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro σ _ hσ
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Equiv.ext fun x => hw (h x)) hσ
    · simp
  · rw [Function.Injective] at hw
    push Not at hw
    obtain ⟨a, b, hab, hne⟩ := hw
    have hτ : ∀ y, w (Equiv.swap a b y) = w y := by
      intro y
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hab]
      · rw [h2, hab]
      · rfl
    have key := Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap a b))
      (fun σ => -(if ∀ x, w (σ x) = w x then (Perm.sign σ : ℤ) else 0))
      (fun σ => if ∀ x, w (σ x) = w x then (Perm.sign σ : ℤ) else 0) (fun σ => by
        simp only [Equiv.coe_mulLeft, Perm.mul_apply, hτ, Perm.sign_mul, Perm.sign_swap hne]
        split_ifs <;> simp)
    rw [Finset.sum_neg_distrib] at key
    omega

open Classical in
/-- **The Möbius identity**: `Σ_{F ≤ ker w} μ(F) = [w injective]`. -/
theorem sum_muPart {n : ℕ} {α : Type*} (w : Fin n → α) :
    ∑ F : Partn n, (if w ∈ blockConst F then muPart F else 0) =
      if Function.Injective w then 1 else 0 := by
  rw [sum_muPart_eq_sum_sign, sum_sign_stab]

/-! ## `C_F` as a sum over the tuples constant on the blocks of `F` -/

/-- The tuple `ℓ ↦ z (block of ℓ)`. -/
def blockExt {n : ℕ} {α : Type*} (F : Partn n) (z : F.parts → α) : Fin n → α :=
  fun ℓ => z ⟨F.part ℓ, F.part_mem.2 (Finset.mem_univ ℓ)⟩

theorem blockExt_injective {n : ℕ} {α : Type*} (F : Partn n) :
    Function.Injective (blockExt (α := α) F) := by
  intro z z' h
  funext P
  obtain ⟨ℓ, hℓ⟩ := F.nonempty_of_mem_parts P.2
  have hP : (⟨F.part ℓ, F.part_mem.2 (Finset.mem_univ ℓ)⟩ : F.parts) = P :=
    Subtype.ext (F.part_eq_of_mem P.2 hℓ)
  rw [← hP]
  exact congrFun h ℓ

theorem blockExt_mem {n : ℕ} {α : Type*} (F : Partn n) (z : F.parts → α) :
    blockExt F z ∈ blockConst F := by
  intro ℓ ℓ' hℓ'
  have h : F.part ℓ' = F.part ℓ := F.part_eq_of_mem (F.part_mem.2 (Finset.mem_univ ℓ)) hℓ'
  simp only [blockExt, h]

theorem blockConst_subset_range {n : ℕ} {α : Type*} (F : Partn n) :
    blockConst F ⊆ Set.range (blockExt (α := α) F) := by
  intro w hw
  refine ⟨fun P => w (F.nonempty_of_mem_parts P.2).choose, funext fun ℓ => ?_⟩
  exact hw ℓ _ (F.nonempty_of_mem_parts (F.part_mem.2 (Finset.mem_univ ℓ))).choose_spec

/-- `C_F`-type sums: the sum over `z : F.parts → α` of `t (ℓ ↦ z (block of ℓ))` is the sum of
`t` over the tuples constant on the blocks of `F`. -/
theorem tsum_blockExt {n : ℕ} {α : Type*} (F : Partn n) (t : (Fin n → α) → ℂ) :
    ∑' z : F.parts → α, t (blockExt F z) = ∑' w, (blockConst F).indicator t w := by
  rw [← (blockExt_injective F).tsum_eq
    (Set.support_indicator_subset.trans (blockConst_subset_range F))]
  exact tsum_congr fun z => (Set.indicator_of_mem (blockExt_mem F z) t).symm

end Mobius

/-- **Möbius inversion** over set partitions [21april.1]:
`R_n^{(q)}(f,T) = Σ_{F ∈ Π_n} μ(F) C_F^{(q)}(f,T)`. -/
theorem mobius {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ)
    (hs : Summable fun z : Fin n → ZeroIndex => corrTerm T q φ g fun j => (z j).γ) :
    R T q φ g = ∑ F : Partn n, (muPart F : ℂ) * CF T q φ g F := by
  classical
  set t : (Fin n → ZeroIndex) → ℂ := fun w => corrTerm T q φ g fun j => (w j).γ
  have hR : R T q φ g = ∑' w, {w : Fin n → ZeroIndex | Function.Injective w}.indicator t w := by
    rw [← tsum_subtype]
    exact ((Equiv.subtypeInjectiveEquivEmbedding _ _).tsum_eq (fun e => t e)).symm
  have hCF : ∀ F : Partn n, CF T q φ g F = ∑' w, (Mobius.blockConst F).indicator t w :=
    fun F => Mobius.tsum_blockExt F t
  have hpt : ∀ w : Fin n → ZeroIndex, ∑ F : Partn n, (muPart F : ℂ) *
      (Mobius.blockConst F).indicator t w = {w | Function.Injective w}.indicator t w := by
    intro w
    have h := congrArg (Int.cast : ℤ → ℂ) (Mobius.sum_muPart w)
    push_cast at h
    simp only [Set.indicator_apply, mul_ite, mul_zero, Set.mem_ofPred_eq]
    calc ∑ F : Partn n, (if w ∈ Mobius.blockConst F then (muPart F : ℂ) * t w else 0)
        = (∑ F : Partn n, if w ∈ Mobius.blockConst F then (muPart F : ℂ) else 0) * t w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun F _ => ?_
          split_ifs <;> simp
      _ = if Function.Injective w then t w else 0 := by
          rw [h]
          split_ifs <;> simp
  simp_rw [hCF, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun F _ => (hs.indicator _).mul_left _, hR]
  exact tsum_congr fun w => (hpt w).symm

end TwistedCorrelations.Proof
