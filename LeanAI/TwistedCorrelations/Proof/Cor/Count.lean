/-
  Corollary 1.3: counting ordered tuples of blocks by `|𝒞|` and the block sizes ("counting the
  choices of `𝒞` and `G` with assigned sizes" in the proof of the corollary).  There are
  `binom(n, c)` choices of `𝒞` and `(n-c)!/(n₁! ⋯ n_r!)` ordered tuples of disjoint sets of sizes
  `n₁, …, n_r` covering `𝒞ᶜ`.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor.CountAux

open Finset

/-! ### Ordered tuples of disjoint sets with prescribed sizes -/

section Tuples

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered tuples of pairwise disjoint subsets of `U` with sizes `k`. -/
def tupS {r : ℕ} (U : Finset α) (k : Fin r → ℕ) : Finset (Fin r → Finset α) :=
  univ.filter fun P =>
    (∀ i, P i ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ i, (P i).card = k i

lemma mem_tupS {r : ℕ} (U : Finset α) (k : Fin r → ℕ) (P : Fin r → Finset α) :
    P ∈ tupS U k ↔
      (∀ i, P i ⊆ U) ∧ (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ i, (P i).card = k i := by
  simp [tupS]

/-- Choosing the first set, then the others in the complement. -/
lemma card_tupS_succ {r : ℕ} (U : Finset α) (k : Fin (r + 1) → ℕ) :
    (tupS U k).card = ∑ P0 ∈ U.powersetCard (k 0), (tupS (U \ P0) (Fin.tail k)).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_nbij' (fun P => ⟨P 0, Fin.tail P⟩) (fun x => Fin.cons x.1 x.2)
    ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_coe, mem_tupS] at hP
    obtain ⟨hsub, hd, hk⟩ := hP
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, mem_tupS]
    refine ⟨⟨hsub 0, hk 0⟩, fun i => ?_, fun i j hij => ?_, fun i => hk i.succ⟩
    · exact Finset.subset_sdiff.mpr ⟨hsub i.succ, hd i.succ 0 (Fin.succ_ne_zero i)⟩
    · exact hd i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
  · rintro ⟨P0, P'⟩ hx
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard, mem_tupS] at hx
    obtain ⟨⟨h0, hk0⟩, hsub, hd, hk⟩ := hx
    rw [Finset.mem_coe, mem_tupS]
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using h0
      | succ i => simpa using (hsub i).trans Finset.sdiff_subset
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simpa using (Finset.subset_sdiff.mp (hsub j)).2.symm
      | succ i =>
        cases j using Fin.cases with
        | zero => simpa using (Finset.subset_sdiff.mp (hsub i)).2
        | succ j => simpa using hd i j (fun h => hij (h ▸ rfl))
    · cases i using Fin.cases with
      | zero => simpa using hk0
      | succ i => simpa [Fin.tail] using hk i
  · intro P _
    exact Fin.cons_self_tail P
  · rintro ⟨P0, P'⟩ _
    simp

/-- `#(tuples) · (|U| - Σ k)! · ∏ k_i! = |U|!`. -/
lemma card_tupS {r : ℕ} (U : Finset α) (k : Fin r → ℕ) (hk : ∑ i, k i ≤ U.card) :
    (tupS U k).card * (U.card - ∑ i, k i).factorial * ∏ i, (k i).factorial =
      U.card.factorial := by
  induction r generalizing U with
  | zero => simp [tupS]
  | succ r ih =>
    rw [Fin.sum_univ_succ] at hk
    have hk0 : k 0 ≤ U.card := le_trans (Nat.le_add_right _ _) hk
    have key : ∀ P0 ∈ U.powersetCard (k 0),
        (tupS (U \ P0) (Fin.tail k)).card * (U.card - ∑ i, k i).factorial *
          ∏ i, (k i).factorial = (U.card - k 0).factorial * (k 0).factorial := by
      intro P0 hP0
      rw [Finset.mem_powersetCard] at hP0
      have hcard : (U \ P0).card = U.card - k 0 := by
        rw [Finset.card_sdiff_of_subset hP0.1, hP0.2]
      have hk' : ∑ i, Fin.tail k i ≤ (U \ P0).card := by
        rw [hcard]
        simp only [Fin.tail]
        omega
      have h := ih (U \ P0) (Fin.tail k) hk'
      rw [hcard] at h
      simp only [Fin.tail] at h
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ, ← Nat.sub_sub, ← h]
      ring
    rw [card_tupS_succ, Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl key,
      Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      ← Nat.choose_mul_factorial_mul_factorial hk0]
    ring

end Tuples

/-! ### Block tuples -/

section Block

variable {n r : ℕ}

lemma card_sup_of_disjoint (P : Fin r → Finset (Fin n))
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) : (univ.sup P).card = ∑ i, (P i).card := by
  rw [Finset.sup_eq_biUnion, Finset.card_biUnion]
  intro i _ j _ hij
  exact hd i j hij

lemma sum_card_le (P : Fin r → Finset (Fin n)) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    ∑ i, (P i).card ≤ n := by
  rw [← card_sup_of_disjoint P hd]
  exact (Finset.card_le_univ _).trans (by simp)

lemma card_tupleC (P : Fin r → Finset (Fin n)) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    (tupleC P).card = n - ∑ i, (P i).card := by
  unfold tupleC
  rw [Finset.card_compl, Fintype.card_fin, card_sup_of_disjoint P hd]

/-- The composition of `n - c` formed by the block sizes. -/
def compOf {c : ℕ} (P : Fin r → Finset (Fin n)) (h : IsBlockTuple P ∧ (tupleC P).card = c) :
    Composition (n - c) where
  blocks := List.ofFn fun i => (P i).card
  blocks_pos := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact (h.1.1 i).card_pos
  blocks_sum := by
    rw [List.sum_ofFn, ← h.2, card_tupleC P h.1.2]
    have := sum_card_le P h.1.2
    omega

/-- The block-size composition, with a junk value outside block tuples with `|𝒞| = c`. -/
def compOfD (c : ℕ) (P : Fin r → Finset (Fin n)) : Composition (n - c) :=
  if h : IsBlockTuple P ∧ (tupleC P).card = c then compOf P h else Composition.ones _

lemma compOfD_blocks {c : ℕ} (P : Fin r → Finset (Fin n))
    (h : IsBlockTuple P ∧ (tupleC P).card = c) :
    (compOfD c P).blocks = List.ofFn fun i => (P i).card := by
  simp only [compOfD, h, and_self, ↓reduceDIte]
  rfl

end Block

end TwistedCorrelations.Proof.Cor.CountAux

namespace TwistedCorrelations.Proof.Cor

open Finset CountAux

set_option linter.unusedVariables false in
theorem count_tuples {n r : ℕ} (H : (Fin r → Finset (Fin n)) → ℂ)
    (G : (c : ℕ) → Composition (n - c) → ℂ)
    (hHG : ∀ P, IsBlockTuple P → ∀ c (hc : (tupleC P).card = c) (ns : Composition (n - c)),
      ns.blocks = List.ofFn (fun i => (P i).card) → H P = G c ns) :
    ∑ P ∈ Finset.univ.filter (fun P : Fin r → Finset (Fin n) => IsBlockTuple P), H P =
      ∑ c ∈ Finset.range (n + 1),
        ∑ ns ∈ Finset.univ.filter (fun ns : Composition (n - c) => ns.length = r),
          ((n.factorial : ℂ) / ((c.factorial : ℂ) * ∏ i, ((ns.blocksFun i).factorial : ℂ))) *
            G c ns := by
  -- group by `c = |𝒞|`
  have hmaps1 : ∀ P ∈ univ.filter (fun P : Fin r → Finset (Fin n) => IsBlockTuple P),
      (tupleC P).card ∈ range (n + 1) := fun P _ => by
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn : c ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  -- group by the block sizes
  have hmaps2 : ∀ P ∈ (univ.filter (fun P : Fin r → Finset (Fin n) => IsBlockTuple P)).filter
      (fun P => (tupleC P).card = c),
      compOfD c P ∈ univ.filter (fun ns : Composition (n - c) => ns.length = r) := by
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rw [Composition.length, compOfD_blocks P hP, List.length_ofFn]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
  refine Finset.sum_congr rfl fun ns hns => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hns
  -- on each fibre `H = G c ns`
  rw [Finset.sum_congr rfl (g := fun _ => G c ns), Finset.sum_const, nsmul_eq_mul]
  swap
  · intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    obtain ⟨⟨hb, hc'⟩, hg⟩ := hP
    refine hHG P hb c hc' ns ?_
    rw [← hg, compOfD_blocks P ⟨hb, hc'⟩]
  congr 1
  -- the number of tuples
  set k : Fin r → ℕ := fun i => ns.blocksFun (Fin.cast hns.symm i) with hk_def
  have hblocks : ns.blocks = List.ofFn k := by
    rw [← ns.ofFn_blocksFun, List.ofFn_congr hns]
  have hsumk : ∑ i, k i = n - c := by
    rw [← List.sum_ofFn, ← hblocks, ns.blocks_sum]
  have hprod : ∏ i, ((ns.blocksFun i).factorial : ℂ) = ((∏ i, (k i).factorial : ℕ) : ℂ) := by
    rw [Nat.cast_prod, hk_def]
    exact (Fin.prod_congr' (fun i => ((ns.blocksFun i).factorial : ℂ)) hns.symm).symm
  have hset : ((univ.filter (fun P : Fin r → Finset (Fin n) => IsBlockTuple P)).filter
      (fun P => (tupleC P).card = c)).filter (fun P => compOfD c P = ns) =
      tupS (univ : Finset (Fin n)) k := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_tupS, Finset.subset_univ,
      implies_true]
    constructor
    · rintro ⟨⟨hb, hc'⟩, hg⟩
      refine ⟨hb.2, fun i => ?_⟩
      have h1 := compOfD_blocks P ⟨hb, hc'⟩
      rw [hg, hblocks, List.ofFn_inj] at h1
      exact (congrFun h1 i).symm
    · rintro ⟨hd, hsz⟩
      have hb : IsBlockTuple P := by
        refine ⟨fun i => ?_, hd⟩
        rw [← Finset.card_pos, hsz i]
        exact ns.one_le_blocksFun _
      have hc' : (tupleC P).card = c := by
        rw [card_tupleC P hd, Finset.sum_congr rfl fun i _ => hsz i, hsumk]
        omega
      refine ⟨⟨hb, hc'⟩, Composition.ext ?_⟩
      rw [compOfD_blocks P ⟨hb, hc'⟩, hblocks]
      exact congrArg List.ofFn (funext hsz)
  rw [hset, hprod]
  have hcount := card_tupS (univ : Finset (Fin n)) k (by rw [hsumk]; simp)
  rw [Finset.card_univ, Fintype.card_fin, hsumk, Nat.sub_sub_self hcn] at hcount
  rw [eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c))
    (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _))),
    ← hcount]
  push_cast
  ring

end TwistedCorrelations.Proof.Cor
