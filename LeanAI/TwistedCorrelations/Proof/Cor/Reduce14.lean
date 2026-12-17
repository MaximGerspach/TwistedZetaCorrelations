/-
  Corollary 1.4: for `a = p` prime and `b = 1` only the terms with `ℬ = ∅` and `𝒜 = 𝒞ᶜ` a single
  block survive (proof of Corollary 1.4 in the paper): for `ℬ ≠ ∅` the convolution at `b = 1`
  contains `Λ(1) = 0`; a partition of `𝒜` into `≥ 2` blocks forces a factor `m_P = 1`; `𝒜 = ∅` has
  no factorisation of `p`.  For the single block, `μ([𝒜]) = (-1)^{|𝒜|-1} (|𝒜|-1)!`,
  `coef = -Λ(p)/log T = -log p/log T`, and the block sum is `-log p/log T`.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor

open P52

namespace Reduce14Aux

variable {n : ℕ}

/-- The only factorisation of `1` is `m ≡ 1`. -/
theorem mSet_one (S : Finset (Finset (Fin n))) : mSet 1 S = {fun _ => 1} := by
  ext m
  simp only [mSet, Finset.mem_filter, Fintype.mem_piFinset, Nat.divisors_one,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h, -⟩
    funext P
    exact h P
  · rintro rfl
    simp

/-- `coef` of `m ≡ 1` on a non-empty set of blocks contains `Λ(1) = 0`. -/
theorem coef_one_of_nonempty (T : ℝ) {S : Finset (Finset (Fin n))} (hS : S.Nonempty) :
    coef T S (fun _ => 1) = 0 := by
  obtain ⟨P, hP⟩ := hS
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨P, hP⟩)
    (by simp [ArithmeticFunction.vonMangoldt_apply_one])

theorem coef_one_of_empty (T : ℝ) {S : Finset (Finset (Fin n))} (hS : S = ∅) :
    coef T S (fun _ => 1) = 1 := by
  subst hS
  simp [coef]

/-- A factorisation of the prime `p` into `≠ 1` factors contains a factor `1`, so its `coef`
vanishes; for no factors there is no factorisation. -/
theorem coef_eq_zero_of_card_ne_one (T : ℝ) {p : ℕ} (hp : p.Prime)
    {S : Finset (Finset (Fin n))} (hS : S.card ≠ 1) {m : S → ℕ} (hm : m ∈ mSet p S) :
    coef T S m = 0 := by
  have hprod : ∏ P, m P = p := (Finset.mem_filter.1 hm).2
  obtain ⟨P, hP⟩ : ∃ P, m P = 1 := by
    rcases Nat.lt_or_ge S.card 2 with h | h
    · exfalso
      have h0 : S = ∅ := Finset.card_eq_zero.1 (by omega)
      subst h0
      simp at hprod
      exact hp.one_lt.ne hprod
    · obtain ⟨P, hP, Q, hQ, hPQ⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      have hne : (⟨P, hP⟩ : S) ≠ ⟨Q, hQ⟩ := fun h => hPQ (congrArg Subtype.val h)
      have hdvd : m ⟨P, hP⟩ * m ⟨Q, hQ⟩ ∣ p := by
        rw [← hprod, ← Finset.prod_pair hne]
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
      rcases hp.eq_one_or_self_of_dvd _ (dvd_of_mul_right_dvd hdvd) with h1 | h1
      · exact ⟨_, h1⟩
      · rcases hp.eq_one_or_self_of_dvd _ (dvd_of_mul_left_dvd hdvd) with h2 | h2
        · exact ⟨_, h2⟩
        · exfalso
          rw [h1, h2] at hdvd
          have := Nat.le_of_dvd hp.pos hdvd
          nlinarith [hp.two_le]
  exact Finset.prod_eq_zero (Finset.mem_univ P)
    (by simp [hP, ArithmeticFunction.vonMangoldt_apply_one])

/-- The only factorisation of `p` into one factor. -/
theorem mSet_prime_singleton {p : ℕ} (hp : p.Prime) (A : Finset (Fin n)) :
    mSet p ({A} : Finset (Finset (Fin n))) = {fun _ => p} := by
  have hu : ∀ P : ({A} : Finset (Finset (Fin n))), P = ⟨A, Finset.mem_singleton_self A⟩ :=
    fun P => Subtype.ext (Finset.mem_singleton.1 P.2)
  ext m
  simp only [mSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
  rw [Fintype.prod_eq_single ⟨A, Finset.mem_singleton_self A⟩ fun P hP => absurd (hu P) hP]
  constructor
  · rintro ⟨-, h⟩
    funext P
    rw [hu P]
    exact h
  · rintro rfl
    exact ⟨fun _ => Nat.mem_divisors_self p hp.ne_zero, rfl⟩

theorem coef_prime_singleton (T : ℝ) {p : ℕ} (hp : p.Prime) (A : Finset (Fin n)) :
    coef T ({A} : Finset (Finset (Fin n))) (fun _ => p) =
      ((-(Real.log p / Real.log T) : ℝ) : ℂ) := by
  have hu : ∀ P : ({A} : Finset (Finset (Fin n))), P = ⟨A, Finset.mem_singleton_self A⟩ :=
    fun P => Subtype.ext (Finset.mem_singleton.1 P.2)
  rw [coef, Fintype.prod_eq_single ⟨A, Finset.mem_singleton_self A⟩ fun P hP => absurd (hu P) hP,
    ArithmeticFunction.vonMangoldt_apply_prime hp]

/-- The block sums for `m_ℬ ≡ 1`: `log 1 = 0`. -/
theorem tBlk_one (T : ℝ) (SA SB : Finset (Finset (Fin n))) (mA : SA → ℕ) :
    tBlk T SA SB mA (fun _ => 1) =
      fun P => if h : P ∈ SA then -(Real.log (mA ⟨P, h⟩) / Real.log T) else 0 := by
  funext P
  unfold tBlk
  split_ifs <;> simp

theorem chiS_congr {c : ℕ} {S S' : Finset (Finset (Fin n))} (hS : S = S')
    {t t' : Finset (Fin n) → ℝ} (ht : t = t') (ψ : (Fin n → ℝ) → ℂ) {C C' : Finset (Fin n)}
    (hC : C = C') (hc : C.card = c) (hc' : C'.card = c) :
    chiS S t ψ C hc = chiS S' t' ψ C' hc' := by
  subst hS ht hC
  rfl

/-- The sum over `ℬ`: only `ℬ = ∅` contributes. -/
theorem sum_B (T : ℝ) {p : ℕ} (ψ : (Fin n → ℝ) → ℂ) (c : ℕ) (A : Finset (Fin n)) :
    (∑ B : Finset (Fin n),
      if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
        ∑ FA : Finpartition A, ∑ FB : Finpartition B, (muPart FA : ℂ) * (muPart FB : ℂ) *
          ∑ mA ∈ mSet p FA.parts, ∑ mB ∈ mSet 1 FB.parts,
            coef T FA.parts mA * coef T FB.parts mB *
              Phi c (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ ((A ∪ B)ᶜ)
                h.2)
      else 0) =
    if h : (Aᶜ).card = c then
      ∑ FA : Finpartition A, (muPart FA : ℂ) * ∑ mA ∈ mSet p FA.parts, coef T FA.parts mA *
        Phi c (chiS FA.parts
          (fun P => if h : P ∈ FA.parts then -(Real.log (mA ⟨P, h⟩) / Real.log T) else 0) ψ
          Aᶜ h)
    else 0 := by
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · by_cases h : (Aᶜ).card = c
    · have h' : Disjoint A ∅ ∧ ((A ∪ ∅)ᶜ).card = c :=
        ⟨Finset.disjoint_empty_right A, by rw [Finset.union_empty]; exact h⟩
      rw [dite_eq_left h', dite_eq_left h]
      refine Finset.sum_congr rfl fun FA _ => ?_
      have hsub : Subsingleton (Finpartition (∅ : Finset (Fin n))) :=
        ⟨fun P Q => Finpartition.ext (by
          rw [Finpartition.parts_eq_empty_iff.2 rfl, Finpartition.parts_eq_empty_iff.2 rfl])⟩
      obtain ⟨e, hFB⟩ : ∃ e : Finpartition (∅ : Finset (Fin n)), e.parts = ∅ :=
        ⟨Finpartition.empty _, rfl⟩
      rw [Fintype.sum_subsingleton _ e]
      rw [mSet_one]
      simp only [Finset.sum_singleton]
      rw [coef_one_of_empty T hFB]
      have hmu : (muPart e : ℂ) = 1 := by
        simp [muPart, hFB]
      rw [hmu, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun mA _ => ?_
      rw [mul_one]
      congr 1
      exact congrArg (Phi c) (chiS_congr (by rw [hFB, Finset.union_empty]) (tBlk_one T _ _ mA) ψ
        (by rw [Finset.union_empty]) h'.2 h)
    · have h' : ¬(Disjoint A ∅ ∧ ((A ∪ ∅)ᶜ).card = c) := fun h' =>
        h (by rw [← Finset.union_empty A]; exact h'.2)
      rw [dite_eq_right h', dite_eq_right h]
  · intro B _ hB
    split_ifs with h
    · refine Finset.sum_eq_zero fun FA _ => Finset.sum_eq_zero fun FB _ => ?_
      have hne : FB.parts.Nonempty := FB.parts_nonempty hB
      rw [mSet_one]
      simp only [Finset.sum_singleton, coef_one_of_nonempty T hne, mul_zero, zero_mul,
        Finset.sum_const_zero]
    · rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sum over the partitions of a non-empty `𝒜`: only the partition into one block
contributes. -/
theorem sum_FA (T : ℝ) {p : ℕ} (hp : p.Prime) (ψ : (Fin n → ℝ) → ℂ) {c : ℕ}
    {A : Finset (Fin n)} (hA : A.Nonempty) (hc : (Aᶜ).card = c) :
    (∑ FA : Finpartition A, (muPart FA : ℂ) * ∑ mA ∈ mSet p FA.parts, coef T FA.parts mA *
        Phi c (chiS FA.parts
          (fun P => if h : P ∈ FA.parts then -(Real.log (mA ⟨P, h⟩) / Real.log T) else 0) ψ
          Aᶜ hc)) =
      ((-1 : ℂ) ^ (A.card - 1) * ((A.card - 1).factorial : ℂ)) *
        ((-(Real.log p / Real.log T) : ℝ) : ℂ) *
          Phi c (chiS {A} (tConst {A} (-(Real.log p / Real.log T))) ψ Aᶜ hc) := by
  have hA' : A ≠ ⊥ := hA.ne_empty
  rw [Finset.sum_eq_single (Finpartition.indiscrete hA')]
  · show (muPart (Finpartition.indiscrete hA') : ℂ) *
        ∑ mA ∈ mSet p ({A} : Finset (Finset (Fin n))), coef T {A} mA *
          Phi c (chiS {A} (fun P => if h : P ∈ ({A} : Finset (Finset (Fin n))) then
            -(Real.log (mA ⟨P, h⟩) / Real.log T) else 0) ψ Aᶜ hc) = _
    rw [mSet_prime_singleton hp A]
    simp only [Finset.sum_singleton]
    rw [coef_prime_singleton T hp A]
    have hmu : (muPart (Finpartition.indiscrete hA') : ℂ) =
        (-1 : ℂ) ^ (A.card - 1) * ((A.card - 1).factorial : ℂ) := by
      show ((∏ P ∈ ({A} : Finset (Finset (Fin n))),
        (-1) ^ (P.card - 1) * ((P.card - 1).factorial : ℤ) : ℤ) : ℂ) = _
      rw [Finset.prod_singleton]
      push_cast
      ring
    have ht : (fun P => if h : P ∈ ({A} : Finset (Finset (Fin n))) then
        -(Real.log (((fun _ => p) : ({A} : Finset (Finset (Fin n))) → ℕ) ⟨P, h⟩) /
          Real.log T) else 0) = tConst {A} (-(Real.log p / Real.log T)) := by
      funext P
      simp [tConst]
    rw [hmu, ht]
    ring
  · intro FA _ hne
    have hcard : FA.parts.card ≠ 1 := by
      intro h1
      obtain ⟨Q, hQ⟩ := Finset.card_eq_one.1 h1
      have hQA : Q = A := by
        have := FA.sup_parts
        rw [hQ, Finset.sup_singleton] at this
        exact this
      exact hne (Finpartition.ext (by rw [hQ, hQA]; rfl))
    rw [Finset.sum_eq_zero fun mA hmA => by rw [coef_eq_zero_of_card_ne_one T hp hcard hmA,
      zero_mul], mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Reduce14Aux

open Reduce14Aux

theorem reduce14 {n : ℕ} (hn : 0 < n) (φ : (Fin n → ℝ) → ℂ) (T : ℝ) {p : ℕ} (hp : p.Prime) :
    Dsum T p 1 φ = ∑ c ∈ Finset.range n, ∑ A : Finset (Fin n),
      if h : (Aᶜ).card = c then
        ((-1 : ℂ) ^ (n - c - 1) * ((n - c - 1).factorial : ℂ)) *
          ((-(Real.log p / Real.log T) : ℝ) : ℂ) *
            Phi c (chiS {A} (tConst {A} (-(Real.log p / Real.log T))) (phiShift T (p : ℝ) φ)
              Aᶜ h)
      else 0 := by
  unfold Dsum
  simp only [Nat.cast_one, div_one]
  simp only [sum_B T (phiShift T (p : ℝ) φ)]
  rw [Finset.sum_range_succ]
  have hlast : (∑ A : Finset (Fin n), if h : (Aᶜ).card = n then
      ∑ FA : Finpartition A, (muPart FA : ℂ) * ∑ mA ∈ mSet p FA.parts, coef T FA.parts mA *
        Phi n (chiS FA.parts
          (fun P => if h : P ∈ FA.parts then -(Real.log (mA ⟨P, h⟩) / Real.log T) else 0)
          (phiShift T (p : ℝ) φ) Aᶜ h)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun A _ => ?_
    split_ifs with h
    · have hA : A = ∅ := by
        have h1 := Finset.card_compl A
        have h2 := Finset.card_le_univ A
        rw [Fintype.card_fin] at h1 h2
        exact Finset.card_eq_zero.1 (by omega)
      subst hA
      refine Finset.sum_eq_zero fun FA _ => ?_
      have hcard : FA.parts.card ≠ 1 := by
        rw [Finpartition.parts_eq_empty_iff.2 rfl, Finset.card_empty]
        exact zero_ne_one
      rw [Finset.sum_eq_zero fun mA hmA => by rw [coef_eq_zero_of_card_ne_one T hp hcard hmA,
        zero_mul], mul_zero]
    · rfl
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mem_range] at hc
  by_cases h : (Aᶜ).card = c
  · rw [dite_eq_left h, dite_eq_left h]
    have h1 := Finset.card_compl A
    have h2 := Finset.card_le_univ A
    rw [Fintype.card_fin] at h1 h2
    have hA : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      rw [Finset.card_empty] at h1
      omega
    rw [sum_FA T hp _ hA h]
    have hk : A.card - 1 = n - c - 1 := by omega
    rw [hk]
  · rw [dite_eq_right h, dite_eq_right h]

end TwistedCorrelations.Proof.Cor
