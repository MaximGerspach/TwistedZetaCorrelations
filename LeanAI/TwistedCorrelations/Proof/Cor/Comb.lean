/-
  Corollary 1.3: the main term without phases is `I_n^{(r)}(f)`.  `Cor.regroup` turns the sum over
  `(𝒜, ℬ, F_𝒜, F_ℬ)` into one over ordered tuples of blocks; by `Cor.chiS_tuple_eq_std` and
  `Cor.phi_std` (with `τ = L = 0`) the term of a tuple depends only on `c = |𝒞|` and the sizes
  `ns`, and equals the integral in `I_n^{(r)}`; `Cor.count_tuples` counts the tuples; and
  `n!/(c! ∏ n_i!) · ∏ (-1)^{n_i - 1} (n_i - 1)! = (-1)^{n-c-r} n!/(c! ∏ n_i)`.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Regroup
import LeanAI.TwistedCorrelations.Proof.Cor.Count
import LeanAI.TwistedCorrelations.Proof.Cor.Sym
import LeanAI.TwistedCorrelations.Proof.Cor.Phys

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor.CombAux

open Finset

/-- The term of a set of blocks `S`: `Φ_c(χ)` for `𝒞` the complement of the union of `S`. -/
def Y {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (S : Finset (Finset (Fin n))) : ℂ :=
  Phi ((S.sup id)ᶜ.card) (chiS S (fun _ => 0) φ ((S.sup id)ᶜ) rfl)

/-- `μ` of the blocks of a composition: `∏ (-1)^{n_i - 1} (n_i - 1)!`. -/
def muC {m : ℕ} (ns : Composition m) : ℂ :=
  ∏ i, ((-1 : ℂ) ^ (ns.blocksFun i - 1) * ((ns.blocksFun i - 1).factorial : ℂ))

lemma phi_congr {n c c' : ℕ} (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) {C C' : Finset (Fin n)} (h : C = C') (hc : C.card = c)
    (hc' : C'.card = c') : Phi c (chiS S t ψ C hc) = Phi c' (chiS S t ψ C' hc') := by
  subst h
  subst hc
  subst hc'
  rfl

lemma card_stdC {n c : ℕ} (h : c ≤ n) : (stdC n c).card = c := by
  have hm : (stdC n c).map Fin.valEmbedding = Finset.Ico (n - c) n := by
    ext k
    simp only [stdC, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hl, l.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, hm, Nat.card_Ico]
  omega

lemma D0_eq {n : ℕ} (s t : ℕ) (φ : (Fin n → ℝ) → ℂ) :
    D0 s t φ = ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (if Disjoint A B then
        ∑ FA ∈ Finset.univ.filter (fun FA : Finpartition A => FA.parts.card = s),
        ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
          (muPart FA : ℂ) * (muPart FB : ℂ) * Y φ (FA.parts ∪ FB.parts)
      else 0) := by
  unfold D0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_eq_single ((A ∪ B)ᶜ.card)]
  · by_cases hAB : Disjoint A B
    · rw [dif_pos (show Disjoint A B ∧ (A ∪ B)ᶜ.card = (A ∪ B)ᶜ.card from ⟨hAB, rfl⟩),
        if_pos hAB]
      refine Finset.sum_congr rfl fun FA _ => Finset.sum_congr rfl fun FB _ => ?_
      congr 1
      unfold Y
      refine phi_congr _ _ _ ?_ _ _
      rw [Finset.sup_union, FA.sup_parts, FB.sup_parts, Finset.sup_eq_union]
    · rw [dif_neg (fun h => hAB h.1), if_neg hAB]
  · intro c _ hc
    rw [dif_neg (fun h => hc h.2.symm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ _).trans (by simp)))) h

lemma muTuple_eq {n r c : ℕ} (P : Fin r → Finset (Fin n)) (ns : Composition (n - c))
    (hns : ns.blocks = List.ofFn (fun i => (P i).card)) : muTuple P = muC ns := by
  set g : ℕ → ℂ := fun k => (-1 : ℂ) ^ (k - 1) * ((k - 1).factorial : ℂ) with hg
  have e1 : muTuple P = (ns.blocks.map g).prod := by
    rw [hns, List.map_ofFn, List.prod_ofFn]
    rfl
  have e2 : muC ns = (ns.blocks.map g).prod := by
    rw [← ns.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [e1, e2]

lemma integralDeltaSum_eq {n : ℕ} (G : (Fin n → ℝ) → ℂ) :
    integralDeltaSum n G = intDelta n 0 G := by
  cases n with
  | zero => rfl
  | succ m => simp only [integralDeltaSum, intDelta, neg_zero, zero_sub]

lemma Jgen_zero {n c : ℕ} (ns : Composition (n - c)) (φ : (Fin n → ℝ) → ℂ) :
    Jgen c ns 0 0 φ = integralDeltaMean c fun x =>
      (∫ y, fOf φ (fun l => (compPoint ns y x l : ℂ)) ∂(compMeasure c ns.length)) *
        (W c x : ℂ) := by
  unfold Jgen fOf
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    integralDeltaSum_eq]

lemma term_eq {n r : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    (hsym : IsSymmetric φ) (P : Fin r → Finset (Fin n)) (hP : IsBlockTuple P) (c : ℕ)
    (hc : (tupleC P).card = c) (ns : Composition (n - c))
    (hns : ns.blocks = List.ofFn (fun i => (P i).card)) :
    muTuple P * Y φ (Finset.univ.image P) = muC ns * Jgen c ns 0 0 φ := by
  have hcn : c ≤ n := hc ▸ (Finset.card_le_univ _).trans (by simp)
  have hc' : (stdC n c).card = c := card_stdC hcn
  rw [muTuple_eq P ns hns]
  congr 1
  unfold Y
  have hsup : (Finset.univ.image P).sup id = Finset.univ.sup P := by
    rw [Finset.sup_image]
    rfl
  rw [phi_congr _ _ _ (C' := tupleC P) (by rw [hsup]; rfl) rfl hc]
  have ht : (fun _ : Finset (Fin n) => (0 : ℝ)) = tConst (Finset.univ.image P) 0 := by
    funext Q
    unfold tConst
    split_ifs <;> rfl
  rw [ht, chiS_tuple_eq_std hsym hP hc ns hns hc' 0, phi_std hn hφ ns hc' 0 0 (by simp)]

lemma coef_eq {m : ℕ} (ns : Composition m) (N C : ℂ) :
    N / (C * ∏ i, ((ns.blocksFun i).factorial : ℂ)) * muC ns =
      (-1) ^ ns.length * (N * ((-1) ^ m / C * (1 / ∏ i, (ns.blocksFun i : ℂ)))) := by
  have h1 : ∀ i, ((-1 : ℂ) ^ (ns.blocksFun i - 1) * ((ns.blocksFun i - 1).factorial : ℂ)) /
      ((ns.blocksFun i).factorial : ℂ) =
        (-1) * ((-1) ^ ns.blocksFun i * (1 / (ns.blocksFun i : ℂ))) := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, ns.blocksFun i = k + 1 :=
      ⟨ns.blocksFun i - 1, by have := ns.one_le_blocksFun i; omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk2 : ((k.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    push_cast at hk1 ⊢
    field_simp
    ring
  have hm : (-1 : ℂ) ^ m = ∏ i, (-1 : ℂ) ^ (ns.blocksFun i) := by
    rw [Finset.prod_pow_eq_pow_sum, ns.sum_blocksFun]
  have hl : (-1 : ℂ) ^ ns.length = ∏ _i : Fin ns.length, (-1 : ℂ) := by
    simp
  have hb : (1 / ∏ i, (ns.blocksFun i : ℂ)) = ∏ i, (1 / (ns.blocksFun i : ℂ)) := by
    simp only [one_div, Finset.prod_inv_distrib]
  have hmu : muC ns / ∏ i, ((ns.blocksFun i).factorial : ℂ) =
      (-1) ^ ns.length * ((-1) ^ m * (1 / ∏ i, (ns.blocksFun i : ℂ))) := by
    unfold muC
    rw [← Finset.prod_div_distrib, Finset.prod_congr rfl (fun i _ => h1 i), hm, hl, hb,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  calc N / (C * ∏ i, ((ns.blocksFun i).factorial : ℂ)) * muC ns =
        N / C * (muC ns / ∏ i, ((ns.blocksFun i).factorial : ℂ)) := by ring
    _ = _ := by rw [hmu]; ring

end TwistedCorrelations.Proof.Cor.CombAux

namespace TwistedCorrelations.Proof.Cor

open CombAux

theorem comb13 {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    (hsym : IsSymmetric φ) (s t : ℕ) :
    ((s.factorial : ℂ) * (t.factorial : ℂ)) * D0 s t φ = (-1 : ℂ) ^ (s + t) * Iterm (s + t) φ := by
  rw [D0_eq, regroup s t (Y φ)]
  refine (count_tuples _ (fun c ns => muC ns * Jgen c ns 0 0 φ)
    (fun P hP c hc ns hns => term_eq hn hφ hsym P hP c hc ns hns)).trans ?_
  unfold Iterm
  simp only [Finset.mul_sum]
  symm
  refine Eq.trans ?_ (Finset.sum_subset (s₁ := Finset.range (n - (s + t) + 1)) ?_ ?_)
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ns hns => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hns
    have h := coef_eq ns (n.factorial : ℂ) (c.factorial : ℂ)
    have hpow : (-1 : ℂ) ^ ns.length = (-1) ^ (s + t) := by rw [hns]
    rw [hpow] at h
    rw [Jgen_zero, ← mul_assoc (_ / _) (muC ns), h]
    ring
  · intro c hc
    simp only [Finset.mem_range] at hc ⊢
    omega
  · intro c hc hc'
    refine Finset.sum_eq_zero fun ns hns => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hns
    simp only [Finset.mem_range] at hc hc'
    have := ns.length_le
    omega

end TwistedCorrelations.Proof.Cor
