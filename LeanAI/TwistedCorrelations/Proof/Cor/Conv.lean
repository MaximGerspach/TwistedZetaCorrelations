/-
  Corollary 1.3: the Dirichlet convolutions `Σ_{a = ∏ m_P} ∏ (-Λ(m_P)/log T)` of the proof of the
  corollary.  With `k = |S|` blocks and `ω = ω(a)`: every `m_P` is a prime power, so the sum is `0`
  if `k < ω`; if `k = ω` each prime power `p^α ∥ a` goes to exactly one block, which gives
  `(-1/log T)^ω ω! ∏_{p | a} log p`; in general the absolute sum is `Λ^{*k}(a)/(log T)^k`, bounded
  by `Sec4`'s `Λ^{*k}(a) ≤ (k+1)! ∏_{p|a} log p · (log a)^{k-ω}` (and `0` for `k < ω`).
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs
import LeanAI.TwistedCorrelations.Proof.Sec4.Conv

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Cor

open P52

namespace ConvAux

open Sec4.ConvAux

/-- `Σ_{x ∈ [1,B]^n, ∏ x = N} ∏ Λ(x_i) = Λ^{*n}(N)` for `0 < N ≤ B`. -/
lemma sum_fin_eq (B : ℕ) (n : ℕ) : ∀ N : ℕ, 0 < N → N ≤ B →
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 B) with ∏ i, x i = N,
      ∏ i, vonMangoldt (x i) = vonPow n N := by
  induction n with
  | zero =>
    intro N _ _
    rw [vonPow_zero_apply]
    by_cases h : N = 1
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro N hN hNB
    have hS : Fintype.piFinset (fun _ : Fin (n + 1) => Finset.Icc 1 B) =
        ((Finset.Icc 1 B) ×ˢ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 B)).map
          (Fin.consEquiv (fun _ => ℕ)).toEmbedding := by
      have := Finset.filter_piFinset_eq_map_consEquiv
        (fun _ : Fin (n + 1) => Finset.Icc 1 B) (fun _ => True)
      simp only [Finset.filter_true] at this
      exact this
    rw [Finset.sum_filter, hS, Finset.sum_map, Finset.sum_product]
    simp only [Fin.prod_univ_succ]
    calc ∑ a ∈ Finset.Icc 1 B, ∑ y ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 B),
          (if a * ∏ i, y i = N then vonMangoldt a * ∏ i, vonMangoldt (y i) else 0)
        = ∑ a ∈ Finset.Icc 1 B, (if a ∣ N then vonMangoldt a * vonPow n (N / a) else 0) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
          split_ifs with hdvd
          · have hiff : ∀ y : Fin n → ℕ, (a * ∏ i, y i = N ↔ ∏ i, y i = N / a) := by
              intro y; constructor
              · intro h; rw [← h, Nat.mul_div_cancel_left _ ha0]
              · intro h; rw [h, Nat.mul_div_cancel' hdvd]
            calc _ = vonMangoldt a * ∑ y ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 B)
                    with ∏ i, y i = N / a, ∏ i, vonMangoldt (y i) := by
                  rw [Finset.mul_sum, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun y _ => ?_
                  exact if_congr (hiff y) rfl rfl
              _ = vonMangoldt a * vonPow n (N / a) := by
                  rw [ih _ (Nat.div_pos (Nat.le_of_dvd hN hdvd) ha0)
                    ((Nat.div_le_self _ _).trans hNB)]
          · refine Finset.sum_eq_zero fun y _ => ?_
            exact ite_eq_right_iff.mpr fun h => (hdvd ⟨_, h.symm⟩).elim
      _ = vonPow (n + 1) N := by
          rw [← Finset.sum_filter, vonPow_succ_apply,
            Nat.sum_divisorsAntidiagonal (fun d e => vonMangoldt d * vonPow n e)]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨-, h⟩; exact ⟨h, hN.ne'⟩
          · rintro ⟨h, -⟩
            have hd : 0 < d := Nat.pos_of_dvd_of_pos h hN
            exact ⟨⟨hd, (Nat.le_of_dvd hN h).trans hNB⟩, h⟩

/-- The same over any finite index type. -/
lemma sum_type_eq {ι : Type} [Fintype ι] [DecidableEq ι] (B N : ℕ) (hN : 0 < N) (hNB : N ≤ B) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B) with ∏ i, x i = N,
      ∏ i, vonMangoldt (x i) = vonPow (Fintype.card ι) N := by
  refine Eq.trans ?_ (sum_fin_eq B (Fintype.card ι) N hN hNB)
  set e := Fintype.equivFin ι
  refine Finset.sum_nbij' (fun x => x ∘ e.symm) (fun y => y ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Function.comp_apply] at hx ⊢
    exact ⟨fun j => hx.1 _, by rw [Equiv.prod_comp e.symm (fun i => x i)]; exact hx.2⟩
  · intro y hy
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Function.comp_apply] at hy ⊢
    exact ⟨fun j => hy.1 _, by rw [Equiv.prod_comp e (fun i => y i)]; exact hy.2⟩
  · intro x _; funext i; simp
  · intro y _; funext i; simp
  · intro x _
    exact (Equiv.prod_comp e.symm (fun i => vonMangoldt (x i))).symm

/-- `Σ_{m ∈ mSet a S} ∏_P Λ(m_P) = Λ^{*|S|}(a)`. -/
lemma sum_mSet_eq {n : ℕ} {a : ℕ} (ha : 0 < a) (S : Finset (Finset (Fin n))) :
    ∑ m ∈ mSet a S, ∏ P, vonMangoldt (m P) = vonPow S.card a := by
  have hset : mSet a S =
      (Fintype.piFinset (fun _ : S => Finset.Icc 1 a)).filter (fun x => ∏ i, x i = a) := by
    ext m
    simp only [mSet, Finset.mem_filter, Fintype.mem_piFinset, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨fun P => ⟨Nat.pos_of_dvd_of_pos (h P).1 ha, Nat.le_of_dvd ha (h P).1⟩, hp⟩
    · rintro ⟨-, hp⟩
      refine ⟨fun P => ⟨?_, ha.ne'⟩, hp⟩
      rw [← hp]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ P)
  rw [hset, sum_type_eq a a ha le_rfl, Fintype.card_coe]

/-- `Λ^{*r}(N) = r! ∏_{p | N} log p` if `ω(N) = r`. -/
lemma vonPow_eq_of_card (r : ℕ) : ∀ N : ℕ, 0 < N → N.primeFactors.card = r →
    vonPow r N = (r.factorial : ℝ) * ∏ p ∈ N.primeFactors, Real.log p := by
  induction r with
  | zero =>
    intro N hN hc
    have : N = 1 := by
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hc
      omega
    subst this; simp [vonPow_zero_apply]
  | succ r ih =>
    intro N hN hc
    have hN0 : N ≠ 0 := hN.ne'
    have hF : ∀ x ∈ N.divisorsAntidiagonal, x.2 ≠ 0 := fun x hx =>
      right_ne_zero_of_mul ((Nat.mem_divisorsAntidiagonal.mp hx).1.trans_ne hN0)
    have hcard : (N.divisorsAntidiagonal.filter
        (fun x : ℕ × ℕ => IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2)).card = r + 1 := by
      rw [← hc]
      refine Finset.card_nbij' (fun x => x.1.minFac)
        (fun p => (p ^ N.factorization p, N / p ^ N.factorization p)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx.1
        refine Finset.mem_coe.mpr (Nat.mem_primeFactors.mpr ⟨(pp_facts hx.2.1).1, ?_, hN0⟩)
        rw [← hx'.1]; exact (Nat.minFac_dvd _).mul_right _
      · intro p hp
        rw [Finset.mem_coe] at hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpos : 0 < N.factorization p :=
          hpp.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hp)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
          ⟨Nat.ordProj_mul_ordCompl_eq_self N p, hN0⟩, hpp.isPrimePow.pow hpos.ne', ?_⟩)
        dsimp only
        rw [Nat.pow_minFac hpos.ne', hpp.minFac_eq]
        exact Nat.not_dvd_ordCompl hpp hN0
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx.1
        have h2 := hF x hx.1
        have h1 : x.1 ≠ 0 := left_ne_zero_of_mul (hx'.1.trans_ne hN0)
        have hfac : N.factorization x.1.minFac = x.1.factorization x.1.minFac := by
          rw [← hx'.1, Nat.factorization_mul h1 h2, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hx.2.2, add_zero]
        have hx1 : x.1.minFac ^ N.factorization x.1.minFac = x.1 := by
          rw [hfac]; exact hx.2.1.minFac_pow_factorization_eq
        dsimp only
        rw [hx1]
        refine Prod.ext rfl ?_
        dsimp only
        rw [← hx'.1, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h1)]
      · intro p hp
        rw [Finset.mem_coe] at hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpos : 0 < N.factorization p :=
          hpp.factorization_pos_of_dvd hN0 (Nat.dvd_of_mem_primeFactors hp)
        dsimp only
        rw [Nat.pow_minFac hpos.ne', hpp.minFac_eq]
    rw [vonPow_succ_apply, ← Finset.sum_filter_of_ne
      (p := fun x : ℕ × ℕ => IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2)]
    · rw [Finset.sum_congr rfl
        (g := fun _ => (r.factorial : ℝ) * ∏ p ∈ N.primeFactors, Real.log p)]
      · rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.factorial_succ]; push_cast; ring
      · intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨hxD, hpp, hndvd⟩ := hx
        have hx1 := (Nat.mem_divisorsAntidiagonal.mp hxD).1
        have he := hF x hxD
        have hsplit := pf_split hpp he
        rw [hx1] at hsplit
        have hnot : x.1.minFac ∉ x.2.primeFactors := fun h =>
          hndvd (Nat.dvd_of_mem_primeFactors h)
        have hc2 : x.2.primeFactors.card = r := by
          rw [hsplit, Finset.card_insert_of_notMem hnot] at hc; omega
        rw [ih x.2 (Nat.pos_of_ne_zero he) hc2, (pp_facts hpp).2.2, hsplit,
          Finset.prod_insert hnot]
        ring
    · intro x hx hne
      have hx1 := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hΛ : vonMangoldt x.1 ≠ 0 := left_ne_zero_of_mul hne
      have hV : vonPow r x.2 ≠ 0 := right_ne_zero_of_mul hne
      have hpp : IsPrimePow x.1 := vonMangoldt_ne_zero_iff.mp hΛ
      refine ⟨hpp, fun hd => hV (vonPow_eq_zero _ _ ?_)⟩
      have he := hF x hx
      have hsplit := pf_split hpp he
      rw [hx1] at hsplit
      have hmem : x.1.minFac ∈ x.2.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(pp_facts hpp).1, hd, he⟩
      rw [Finset.insert_eq_of_mem hmem] at hsplit
      rw [← hsplit, hc]; omega

/-- `coef T S m = (-1/log T)^{|S|} ∏_P Λ(m_P)`. -/
lemma coef_eq {n : ℕ} (T : ℝ) (S : Finset (Finset (Fin n))) (m : S → ℕ) :
    coef T S m = (((-1 / Real.log T) ^ S.card * ∏ P, vonMangoldt (m P) : ℝ) : ℂ) := by
  rw [coef, ← Complex.ofReal_prod]
  congr 1
  rw [← Fintype.card_coe S, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  ring

lemma sum_coef {n : ℕ} (T : ℝ) {a : ℕ} (ha : 0 < a) (S : Finset (Finset (Fin n))) :
    ∑ m ∈ mSet a S, coef T S m = (((-1 / Real.log T) ^ S.card * vonPow S.card a : ℝ) : ℂ) := by
  simp only [coef_eq]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_mSet_eq ha]

end ConvAux

open ConvAux

theorem sum_coef_eq_zero {n : ℕ} (T : ℝ) {a : ℕ} (ha : 0 < a) (S : Finset (Finset (Fin n)))
    (hS : S.card < numPrimeFactors a) :
    ∑ m ∈ mSet a S, coef T S m = 0 := by
  rw [sum_coef T ha S, Sec4.ConvAux.vonPow_eq_zero _ _ hS]
  simp

theorem sum_coef_eq {n : ℕ} (T : ℝ) {a : ℕ} (ha : 0 < a) (S : Finset (Finset (Fin n)))
    (hS : S.card = numPrimeFactors a) :
    ∑ m ∈ mSet a S, coef T S m =
      ((-1 / Real.log T : ℝ) : ℂ) ^ numPrimeFactors a * ((numPrimeFactors a).factorial : ℂ) *
        ((∏ p ∈ a.primeFactors, Real.log p : ℝ) : ℂ) := by
  rw [sum_coef T ha S, hS, vonPow_eq_of_card (numPrimeFactors a) a ha rfl]
  push_cast
  ring

theorem sum_norm_coef_le {n : ℕ} {T : ℝ} (hT : 1 < T) {a : ℕ} (ha : 0 < a)
    (S : Finset (Finset (Fin n))) :
    ∑ m ∈ mSet a S, ‖coef T S m‖ ≤
      ((S.card + 1).factorial : ℝ) * (∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
        (Real.log a / Real.log T) ^ (S.card - numPrimeFactors a) := by
  have hL : 0 < Real.log T := Real.log_pos hT
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hP : 0 ≤ ∏ p ∈ a.primeFactors, Real.log p := Sec4.ConvAux.prod_log_nonneg a
  have hPL : 0 ≤ ∏ p ∈ a.primeFactors, Real.log p / Real.log T := by
    rw [Finset.prod_div_distrib]; exact div_nonneg hP (Finset.prod_nonneg fun _ _ => hL.le)
  unfold numPrimeFactors
  calc ∑ m ∈ mSet a S, ‖coef T S m‖
      = ∑ m ∈ mSet a S, (1 / Real.log T) ^ S.card * ∏ P, vonMangoldt (m P) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [coef_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_neg,
          abs_one, abs_of_pos hL,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)]
    _ = (1 / Real.log T) ^ S.card * vonPow S.card a := by
        rw [← Finset.mul_sum, sum_mSet_eq ha]
    _ ≤ _ := by
        by_cases hk : S.card < a.primeFactors.card
        · rw [Sec4.ConvAux.vonPow_eq_zero _ _ hk, mul_zero]
          have : 0 ≤ Real.log a / Real.log T := div_nonneg hla hL.le
          positivity
        · push Not at hk
          calc (1 / Real.log T) ^ S.card * vonPow S.card a
              ≤ (1 / Real.log T) ^ S.card * (((S.card + 1).factorial : ℝ) *
                  (∏ p ∈ a.primeFactors, Real.log p) *
                  Real.log a ^ (S.card - a.primeFactors.card)) :=
                mul_le_mul_of_nonneg_left (Sec4.ConvAux.key _ _ ha) (by positivity)
            _ = _ := by
                rw [Finset.prod_div_distrib, Finset.prod_const]
                simp only [div_pow]
                have hk' : Real.log T ^ S.card =
                    Real.log T ^ a.primeFactors.card *
                      Real.log T ^ (S.card - a.primeFactors.card) := by
                  rw [← pow_add, Nat.add_sub_cancel' hk]
                rw [one_pow, hk']
                field_simp

end TwistedCorrelations.Proof.Cor
