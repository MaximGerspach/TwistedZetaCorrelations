/-
  Section 4 of the paper: Lemma 4.1 [LemmaConvolution], and the comparison of a sum over
  tuples of prime powers with `Λ^{*v}`.

  Proof of [LemmaConvolution].  By induction on `r`, for `N ≥ 1` with `ω(N) ≤ r`,
  `Λ^{*r}(N) ≤ c_r ∏_{p | N} log p · (log N)^{r - ω(N)}`, and `Λ^{*r}(N) = 0` if `ω(N) > r`.
  Write `Λ^{*(r+1)}(N) = Σ_{p^j ∥… N} Λ(p^j) Λ^{*r}(N/p^j)`.  If `j < e_p`, then
  `ω(N/p^j) = ω(N)`, and these terms add up to at most `log N` times the bound for `r`.  If
  `j = e_p`, the factor `log p` replaces the missing `log p` of `∏`, and there are
  `ω(N) ≤ r + 1` such terms.  (This is the second bound of the paper,
  `Λ^{*u}(a) ≪ (log T)^{u - ω(a)} ∏_{p | a} log p`, for any `N`.)
  For `k` with `p | k ⇒ p | a`, `ω(ak) = ω(a) =: ℓ ≤ r` and `∏_{p | ak} log p = ∏_{p | a} log p`.
  With `log(ak) ≤ K log T + log k` and `Λ^{*s}(k) ≤ (log k)^s`, this gives
  `Λ^{*r}(ak) Λ^{*s}(k)/(log T)^r ≤ c ∏_{p | a} (log p/log T) · (1 + log k)^{r+s}`.
  Finally `Σ_{p | k ⇒ p | a} (1 + log k)^{r+s}/k ≪ Σ_{p | k ⇒ p | a} k^{-1/2}
  = ∏_{p | a} (1 - p^{-1/2})^{-1} ≤ (1 - 2^{-1/2})^{-r}`, as in the paper.
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Sec4.ConvAux

lemma vonPow_zero_apply (N : ℕ) : vonPow 0 N = if N = 1 then 1 else 0 := by
  simp [vonPow, ArithmeticFunction.one_apply]

lemma vonPow_succ_apply (r N : ℕ) :
    vonPow (r + 1) N = ∑ x ∈ N.divisorsAntidiagonal, vonMangoldt x.1 * vonPow r x.2 := by
  simp only [vonPow, pow_succ', ArithmeticFunction.mul_apply]

lemma vonPow_nonneg (r N : ℕ) : 0 ≤ vonPow r N := by
  induction r generalizing N with
  | zero => rw [vonPow_zero_apply]; split_ifs <;> norm_num
  | succ r ih =>
    rw [vonPow_succ_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg vonMangoldt_nonneg (ih _)

/-- Facts about a prime power `d`. -/
lemma pp_facts {d : ℕ} (h : IsPrimePow d) :
    d.minFac.Prime ∧ d.primeFactors = {d.minFac} ∧ vonMangoldt d = Real.log d.minFac := by
  have hp : d.minFac.Prime := Nat.minFac_prime h.ne_one
  refine ⟨hp, ?_, ?_⟩
  · have e := h.minFac_pow_factorization_eq
    have hk : d.factorization d.minFac ≠ 0 :=
      (hp.factorization_pos_of_dvd h.ne_zero (Nat.minFac_dvd d)).ne'
    calc d.primeFactors = (d.minFac ^ d.factorization d.minFac).primeFactors := by rw [e]
      _ = {d.minFac} := Nat.primeFactors_prime_pow hk hp
  · rw [vonMangoldt_apply]; simp [h]

/-- `Λ^{*s}(k) ≤ (log k)^s`. -/
lemma vonPow_le_log_pow (s : ℕ) : ∀ k : ℕ, 0 < k → vonPow s k ≤ Real.log k ^ s := by
  induction s with
  | zero =>
    intro k _
    rw [vonPow_zero_apply]; split_ifs <;> norm_num
  | succ s ih =>
    intro k hk
    rw [vonPow_succ_apply]
    calc ∑ x ∈ k.divisorsAntidiagonal, vonMangoldt x.1 * vonPow s x.2
        ≤ ∑ x ∈ k.divisorsAntidiagonal, vonMangoldt x.1 * Real.log k ^ s := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' := Nat.mem_divisorsAntidiagonal.mp hx
          have h2 : 0 < x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hx'.1.trans_ne hx'.2))
          have h2k : x.2 ≤ k := Nat.le_of_dvd hk ⟨x.1, by rw [← hx'.1, mul_comm]⟩
          refine mul_le_mul_of_nonneg_left ((ih x.2 h2).trans ?_) vonMangoldt_nonneg
          refine pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast h2)) ?_ s
          exact Real.log_le_log (by exact_mod_cast h2) (by exact_mod_cast h2k)
      _ = Real.log k ^ (s + 1) := by
          rw [← Finset.sum_mul, Nat.sum_divisorsAntidiagonal (fun d _ => vonMangoldt d),
            vonMangoldt_sum, pow_succ, mul_comm]

lemma pf_split {d e : ℕ} (hd : IsPrimePow d) (he : e ≠ 0) :
    (d * e).primeFactors = insert d.minFac e.primeFactors := by
  rw [Nat.primeFactors_mul hd.ne_zero he, (pp_facts hd).2.1, Finset.insert_eq]

lemma vonPow_eq_zero (r : ℕ) : ∀ N : ℕ, r < N.primeFactors.card → vonPow r N = 0 := by
  induction r with
  | zero =>
    intro N hN
    rw [vonPow_zero_apply]
    have : N ≠ 1 := by rintro rfl; simp at hN
    simp [this]
  | succ r ih =>
    intro N hN
    rw [vonPow_succ_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    by_cases hd : IsPrimePow x.1
    · have he : x.2 ≠ 0 := right_ne_zero_of_mul (hx'.1.trans_ne hx'.2)
      have h1 := pf_split hd he
      rw [hx'.1] at h1
      have : r < x.2.primeFactors.card := by
        have := Finset.card_insert_le x.1.minFac x.2.primeFactors
        rw [← h1] at this; omega
      rw [ih x.2 this, mul_zero]
    · rw [← vonMangoldt_ne_zero_iff, not_not] at hd
      rw [hd, zero_mul]

lemma prod_log_nonneg (N : ℕ) : 0 ≤ ∏ p ∈ N.primeFactors, Real.log p :=
  Finset.prod_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)

lemma log_nonneg_nat {e : ℕ} (he : e ≠ 0) : 0 ≤ Real.log e :=
  Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he)

lemma log_le_log_of_dvd {e N : ℕ} (hN : 0 < N) (h : e ∣ N) : Real.log e ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp [Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)]
  · exact Real.log_le_log (by exact_mod_cast he) (by exact_mod_cast Nat.le_of_dvd hN h)

/-- The key bound: `Λ^{*r}(N) ≤ (r+1)! ∏_{p | N} log p · (log N)^{r - ω(N)}`. -/
lemma key (r : ℕ) : ∀ N : ℕ, 0 < N →
    vonPow r N ≤ ((r + 1).factorial : ℝ) * (∏ p ∈ N.primeFactors, Real.log p) *
      Real.log N ^ (r - N.primeFactors.card) := by
  induction r with
  | zero =>
    intro N hN
    rw [vonPow_zero_apply]
    split_ifs with h
    · subst h; simp
    · have := prod_log_nonneg N
      positivity
  | succ r ih =>
    intro N hN
    have hN0 : N ≠ 0 := hN.ne'
    set ω := N.primeFactors.card with hω
    set P := ∏ p ∈ N.primeFactors, Real.log p with hP
    have hP0 : 0 ≤ P := prod_log_nonneg N
    have hL0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    set c : ℝ := ((r + 1).factorial : ℝ) with hc
    have hc0 : 0 ≤ c := by positivity
    by_cases hlt : r + 1 < ω
    · rw [vonPow_eq_zero _ _ hlt]; positivity
    push Not at hlt
    set L : ℝ := if ω ≤ r then Real.log N ^ (r - ω) else 0 with hLdef
    have hL0' : 0 ≤ L := by rw [hLdef]; split_ifs <;> positivity
    have hL : L * Real.log N ≤ Real.log N ^ (r + 1 - ω) := by
      rw [hLdef]; split_ifs with h
      · rw [← pow_succ]; exact le_of_eq (by congr 1; omega)
      · rw [zero_mul]; positivity
    rw [vonPow_succ_apply]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ => IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2)]
    have hA : ∑ x ∈ N.divisorsAntidiagonal with ¬ (IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2),
        vonMangoldt x.1 * vonPow r x.2 ≤ c * P * L * Real.log N := by
      calc _ ≤ ∑ x ∈ N.divisorsAntidiagonal with ¬ (IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2),
            c * P * L * vonMangoldt x.1 := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨hx, hB⟩ := Finset.mem_filter.mp hx
            have hx' := Nat.mem_divisorsAntidiagonal.mp hx
            by_cases hd : IsPrimePow x.1
            · have hdvd : x.1.minFac ∣ x.2 := by tauto
              have he : x.2 ≠ 0 := right_ne_zero_of_mul (hx'.1.trans_ne hx'.2)
              have h1 := pf_split hd he
              rw [hx'.1, Finset.insert_eq_of_mem (Nat.mem_primeFactors.mpr
                ⟨(pp_facts hd).1, hdvd, he⟩)] at h1
              by_cases hωr : ω ≤ r
              · have hLe : L = Real.log N ^ (r - ω) := by rw [hLdef]; simp [hωr]
                rw [hLe]
                have hih := ih x.2 (Nat.pos_of_ne_zero he)
                rw [← h1, ← hω, ← hP] at hih
                have hlog : Real.log x.2 ^ (r - ω) ≤ Real.log N ^ (r - ω) :=
                  pow_le_pow_left₀ (log_nonneg_nat he) (log_le_log_of_dvd hN ⟨x.1, by
                    rw [← hx'.1, mul_comm]⟩) _
                calc vonMangoldt x.1 * vonPow r x.2
                    ≤ vonMangoldt x.1 * (c * P * Real.log N ^ (r - ω)) := by
                      refine mul_le_mul_of_nonneg_left (hih.trans ?_) vonMangoldt_nonneg
                      exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hc0 hP0)
                  _ = _ := by ring
              · have hLe : L = 0 := by rw [hLdef]; simp [hωr]
                rw [hLe, vonPow_eq_zero r x.2 (by rw [← h1]; omega)]
                simp
            · rw [← vonMangoldt_ne_zero_iff, not_not] at hd
              rw [hd]; simp
        _ ≤ ∑ x ∈ N.divisorsAntidiagonal, c * P * L * vonMangoldt x.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ => mul_nonneg (mul_nonneg (mul_nonneg hc0 hP0) hL0') vonMangoldt_nonneg
        _ = c * P * L * Real.log N := by
            rw [← Finset.mul_sum, Nat.sum_divisorsAntidiagonal (fun d _ => vonMangoldt d),
              vonMangoldt_sum]
    have hB : ∑ x ∈ N.divisorsAntidiagonal with IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2,
        vonMangoldt x.1 * vonPow r x.2 ≤ (r + 1) * (c * P * Real.log N ^ (r + 1 - ω)) := by
      have hcard : (N.divisorsAntidiagonal.filter
          (fun x : ℕ × ℕ => IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2)).card ≤ ω := by
        have hfac : ∀ x ∈ N.divisorsAntidiagonal.filter
            (fun x : ℕ × ℕ => IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2),
            x.1 = x.1.minFac ^ N.factorization x.1.minFac ∧ x.1 * x.2 = N := by
          intro x hx
          obtain ⟨hx, hd, hndvd⟩ := Finset.mem_filter.mp hx
          have hx' := Nat.mem_divisorsAntidiagonal.mp hx
          have he : x.2 ≠ 0 := right_ne_zero_of_mul (hx'.1.trans_ne hx'.2)
          refine ⟨?_, hx'.1⟩
          rw [← hx'.1, Nat.factorization_mul hd.ne_zero he, Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero,
            hd.minFac_pow_factorization_eq]
        refine Finset.card_le_card_of_injOn (fun x => x.1.minFac) ?_ ?_
        · intro x hx
          obtain ⟨hx, hd, -⟩ := Finset.mem_filter.mp hx
          have hx' := Nat.mem_divisorsAntidiagonal.mp hx
          exact Nat.mem_primeFactors.mpr ⟨(pp_facts hd).1,
            (Nat.minFac_dvd _).trans ⟨x.2, hx'.1.symm⟩, hN0⟩
        · intro x hx y hy hxy
          obtain ⟨hx1, hx2⟩ := hfac x hx
          obtain ⟨hy1, hy2⟩ := hfac y hy
          simp only at hxy
          have h1 : x.1 = y.1 := by rw [hx1, hy1, hxy]
          have hpos : 0 < x.1 := Nat.pos_of_ne_zero
            (left_ne_zero_of_mul (hx2.trans_ne hN0))
          have h2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hpos (by rw [hx2, h1, hy2])
          exact Prod.ext h1 h2
      calc _ ≤ ∑ x ∈ N.divisorsAntidiagonal with IsPrimePow x.1 ∧ ¬ x.1.minFac ∣ x.2,
            c * P * Real.log N ^ (r + 1 - ω) := by
            refine Finset.sum_le_sum fun x hx => ?_
            obtain ⟨hx, hd, hndvd⟩ := Finset.mem_filter.mp hx
            have hx' := Nat.mem_divisorsAntidiagonal.mp hx
            have he : x.2 ≠ 0 := right_ne_zero_of_mul (hx'.1.trans_ne hx'.2)
            have h1 := pf_split hd he
            rw [hx'.1] at h1
            have hnot : x.1.minFac ∉ x.2.primeFactors := fun h =>
              hndvd (Nat.dvd_of_mem_primeFactors h)
            have hωe : ω = x.2.primeFactors.card + 1 := by
              rw [hω, h1, Finset.card_insert_of_notMem hnot]
            have hPe : P = Real.log x.1.minFac * ∏ p ∈ x.2.primeFactors, Real.log p := by
              rw [hP, h1, Finset.prod_insert hnot]
            have hih := ih x.2 (Nat.pos_of_ne_zero he)
            have hlog : Real.log x.2 ^ (r + 1 - ω) ≤ Real.log N ^ (r + 1 - ω) :=
              pow_le_pow_left₀ (log_nonneg_nat he) (log_le_log_of_dvd hN ⟨x.1, by
                rw [← hx'.1, mul_comm]⟩) _
            have hexp : r - x.2.primeFactors.card = r + 1 - ω := by omega
            rw [hexp] at hih
            rw [(pp_facts hd).2.2, hPe]
            have hlp : 0 ≤ Real.log x.1.minFac :=
              Real.log_nonneg (by exact_mod_cast (pp_facts hd).1.one_le)
            calc Real.log x.1.minFac * vonPow r x.2
                ≤ Real.log x.1.minFac * (c * (∏ p ∈ x.2.primeFactors, Real.log p) *
                    Real.log N ^ (r + 1 - ω)) := by
                  refine mul_le_mul_of_nonneg_left (hih.trans ?_) hlp
                  exact mul_le_mul_of_nonneg_left hlog (mul_nonneg hc0 (prod_log_nonneg _))
              _ = _ := by ring
        _ ≤ (r + 1) * (c * P * Real.log N ^ (r + 1 - ω)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := hcard.trans hlt
            exact_mod_cast this
    calc _ ≤ (r + 1) * (c * P * Real.log N ^ (r + 1 - ω)) + c * P * L * Real.log N :=
          add_le_add hB hA
      _ ≤ (r + 1) * (c * P * Real.log N ^ (r + 1 - ω)) + c * P * Real.log N ^ (r + 1 - ω) := by
          rw [mul_assoc (c * P)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hL (mul_nonneg hc0 hP0))
      _ = ((r + 1 + 1).factorial : ℝ) * P * Real.log N ^ (r + 1 - ω) := by
          rw [hc, Nat.factorial_succ (r + 1)]; push_cast; ring

/-- `(1 + log k)^m ≤ (2m+1)^m √k` for `k ≥ 1`. -/
lemma one_add_log_pow_le (m k : ℕ) (hk : 0 < k) :
    (1 + Real.log k) ^ m ≤ (2 * m + 1) ^ m * Real.sqrt k := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hk1
  · have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    set y : ℝ := (k : ℝ) ^ ((1:ℝ) / (2 * m)) with hy
    have hy1 : 1 ≤ y := Real.one_le_rpow hk1 (by positivity)
    have hlog : Real.log k = 2 * m * Real.log y := by
      rw [hy, Real.log_rpow (by positivity)]; field_simp
    have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hbase : 1 + Real.log k ≤ (2 * m + 1) * y := by
      rw [hlog]; nlinarith
    have hym : y ^ m = Real.sqrt k := by
      rw [Real.sqrt_eq_rpow, hy, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; field_simp
    have h0 : 0 ≤ 1 + Real.log k := by
      have := Real.log_nonneg hk1; linarith
    calc (1 + Real.log k) ^ m ≤ ((2 * m + 1) * y) ^ m := pow_le_pow_left₀ h0 hbase m
      _ = _ := by rw [mul_pow, hym]

/-- `n ↦ n^{-1/2}` as a multiplicative map. -/
def invSqrt : ℕ →* ℝ where
  toFun n := (Real.sqrt n)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]

lemma invSqrt_apply (n : ℕ) : invSqrt n = (Real.sqrt n)⁻¹ := rfl

lemma invSqrt_prime_le {p : ℕ} (hp : p.Prime) : invSqrt p ≤ (Real.sqrt 2)⁻¹ := by
  rw [invSqrt_apply]
  exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by exact_mod_cast hp.two_le))

lemma inv_sqrt_two_lt_one : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two

lemma euler (s : Finset ℕ) :
    Summable (fun m : Nat.factoredNumbers s => invSqrt m) ∧
      HasSum (fun m : Nat.factoredNumbers s => invSqrt m)
        (∏ p ∈ s with p.Prime, (1 - invSqrt p)⁻¹) := by
  have h := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := invSqrt) (fun {p} hp => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by rw [invSqrt_apply]; positivity)]
      exact (invSqrt_prime_le hp).trans_lt inv_sqrt_two_lt_one) s
  exact ⟨h.1.of_norm, h.2⟩

/-- The bound for one summand of Lemma 4.1. -/
lemma summand_le (r s : ℕ) (K T : ℝ) (hT : 2 ≤ T) (a : ℕ) (ha : 0 < a)
    (haT : (a : ℝ) ≤ T ^ K) (k : ℕ) (hk : 0 < k) (hsub : k.primeFactors ⊆ a.primeFactors) :
    vonPow r (a * k) * vonPow s k / k ≤ ((r + 1).factorial : ℝ) *
      (∏ p ∈ a.primeFactors, Real.log p) * Real.log T ^ (r - a.primeFactors.card) *
      ((max K 0 + 2) ^ r * (2 * ((r + s : ℕ) : ℝ) + 1) ^ (r + s)) * invSqrt k := by
  set L := Real.log T with hLdef
  set ℓ := a.primeFactors.card with hℓ
  set P := ∏ p ∈ a.primeFactors, Real.log p with hP
  set K' := max K 0 with hK'
  set c : ℝ := ((r + 1).factorial : ℝ) with hc
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hc0 : 0 ≤ c := by positivity
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hT
  have hL2 : 1 ≤ 2 * L := by have := Real.log_two_gt_d9; linarith
  have hL0 : 0 ≤ L := by linarith
  have hpf : (a * k).primeFactors = a.primeFactors := by
    rw [Nat.primeFactors_mul ha.ne' hk.ne', Finset.union_eq_left.mpr hsub]
  have h1 := key r (a * k) (Nat.mul_pos ha hk)
  rw [hpf, ← hP, ← hℓ] at h1
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hloga : Real.log a ≤ K' * L := by
    have h := Real.log_le_log (by exact_mod_cast ha) haT
    rw [Real.log_rpow (by linarith)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) hL0)
  set Y := (K' + 2) * (1 + Real.log k) with hY
  have hY1 : 1 ≤ Y := by nlinarith
  have hlogak : Real.log ((a * k : ℕ) : ℝ) ≤ L * Y := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hK'0 hL0) hlogk]
  have hlogak0 : 0 ≤ Real.log ((a * k : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos ha hk)
  have h2 : Real.log ((a * k : ℕ) : ℝ) ^ (r - ℓ) ≤ L ^ (r - ℓ) * Y ^ r := by
    calc _ ≤ (L * Y) ^ (r - ℓ) := pow_le_pow_left₀ hlogak0 hlogak _
      _ = L ^ (r - ℓ) * Y ^ (r - ℓ) := mul_pow _ _ _
      _ ≤ L ^ (r - ℓ) * Y ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hY1 (Nat.sub_le _ _)) (by positivity)
  have h3 : vonPow s k ≤ (1 + Real.log k) ^ s :=
    (vonPow_le_log_pow s k hk).trans (pow_le_pow_left₀ hlogk (by linarith) s)
  have h4 := one_add_log_pow_le (r + s) k hk
  have hP0 : 0 ≤ P := prod_log_nonneg a
  have hnum : vonPow r (a * k) * vonPow s k ≤
      c * P * L ^ (r - ℓ) * (K' + 2) ^ r * (1 + Real.log k) ^ (r + s) := by
    calc vonPow r (a * k) * vonPow s k ≤ (c * P * (L ^ (r - ℓ) * Y ^ r)) * (1 + Real.log k) ^ s :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) h3
            (vonPow_nonneg _ _) (by positivity)
      _ = _ := by rw [hY, mul_pow, pow_add]; ring
  calc vonPow r (a * k) * vonPow s k / k
      ≤ (c * P * L ^ (r - ℓ) * (K' + 2) ^ r * (1 + Real.log k) ^ (r + s)) / k := by gcongr
    _ ≤ (c * P * L ^ (r - ℓ) * (K' + 2) ^ r *
          ((2 * ((r + s : ℕ) : ℝ) + 1) ^ (r + s) * Real.sqrt k)) / k := by gcongr
    _ = _ := by rw [invSqrt_apply, ← Real.sqrt_div_self]; ring

lemma sum_fin_le (B : ℕ) (n : ℕ) : ∀ N : ℕ,
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 B) with ∏ i, x i = N,
      ∏ i, vonMangoldt (x i) ≤ vonPow n N := by
  induction n with
  | zero =>
    intro N
    rw [vonPow_zero_apply]
    by_cases h : N = 1
    · subst h; simp
    · simp [h, Ne.symm h]
  | succ n ih =>
    intro N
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
        ≤ ∑ a ∈ Finset.Icc 1 B, (if a ∣ N then vonMangoldt a * vonPow n (N / a) else 0) := by
          refine Finset.sum_le_sum fun a ha => ?_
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
              _ ≤ vonMangoldt a * vonPow n (N / a) :=
                  mul_le_mul_of_nonneg_left (ih _) vonMangoldt_nonneg
          · refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
            exact ite_eq_right_iff.mpr fun h => (hdvd ⟨_, h.symm⟩).elim
      _ ≤ vonPow (n + 1) N := by
          rcases eq_or_ne N 0 with rfl | hN0
          · simp
          · rw [← Finset.sum_filter, vonPow_succ_apply,
              Nat.sum_divisorsAntidiagonal (fun d e => vonMangoldt d * vonPow n e)]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun a ha => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, hN0⟩)
              (fun _ _ _ => mul_nonneg vonMangoldt_nonneg (vonPow_nonneg _ _))

end Sec4.ConvAux

open Sec4.ConvAux in
/-- **Lemma 4.1** [LemmaConvolution]: uniformly for `a ≤ T^K` with `ω(a) ≤ r`,
`(log T)^{-r} Σ_{p | k ⇒ p | a} Λ^{*r}(ak) Λ^{*s}(k)/k ≪ ∏_{p | a} log p / log T`. -/
theorem LemmaConvolution (r s : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ a : ℕ, 0 < a → numPrimeFactors a ≤ r → (a : ℝ) ≤ T ^ K →
      Summable (fun k : ℕ => if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then
          vonPow r (a * k) * vonPow s k / k else 0) ∧
        (∑' k : ℕ, if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then
            vonPow r (a * k) * vonPow s k / k else 0) / Real.log T ^ r
          ≤ C * ∏ p ∈ a.primeFactors, Real.log p / Real.log T := by
  set K' : ℝ := max K 0 with hK'
  set D : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹ with hD
  set c : ℝ := ((r + 1).factorial : ℝ) with hc
  set X : ℝ := (K' + 2) ^ r * (2 * ((r + s : ℕ) : ℝ) + 1) ^ (r + s) with hX
  have hK'0 : 0 ≤ K' := le_max_right _ _
  have hD1 : 1 ≤ D := one_le_inv₀ (by linarith [inv_sqrt_two_lt_one]) |>.mpr
    (by have : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
        linarith)
  have hc0 : 0 ≤ c := by positivity
  have hX0 : 0 ≤ X := by positivity
  refine ⟨c * X * D ^ r, fun T hT a ha hω haT => ?_⟩
  have hω' : a.primeFactors.card ≤ r := hω
  set L := Real.log T with hLdef
  set ℓ := a.primeFactors.card with hℓ
  set P := ∏ p ∈ a.primeFactors, Real.log p with hP
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hP0 : 0 ≤ P := prod_log_nonneg a
  set S := Nat.factoredNumbers a.primeFactors with hS
  set M := c * P * L ^ (r - ℓ) * X with hM
  have hM0 : 0 ≤ M := by positivity
  have hmem : ∀ k, (0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a) →
      k ∈ S ∧ k.primeFactors ⊆ a.primeFactors := by
    intro k h
    have hsub : k.primeFactors ⊆ a.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, h.2 p hp, ha.ne'⟩
    exact ⟨Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨h.1.ne', hsub⟩, hsub⟩
  have hF : ∀ k : ℕ, 0 ≤ (if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then
        vonPow r (a * k) * vonPow s k / k else 0) ∧
      (if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then
        vonPow r (a * k) * vonPow s k / k else 0) ≤ M * S.indicator (fun n => invSqrt n) k := by
    intro k
    split_ifs with h
    · obtain ⟨hkS, hsub⟩ := hmem k h
      rw [Set.indicator_of_mem hkS]
      exact ⟨div_nonneg (mul_nonneg (vonPow_nonneg _ _) (vonPow_nonneg _ _)) (Nat.cast_nonneg _),
        summand_le r s K T hT a ha haT k h.1 hsub⟩
    · exact ⟨le_rfl, mul_nonneg hM0
        (Set.indicator_nonneg (fun n _ => by rw [invSqrt_apply]; positivity) k)⟩
  have hsum := euler a.primeFactors
  have hind : Summable (S.indicator (fun n => invSqrt n)) :=
    summable_subtype_iff_indicator.mp hsum.1
  have hFsum := Summable.of_nonneg_of_le (fun k => (hF k).1) (fun k => (hF k).2)
    (hind.mul_left M)
  refine ⟨hFsum, ?_⟩
  have hprod : ∏ p ∈ a.primeFactors with p.Prime, (1 - invSqrt p)⁻¹ ≤ D ^ r := by
    have h2 : 0 < 1 - (Real.sqrt 2)⁻¹ := by linarith [inv_sqrt_two_lt_one]
    calc _ ≤ ∏ p ∈ a.primeFactors with p.Prime, D := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
          · have := invSqrt_prime_le (Finset.mem_filter.mp hp).2
            exact inv_nonneg.mpr (by linarith)
          · have := invSqrt_prime_le (Finset.mem_filter.mp hp).2
            exact inv_anti₀ h2 (by linarith)
      _ = D ^ (a.primeFactors.filter Nat.Prime).card := Finset.prod_const _
      _ ≤ D ^ r := pow_le_pow_right₀ hD1 ((Finset.card_filter_le _ _).trans hω')
  have htsum : (∑' k : ℕ, if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then
      vonPow r (a * k) * vonPow s k / k else 0) ≤ M * D ^ r := by
    calc _ ≤ ∑' k, M * S.indicator (fun n => invSqrt n) k :=
          Summable.tsum_mono hFsum (hind.mul_left M) (fun k => (hF k).2)
      _ = M * ∑' k, S.indicator (fun n => invSqrt n) k := tsum_mul_left
      _ = M * ∏ p ∈ a.primeFactors with p.Prime, (1 - invSqrt p)⁻¹ := by
          rw [← tsum_subtype, hsum.2.tsum_eq]
      _ ≤ M * D ^ r := mul_le_mul_of_nonneg_left hprod hM0
  rw [div_le_iff₀ (pow_pos hLpos r)]
  refine htsum.trans (le_of_eq ?_)
  rw [Finset.prod_div_distrib, Finset.prod_const, ← hP, ← hℓ]
  have hLr : L ^ r = L ^ (r - ℓ) * L ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hω']
  rw [hLr, hM]
  field_simp

namespace Sec4

/-- `Σ_{x ∈ [1,B]^ι, ∏ x = N} ∏ Λ(x_i) ≤ Λ^{*|ι|}(N)`. -/
theorem sum_prod_vonMangoldt_le {ι : Type} [Fintype ι] [DecidableEq ι] (B N : ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B) with ∏ i, x i = N,
      ∏ i, vonMangoldt (x i) ≤ vonPow (Fintype.card ι) N := by
  refine le_of_eq_of_le ?_ (ConvAux.sum_fin_le B (Fintype.card ι) N)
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

end Sec4

end TwistedCorrelations.Proof
