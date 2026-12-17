/-
  Section 3 of the paper: grouping the sum over `m` by `M = ∏_{𝒮₊} m_i` and `N = ∏_{𝒮₋} m_j`.

  `|wt_𝒮(m)| = ∏_{𝒮±} Λ(m_j)/√(MN)` when `m_ℓ = 1` on `𝒮₀` (and `0` otherwise), and
  `Σ_{∏_{i ≤ v} m_i = M} ∏ Λ(m_i) = Λ^{*v}(M) ≤ (log M)^v` (induction on `v`, from
  `Σ_{d | M} Λ(d) = log M`).  This is the step "`Λ^{*v}(k) ≤ (log k)^v`" in the proofs of
  [Lemma3.1] and [Prop3.1++Irr].  Each `m_j` with `Λ(m_j) ≠ 0` is a prime power, so
  `ω(M) + ω(N) ≤ |𝒮±|`, which is used in [CorOmega>n] and [Prop3.1++Irr].
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec3

/-! ### Auxiliary lemmas -/

namespace GroupAux

/-- The numerator of `‖wt1 k m‖`. -/
def u : Kind → ℕ → ℝ
  | .zero, m => if m = 1 then 1 else 0
  | .plus, m => Λ m
  | .minus, m => Λ m

/-- The denominator of `‖wt1 k m‖`. -/
def r : Kind → ℕ → ℝ
  | .zero, _ => 1
  | .plus, m => Real.sqrt m
  | .minus, m => Real.sqrt m

lemma u_zero (a : ℕ) : u .zero a = if a = 1 then 1 else 0 := rfl
lemma u_plus (a : ℕ) : u .plus a = Λ a := rfl
lemma u_minus (a : ℕ) : u .minus a = Λ a := rfl

lemma u_nonneg (k : Kind) (a : ℕ) : 0 ≤ u k a := by
  cases k
  · exact vonMangoldt_nonneg
  · exact vonMangoldt_nonneg
  · simp only [u]; split_ifs <;> norm_num

lemma norm_wt1 (k : Kind) (a : ℕ) : ‖wt1 k a‖ = u k a / r k a := by
  cases k
  · simp only [wt1, u, r, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
  · simp only [wt1, u, r, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
  · simp only [wt1, u, r, div_one]; split_ifs <;> simp

lemma prod_r {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) :
    ∏ j, r (S j) (m j) = Real.sqrt ((Mp S m : ℝ) * Nm S m) := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Mp, Nm, Nat.cast_prod, Nat.cast_prod,
    Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
    Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
    Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases S j <;> simp [r]

lemma norm_wt {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) :
    ‖wt S m‖ = (∏ j, u (S j) (m j)) / Real.sqrt ((Mp S m : ℝ) * Nm S m) := by
  rw [wt, norm_prod, ← prod_r, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ => norm_wt1 _ _

lemma sum_piFinset_succ {n B : ℕ} (f : (Fin (n + 1) → ℕ) → ℝ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 1) => Finset.range B), f m =
      ∑ a ∈ Finset.range B, ∑ t ∈ Fintype.piFinset (fun _ : Fin n => Finset.range B),
        f (Fin.cons a t) := by
  have h := Finset.filter_piFinset_eq_map_consEquiv (fun _ : Fin (n + 1) => Finset.range B)
    (fun _ => True)
  simp only [Finset.filter_true] at h
  rw [h, Finset.sum_map, Finset.sum_product]
  rfl

lemma Mp_cons {n : ℕ} (k : Kind) (S : Fin n → Kind) (a : ℕ) (t : Fin n → ℕ) :
    Mp (Fin.cons k S : Fin (n + 1) → Kind) (Fin.cons a t : Fin (n + 1) → ℕ) =
      (if k = .plus then a else 1) * Mp S t := by
  simp only [Mp, Finset.prod_filter, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma Nm_cons {n : ℕ} (k : Kind) (S : Fin n → Kind) (a : ℕ) (t : Fin n → ℕ) :
    Nm (Fin.cons k S : Fin (n + 1) → Kind) (Fin.cons a t : Fin (n + 1) → ℕ) =
      (if k = .minus then a else 1) * Nm S t := by
  simp only [Nm, Finset.prod_filter, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma numS_cons {n : ℕ} (k : Kind) (S : Fin n → Kind) :
    numS (Fin.cons k S : Fin (n + 1) → Kind) = (if k = .zero then 0 else 1) + numS S := by
  simp only [numS, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases hk : k = .zero <;> simp [hk]


lemma step {X : Type*} (T : Finset X) (P : X → ℝ) (f g : X → ℕ) (B M N k : ℕ) (L : ℝ)
    (hM : 1 ≤ M) (hLM : Real.log M ≤ L) (hL : 0 ≤ L)
    (ih : ∀ M' : ℕ, 1 ≤ M' → Real.log M' ≤ L → ∑ t ∈ T with (f t = M' ∧ g t = N), P t ≤ L ^ k) :
    ∑ a ∈ Finset.range B, Λ a * ∑ t ∈ T with (a * f t = M ∧ g t = N), P t ≤ L ^ (1 + k) := by
  calc ∑ a ∈ Finset.range B, Λ a * ∑ t ∈ T with (a * f t = M ∧ g t = N), P t
      ≤ ∑ a ∈ Finset.range B, (if a ∣ M then Λ a else 0) * L ^ k := by
        refine Finset.sum_le_sum fun a _ => ?_
        split_ifs with ha
        · refine mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
          have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hM
          have hfilt : (T.filter fun t => a * f t = M ∧ g t = N) =
              T.filter fun t => f t = M / a ∧ g t = N := by
            refine Finset.filter_congr fun t _ => ?_
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1, Nat.mul_div_cancel_left _ ha0], h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, Nat.mul_div_cancel' ha], h2⟩
          rw [hfilt]
          have hdiv : 1 ≤ M / a := Nat.div_pos (Nat.le_of_dvd hM ha) ha0
          refine ih _ hdiv ((Real.log_le_log (by exact_mod_cast hdiv) ?_).trans hLM)
          exact_mod_cast Nat.div_le_self M a
        · have : (T.filter fun t => a * f t = M ∧ g t = N) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun t _ h => ha (Dvd.intro _ h.1)
          rw [this, Finset.sum_empty, mul_zero, zero_mul]
    _ = (∑ a ∈ Finset.range B with a ∣ M, Λ a) * L ^ k := by
        rw [Finset.sum_filter, Finset.sum_mul]
    _ ≤ (∑ a ∈ M.divisors, Λ a) * L ^ k := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => vonMangoldt_nonneg) (pow_nonneg hL _)
        intro a ha
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2, by omega⟩
    _ = Real.log M * L ^ k := by rw [vonMangoldt_sum]
    _ ≤ L * L ^ k := mul_le_mul_of_nonneg_right hLM (pow_nonneg hL _)
    _ = L ^ (1 + k) := by ring

theorem key (B : ℕ) (L : ℝ) : ∀ (n : ℕ) (S : Fin n → Kind) (M N : ℕ), 1 ≤ M → 1 ≤ N →
    Real.log M ≤ L → Real.log N ≤ L →
    ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range B) with (Mp S m = M ∧ Nm S m = N),
      ∏ j, u (S j) (m j) ≤ L ^ numS S := by
  intro n
  induction n with
  | zero =>
    intro S M N hM hN hLM hLN
    have h0 : numS S = 0 := by simp [numS]
    rw [h0, pow_zero]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Fintype.piFinset (fun _ : Fin 0 => Finset.range B)).card = 1 := by simp
    exact_mod_cast (Finset.card_filter_le _ _).trans this.le
  | succ n ih =>
    intro S M N hM hN hLM hLN
    have hL : 0 ≤ L := (Real.log_nonneg (by exact_mod_cast hM)).trans hLM
    obtain ⟨k, S', rfl⟩ : ∃ k S', S = (Fin.cons k S' : Fin (n + 1) → Kind) :=
      ⟨S 0, Fin.tail S, (Fin.cons_self_tail S).symm⟩
    rw [Finset.sum_filter, sum_piFinset_succ, numS_cons]
    simp only [Mp_cons, Nm_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp only [← Finset.sum_filter, ← Finset.mul_sum]
    cases k
    · simp only [u_plus, ↓reduceIte, one_mul, reduceCtorEq]
      have h := step (Fintype.piFinset fun _ : Fin n => Finset.range B)
        (fun t => ∏ x, u (S' x) (t x)) (Mp S') (Nm S') B M N (numS S') L hM hLM hL
        (fun M' h1 h2 => ih S' M' N h1 hN h2 hLN)
      convert h using 4
    · simp only [u_minus, ↓reduceIte, one_mul, reduceCtorEq]
      have h := step _ (fun t => ∏ x, u (S' x) (t x)) (Nm S') (Mp S') B N M (numS S') L hN hLN
        hL (fun N' h1 h2 => by simpa only [and_comm] using ih S' M N' hM h1 hLM h2)
      simpa only [and_comm] using h
    · simp only [u_zero, ↓reduceIte, one_mul, reduceCtorEq, zero_add]
      rw [← Finset.sum_mul, Finset.sum_ite_eq']
      have hX := ih S' M N hM hN hLM hLN
      split_ifs
      · rwa [one_mul]
      · rw [zero_mul]; exact pow_nonneg hL _


lemma card_primeFactors_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, IsPrimePow (f i)) : (∏ i ∈ s, f i).primeFactors.card ≤ s.card := by
  calc (∏ i ∈ s, f i).primeFactors.card ≤ (s.biUnion fun i => (f i).primeFactors).card := by
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨hp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
        obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
        exact Finset.mem_biUnion.mpr ⟨i, hi, Nat.mem_primeFactors.mpr ⟨hp, hpi, (hf i hi).ne_zero⟩⟩
    _ ≤ ∑ i ∈ s, (f i).primeFactors.card := Finset.card_biUnion_le
    _ = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun i hi =>
        isPrimePow_iff_card_primeFactors_eq_one.mp (hf i hi)
    _ = s.card := by simp

lemma u_ne_zero_pos {k : Kind} {a : ℕ} (h : u k a ≠ 0) : 0 < a := by
  cases k
  · exact Nat.pos_of_ne_zero fun h0 => h (by rw [u_plus, h0, ArithmeticFunction.map_zero])
  · exact Nat.pos_of_ne_zero fun h0 => h (by rw [u_minus, h0, ArithmeticFunction.map_zero])
  · rw [u_zero] at h
    split_ifs at h with h1
    · omega
    · exact absurd rfl h

end GroupAux

open GroupAux in
/-- `Σ_m |wt_𝒮(m)| F(M, N) ≤ (n log B)^{|𝒮±|} Σ_{M, N ≤ B^n} F(M, N)/√(MN)` for `m_j < B`. -/
theorem sum_wt_le {n : ℕ} (S : Fin n → Kind) (B : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ M N, 0 ≤ F M N) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range B), ‖wt S m‖ * F (Mp S m) (Nm S m) ≤
      ((n : ℝ) * Real.log B) ^ numS S *
        ∑ M ∈ Finset.Icc 1 (B ^ n), ∑ N ∈ Finset.Icc 1 (B ^ n),
          F M N / Real.sqrt ((M : ℝ) * N) := by
  set s := Fintype.piFinset (fun _ : Fin n => Finset.range B) with hs
  set t := Finset.Icc 1 (B ^ n) ×ˢ Finset.Icc 1 (B ^ n) with ht
  set L := (n : ℝ) * Real.log B with hL
  set U : (Fin n → ℕ) → ℝ := fun m => ∏ j, u (S j) (m j) with hU
  set G : ℕ → ℕ → ℝ := fun M N => F M N / Real.sqrt ((M : ℝ) * N) with hG
  have hG0 : ∀ M N, 0 ≤ G M N := fun M N => div_nonneg (hF M N) (Real.sqrt_nonneg _)
  have hU0 : ∀ m, 0 ≤ U m := fun m => Finset.prod_nonneg fun j _ => u_nonneg _ _
  have hlog : ∀ M : ℕ, 1 ≤ M ∧ M ≤ B ^ n → Real.log M ≤ L := by
    rintro M ⟨h1, h2⟩
    calc Real.log M ≤ Real.log ((B ^ n : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
      _ = L := by rw [Nat.cast_pow, Real.log_pow]
  have hmaps : ∀ m ∈ s, U m * G (Mp S m) (Nm S m) ≠ 0 → (Mp S m, Nm S m) ∈ t := by
    intro m hm hne
    have hUm : U m ≠ 0 := left_ne_zero_of_mul hne
    have hpos : ∀ j, 0 < m j := fun j =>
      u_ne_zero_pos ((Finset.prod_ne_zero_iff.mp hUm) j (Finset.mem_univ j))
    have hprod_pos : 0 < ∏ j, m j := Finset.prod_pos fun j _ => hpos j
    have hprod_le : ∏ j, m j ≤ B ^ n := by
      have := Finset.prod_le_pow_card Finset.univ m B
        (fun j _ => (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm j)).le)
      simpa using this
    have hMle : Mp S m ≤ B ^ n := (Nat.le_of_dvd hprod_pos
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))).trans hprod_le
    have hNle : Nm S m ≤ B ^ n := (Nat.le_of_dvd hprod_pos
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))).trans hprod_le
    have hMpos : 0 < Mp S m := Finset.prod_pos fun j _ => hpos j
    have hNpos : 0 < Nm S m := Finset.prod_pos fun j _ => hpos j
    simp only [ht, Finset.mem_product, Finset.mem_Icc]
    omega
  set s' := s.filter fun m => (Mp S m, Nm S m) ∈ t with hs'
  calc ∑ m ∈ s, ‖wt S m‖ * F (Mp S m) (Nm S m)
      = ∑ m ∈ s, U m * G (Mp S m) (Nm S m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [norm_wt]
        simp only [hU, hG]
        ring
    _ = ∑ m ∈ s', U m * G (Mp S m) (Nm S m) :=
        (Finset.sum_filter_of_ne hmaps).symm
    _ = ∑ p ∈ t, ∑ m ∈ s' with (Mp S m, Nm S m) = p,
          U m * G (Mp S m) (Nm S m) :=
        (Finset.sum_fiberwise_of_maps_to (fun m hm => (Finset.mem_filter.mp hm).2) _).symm
    _ ≤ ∑ p ∈ t, L ^ numS S * G p.1 p.2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [ht, Finset.mem_product] at hp
        calc ∑ m ∈ s' with (Mp S m, Nm S m) = p,
              U m * G (Mp S m) (Nm S m)
            = ∑ m ∈ s' with (Mp S m, Nm S m) = p,
              U m * G p.1 p.2 := Finset.sum_congr rfl fun m hm => by
                rw [← (Finset.mem_filter.mp hm).2]
          _ = (∑ m ∈ s' with (Mp S m, Nm S m) = p, U m) * G p.1 p.2 :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ (∑ m ∈ s with (Mp S m = p.1 ∧ Nm S m = p.2), U m) * G p.1 p.2 := by
                refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_
                  fun m _ _ => hU0 m) (hG0 _ _)
                intro m hm
                simp only [hs', Finset.mem_filter] at hm ⊢
                exact ⟨hm.1.1, Prod.ext_iff.mp hm.2⟩
          _ ≤ L ^ numS S * G p.1 p.2 := by
                refine mul_le_mul_of_nonneg_right ?_ (hG0 _ _)
                exact key B L n S p.1 p.2 (Finset.mem_Icc.mp hp.1).1 (Finset.mem_Icc.mp hp.2).1
                  (hlog _ (Finset.mem_Icc.mp hp.1)) (hlog _ (Finset.mem_Icc.mp hp.2))
    _ = L ^ numS S * ∑ M ∈ Finset.Icc 1 (B ^ n), ∑ N ∈ Finset.Icc 1 (B ^ n), G M N := by
        rw [← Finset.mul_sum, ht, Finset.sum_product]

open GroupAux in
/-- If `wt_𝒮(m) ≠ 0`, then `ω(M) + ω(N) ≤ |𝒮±|` and `ω(MN) ≤ |𝒮±|`. -/
theorem numPrimeFactors_of_wt_ne_zero {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (h : wt S m ≠ 0) :
    numPrimeFactors (Mp S m) + numPrimeFactors (Nm S m) ≤ numS S ∧
      numPrimeFactors (Mp S m * Nm S m) ≤ numS S := by
  have hj : ∀ j, wt1 (S j) (m j) ≠ 0 := fun j =>
    (Finset.prod_ne_zero_iff.mp h) j (Finset.mem_univ j)
  have hpp : ∀ j, S j ≠ Kind.zero → IsPrimePow (m j) := by
    intro j hz
    have hw := hj j
    refine vonMangoldt_ne_zero_iff.mp fun h0 => hw ?_
    cases hS : S j
    · simp [wt1, h0]
    · simp [wt1, h0]
    · exact absurd hS hz
  have hMp : numPrimeFactors (Mp S m) ≤ (Finset.univ.filter fun j => S j = Kind.plus).card :=
    card_primeFactors_prod_le _ _ fun j hj' => hpp j (by
      rw [(Finset.mem_filter.mp hj').2]; exact fun h' => Kind.noConfusion h')
  have hNm : numPrimeFactors (Nm S m) ≤ (Finset.univ.filter fun j => S j = Kind.minus).card :=
    card_primeFactors_prod_le _ _ fun j hj' => hpp j (by
      rw [(Finset.mem_filter.mp hj').2]; exact fun h' => Kind.noConfusion h')
  have hcount : (Finset.univ.filter fun j => S j = Kind.plus).card +
      (Finset.univ.filter fun j => S j = Kind.minus).card = numS S := by
    rw [numS, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases S j <;> simp
  have hMp0 : Mp S m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj' => (hpp j (by
      rw [(Finset.mem_filter.mp hj').2]; exact fun h' => Kind.noConfusion h')).ne_zero
  have hNm0 : Nm S m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj' => (hpp j (by
      rw [(Finset.mem_filter.mp hj').2]; exact fun h' => Kind.noConfusion h')).ne_zero
  refine ⟨by omega, ?_⟩
  calc numPrimeFactors (Mp S m * Nm S m)
      = ((Mp S m).primeFactors ∪ (Nm S m).primeFactors).card := by
        rw [numPrimeFactors, Nat.primeFactors_mul hMp0 hNm0]
    _ ≤ numPrimeFactors (Mp S m) + numPrimeFactors (Nm S m) := Finset.card_union_le _ _
    _ ≤ numS S := by omega

end TwistedCorrelations.Proof.Sec3
