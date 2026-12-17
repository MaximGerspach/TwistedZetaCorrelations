/-
  Section 4 of the paper, proof of Proposition 4.2 [LemmaD1]:
  `D(T; 𝒮, φ) = M(T; 𝒮, φ)/√(ab) + (non-main part)`.

  `Dterm_split`.  A term of `D` with `wt_𝒮(m) ≠ 0` has prime powers `m_j` on `𝒮±` and
  `m_ℓ = 1` on `𝒮₀`.  If it satisfies `bM = aN` and `MainS`, let `𝓘` (resp. `𝓙`) be the `j ∈ 𝒮₊`
  (resp. `𝒮₋`) with `(m_j, ab) = 1`.  The other entries of `𝒮₊` are powers of primes dividing
  `a`, those of `𝒮₋` powers of primes dividing `b`, so `bM = aN` forces
  `∏_{𝒮₊ \ 𝓘} m = a`, `∏_{𝒮₋ \ 𝓙} m = b` and `∏_𝓘 m = ∏_𝓙 m` (compare `a`-parts, `b`-parts and
  the rest).  This is exactly the term of `M(T; 𝒮, φ)` (2apr.6) for `(𝓘, 𝓙)`; conversely, a
  non-zero term of `M` for `(𝓘, 𝓙)` has this form, and `(𝓘, 𝓙)` is determined by `m`.  The
  weights agree: `∏_{𝒮±} Λ(m_j)/√m_j = (∏_{𝒮± \ (𝓘∪𝓙)} Λ(m_j)) (∏_{𝓘∪𝓙} Λ(m_j)/√m_j)/√(ab)`.
  All sums over `m` are finite (`ψ(X_𝒮(m)) ≠ 0` gives `m_j ≤ T^σ`).

  `nonmain_reindex`: `m ↦ (m|_{𝒮₊}, m|_{𝒮₋})` is injective on the `m` with `wt_𝒮(m) ≠ 0`, and
  `‖wt_𝒮(m)‖ = ∏ Λ(m_i) ∏ Λ(m_j)/√(MN)`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec4.Defs
import LeanAI.TwistedCorrelations.Proof.Sec3.Prop37
import LeanAI.TwistedCorrelations.Proof.Sec3.Group

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec4

namespace DSplitAux

/-- `wt_𝒮(m) = ∏_{𝒮±} Λ(m_j)/√m_j` when `m = 1` on `𝒮₀`. -/
lemma wt_eq_prod {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (h0 : ∀ j, S j = Kind.zero → m j = 1) :
    wt S m = ((∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero),
      vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ) := by
  rw [wt, Complex.ofReal_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hS : S j <;> simp [wt1, hS, h0 j]

/-- `𝒮± \ (𝓘 ∪ 𝓙) = (𝒮₊ \ 𝓘) ∪ (𝒮₋ \ 𝓙)`. -/
lemma sdiff_eq_union {n : ℕ} {S : Fin n → Kind} {I J : Finset (Fin n)}
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) :
    Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J) =
      (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
        (Finset.univ.filter (fun j => S j = Kind.minus) \ J) := by
  ext j
  have h1 : S j = Kind.minus → j ∉ I := fun h hj => by
    have := hI j hj; rw [h] at this; exact Kind.noConfusion this
  have h2 : S j = Kind.plus → j ∉ J := fun h hj => by
    have := hJ j hj; rw [h] at this; exact Kind.noConfusion this
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases hS : S j <;> simp_all

lemma disj_sdiff {n : ℕ} (S : Fin n → Kind) (I J : Finset (Fin n)) :
    Disjoint (Finset.univ.filter (fun i => S i = Kind.plus) \ I)
      (Finset.univ.filter (fun j => S j = Kind.minus) \ J) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [h1.1] at h2
  exact Kind.noConfusion h2.1

/-- The weights of `M(T; 𝒮, φ)` and of `D(T; 𝒮, φ)` agree up to `√(ab)`. -/
lemma Mweight_eq {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} {I J : Finset (Fin n)} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    (hP : (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a)
    (hQ : (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b)
    (h0 : ∀ j, S j = Kind.zero → m j = 1) :
    (∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J),
        ((vonMangoldt (m j) : ℝ) : ℂ)) *
      (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) =
    (Real.sqrt ((a : ℝ) * b) : ℂ) * wt S m := by
  set D := Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J) with hD
  have hsub : I ∪ J ⊆ Finset.univ.filter (fun j => S j ≠ Kind.zero) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_union.1 hj with h | h
    · rw [hI j h]; exact Kind.noConfusion
    · rw [hJ j h]; exact Kind.noConfusion
  have hprod : (∏ j ∈ D, m j) = a * b := by
    rw [hD, sdiff_eq_union hI hJ, Finset.prod_union (disj_sdiff S I J), hP, hQ]
  have hsq : ∏ j ∈ D, Real.sqrt (m j) = Real.sqrt ((a : ℝ) * b) := by
    rw [← Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _), ← Nat.cast_prod, hprod]
    push_cast; rfl
  have hab : Real.sqrt ((a : ℝ) * b) ≠ 0 := by
    have : (0 : ℝ) < a * b := by positivity
    exact (Real.sqrt_pos.2 this).ne'
  rw [wt_eq_prod h0, ← Finset.prod_sdiff hsub, ← hD, ← Complex.ofReal_prod, ← Complex.ofReal_prod,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Finset.prod_div_distrib (s := D), hsq]
  field_simp
/-- Counting. -/
lemma card_filter_subtype {n : ℕ} (S : Fin n → Kind) (k : Kind) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun i : {j // S j = k} => P i).card =
      (Finset.univ.filter fun j => S j = k ∧ P j).card := by
  refine Finset.card_bij (fun i _ => (i : Fin n)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i.2, hi⟩
  · intro i _ j _ h
    exact Subtype.ext h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j, hj.1⟩, by simp [hj.2], rfl⟩

/-- A prime power not coprime to `ab` but coprime to `b` is a power of a prime dividing `a`. -/
lemma coprime_of_primePow {y a b : ℕ} (hy : IsPrimePow y) (h1 : ¬ Nat.Coprime y (a * b))
    (h2 : Nat.Coprime y b) {x : ℕ} (hx : Nat.Coprime a x) : Nat.Coprime y x := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hy
  rw [Nat.coprime_pow_left_iff hk] at h1 h2 ⊢
  rw [Nat.Prime.coprime_iff_not_dvd hp, not_not] at h1
  rw [Nat.Prime.coprime_iff_not_dvd hp] at h2
  have hpa : p ∣ a := ((Nat.Prime.dvd_mul hp).1 h1).resolve_right h2
  exact Nat.Coprime.coprime_dvd_left hpa hx


lemma wt_ne_zero_pp {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : wt S m ≠ 0) :
    ∀ j, S j ≠ Kind.zero → IsPrimePow (m j) := by
  intro j hj
  have hj' : wt1 (S j) (m j) ≠ 0 := Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)
  rw [← vonMangoldt_ne_zero_iff]
  intro h0
  apply hj'
  cases hS : S j with
  | plus => simp [wt1, h0]
  | minus => simp [wt1, h0]
  | zero => exact absurd hS hj

lemma Mp_split {n : ℕ} {S : Fin n → Kind} (m : Fin n → ℕ) {I : Finset (Fin n)}
    (hI : ∀ i ∈ I, S i = Kind.plus) :
    Mp S m = (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) * ∏ i ∈ I, m i := by
  rw [Mp, Finset.prod_sdiff]
  intro i hi
  simp [hI i hi]

lemma Nm_split {n : ℕ} {S : Fin n → Kind} (m : Fin n → ℕ) {J : Finset (Fin n)}
    (hJ : ∀ j ∈ J, S j = Kind.minus) :
    Nm S m = (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) * ∏ j ∈ J, m j := by
  rw [Nm, Finset.prod_sdiff]
  intro j hj
  simp [hJ j hj]

/-- `𝓘 = {i ∈ 𝒮₊ : (m_i, ab) = 1}`. -/
def I0 {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) (a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => S i = Kind.plus ∧ Nat.Coprime (m i) (a * b)

/-- `𝓙 = {j ∈ 𝒮₋ : (m_j, ab) = 1}`. -/
def J0 {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) (a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j => S j = Kind.minus ∧ Nat.Coprime (m j) (a * b)

/-- For `m` with prime powers on `𝒮±` and `1` on `𝒮₀`, the pair `(𝓘, 𝓙)` contributes to
`M(T; 𝒮, φ)` iff it is `(I0, J0)` and `bM = aN` holds in a main configuration. -/
lemma main_iff {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (h0 : ∀ j, S j = Kind.zero → m j = 1)
    (hpp : ∀ j, S j ≠ Kind.zero → IsPrimePow (m j)) (I J : Finset (Fin n)) :
    (((∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card) ∧
      ((∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
        (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b ∧
        (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
        (∏ i ∈ I, m i) = (∏ j ∈ J, m j) ∧
        (∀ j, S j = Kind.zero → m j = 1))) ↔
    (I = I0 S m a b ∧ J = J0 S m a b ∧ (b * Mp S m = a * Nm S m ∧ MainS a b S m)) := by
  have hpl : ∀ i, S i = Kind.plus → IsPrimePow (m i) := fun i h =>
    hpp i (by rw [h]; exact Kind.noConfusion)
  have hmi : ∀ j, S j = Kind.minus → IsPrimePow (m j) := fun j h =>
    hpp j (by rw [h]; exact Kind.noConfusion)
  constructor
  · rintro ⟨⟨hI, hJ, hcard⟩, hP, hQ, hcop, hUV, -⟩
    have hI0 : I = I0 S m a b := by
      ext i
      simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        exact ⟨hI i hi, hcop i (Finset.mem_union_left _ hi)⟩
      · rintro ⟨hSi, hc⟩
        by_contra hi
        have hdvd : m i ∣ a := hP ▸ Finset.dvd_prod_of_mem m (by simp [hSi, hi])
        exact (hpl i hSi).ne_one
          (Nat.Coprime.eq_one_of_dvd (Nat.coprime_mul_iff_right.1 hc).1 hdvd)
    have hJ0 : J = J0 S m a b := by
      ext j
      simp only [J0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨hJ j hj, hcop j (Finset.mem_union_right _ hj)⟩
      · rintro ⟨hSj, hc⟩
        by_contra hj
        have hdvd : m j ∣ b := hQ ▸ Finset.dvd_prod_of_mem m (by simp [hSj, hj])
        exact (hmi j hSj).ne_one
          (Nat.Coprime.eq_one_of_dvd (Nat.coprime_mul_iff_right.1 hc).2 hdvd)
    refine ⟨hI0, hJ0, ?_, ?_⟩
    · rw [Mp_split m hI, Nm_split m hJ, hP, hQ, hUV]; ring
    · refine ⟨?_, ?_, ?_⟩
      · rw [card_filter_subtype S Kind.plus (fun j => Nat.Coprime (m j) (a * b)),
          card_filter_subtype S Kind.minus (fun j => Nat.Coprime (m j) (a * b))]
        change (I0 S m a b).card = (J0 S m a b).card
        rw [← hI0, ← hJ0, hcard]
      · rintro ⟨i, hSi⟩
        by_cases hi : i ∈ I
        · exact (Nat.coprime_mul_iff_right.1 (hcop i (Finset.mem_union_left _ hi))).2
        · have hdvd : m i ∣ a := hP ▸ Finset.dvd_prod_of_mem m (by simp [hSi, hi])
          exact Nat.Coprime.coprime_dvd_left hdvd hab
      · rintro ⟨j, hSj⟩
        by_cases hj : j ∈ J
        · exact (Nat.coprime_mul_iff_right.1 (hcop j (Finset.mem_union_right _ hj))).1
        · have hdvd : m j ∣ b := hQ ▸ Finset.dvd_prod_of_mem m (by simp [hSj, hj])
          exact Nat.Coprime.coprime_dvd_left hdvd hab.symm
  · rintro ⟨rfl, rfl, hE, hcard, hb', ha'⟩
    have hI : ∀ i ∈ I0 S m a b, S i = Kind.plus := fun i hi => (Finset.mem_filter.1 hi).2.1
    have hJ : ∀ j ∈ J0 S m a b, S j = Kind.minus := fun j hj => (Finset.mem_filter.1 hj).2.1
    have hmemP : ∀ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I0 S m a b,
        S i = Kind.plus ∧ ¬ Nat.Coprime (m i) (a * b) := by
      intro i hi
      simp only [I0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨hi.1, fun h => hi.2 ⟨hi.1, h⟩⟩
    have hmemQ : ∀ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J0 S m a b,
        S j = Kind.minus ∧ ¬ Nat.Coprime (m j) (a * b) := by
      intro j hj
      simp only [J0, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨hj.1, fun h => hj.2 ⟨hj.1, h⟩⟩
    set P := ∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I0 S m a b, m i with hPdef
    set Q := ∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J0 S m a b, m j with hQdef
    set U := ∏ i ∈ I0 S m a b, m i with hUdef
    set V := ∏ j ∈ J0 S m a b, m j with hVdef
    have hE' : b * (P * U) = a * (Q * V) := by
      rw [← Mp_split m hI, ← Nm_split m hJ]; exact hE
    have hUab : Nat.Coprime U (a * b) :=
      Nat.Coprime.prod_left fun i hi => (Finset.mem_filter.1 hi).2.2
    have hVab : Nat.Coprime V (a * b) :=
      Nat.Coprime.prod_left fun j hj => (Finset.mem_filter.1 hj).2.2
    have hPb : Nat.Coprime P b :=
      Nat.Coprime.prod_left fun i hi => hb' ⟨i, (hmemP i hi).1⟩
    have hQa : Nat.Coprime Q a :=
      Nat.Coprime.prod_left fun j hj => ha' ⟨j, (hmemQ j hj).1⟩
    have hPQV : Nat.Coprime P (Q * V) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      refine coprime_of_primePow (hpl i (hmemP i hi).1) (hmemP i hi).2
        (hb' ⟨i, (hmemP i hi).1⟩) ?_
      exact Nat.Coprime.mul_right hQa.symm (Nat.coprime_mul_iff_right.1 hVab).1.symm
    have hQPU : Nat.Coprime Q (P * U) := by
      refine Nat.Coprime.prod_left fun j hj => ?_
      refine coprime_of_primePow (a := b) (b := a) (hmi j (hmemQ j hj).1)
        (by rw [mul_comm]; exact (hmemQ j hj).2) (ha' ⟨j, (hmemQ j hj).1⟩) ?_
      exact Nat.Coprime.mul_right hPb.symm (Nat.coprime_mul_iff_right.1 hUab).2.symm
    have hPa : P = a := by
      apply Nat.dvd_antisymm
      · exact hPQV.dvd_of_dvd_mul_right ⟨b * U, by rw [← hE']; ring⟩
      · have hc : Nat.Coprime a (b * U) :=
          Nat.Coprime.mul_right hab (Nat.coprime_mul_iff_right.1 hUab).1.symm
        exact hc.dvd_of_dvd_mul_left ⟨Q * V, by rw [← hE']; ring⟩
    have hQb : Q = b := by
      apply Nat.dvd_antisymm
      · exact hQPU.dvd_of_dvd_mul_right ⟨a * V, by rw [hE']; ring⟩
      · have hc : Nat.Coprime b (a * V) :=
          Nat.Coprime.mul_right hab.symm (Nat.coprime_mul_iff_right.1 hVab).2.symm
        exact hc.dvd_of_dvd_mul_left ⟨P * U, by rw [hE']; ring⟩
    have hUV : U = V := by
      rw [hPa, hQb] at hE'
      have hpos : 0 < a * b := Nat.mul_pos ha hb
      exact Nat.eq_of_mul_eq_mul_left hpos (by linarith [hE'])
    refine ⟨⟨hI, hJ, ?_⟩, hPa, hQb, ?_, hUV, h0⟩
    · rw [card_filter_subtype S Kind.plus (fun j => Nat.Coprime (m j) (a * b)),
        card_filter_subtype S Kind.minus (fun j => Nat.Coprime (m j) (a * b))] at hcard
      exact hcard
    · intro j hj
      rcases Finset.mem_union.1 hj with h | h
      · exact (Finset.mem_filter.1 h).2.2
      · exact (Finset.mem_filter.1 h).2.2

/-- One term of `M(T; 𝒮, φ)`, for the pair `(𝓘, 𝓙)` and `m`. -/
lemma term_eq {n : ℕ} {T : ℝ} {ψ : (Fin n → ℝ) → ℂ} {S : Fin n → Kind} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (I J : Finset (Fin n))
    (m : Fin n → ℕ) :
    (if (∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card then
      (if (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
            (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b ∧
            (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
            (∏ i ∈ I, m i) = (∏ j ∈ J, m j) ∧
            (∀ j, S j = Kind.zero → m j = 1) then
          (∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J),
              ((vonMangoldt (m j) : ℝ) : ℂ)) *
            (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
        else 0)
    else 0) =
    (Real.sqrt ((a : ℝ) * b) : ℂ) *
      (if I = I0 S m a b ∧ J = J0 S m a b ∧ (b * Mp S m = a * Nm S m ∧ MainS a b S m) then
        wt S m * ψ (X T S m) else 0) := by
  rw [← ite_and]
  by_cases hF : wt S m * ψ (X T S m) = 0
  · rw [hF, ite_self, mul_zero]
    split_ifs with h
    · obtain ⟨⟨hI, hJ, -⟩, hP, hQ, -, -, h0⟩ := h
      rw [Mweight_eq ha hb hI hJ hP hQ h0, mul_assoc, hF, mul_zero]
    · rfl
  · have hw : wt S m ≠ 0 := left_ne_zero_of_mul hF
    have hiff := main_iff ha hb hab (Sec3.Prop37Aux.wt_ne_zero_one hw) (wt_ne_zero_pp hw) I J
    split_ifs with h1 h2 h2
    · obtain ⟨⟨hI, hJ, -⟩, hP, hQ, -, -, h0⟩ := h1
      rw [Mweight_eq ha hb hI hJ hP hQ h0, mul_assoc]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rw [mul_zero]

lemma ite_tsum {α : Type*} (c : Prop) [Decidable c] (h : α → ℂ) :
    (if c then ∑' m, h m else 0) = ∑' m, if c then h m else 0 := by
  split_ifs <;> simp

lemma sum_tsum_swap {n : ℕ} (s : Finset (Fin n → ℕ))
    (k : Finset (Fin n) → Finset (Fin n) → (Fin n → ℕ) → ℂ)
    (hk : ∀ I J, ∀ m ∉ s, k I J m = 0) :
    (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), ∑' m, k I J m) =
      ∑ m ∈ s, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), k I J m := by
  calc (∑ I : Finset (Fin n), ∑ J : Finset (Fin n), ∑' m, k I J m)
      = ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), ∑ m ∈ s, k I J m :=
        Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => tsum_eq_sum (hk I J)
    _ = ∑ I : Finset (Fin n), ∑ m ∈ s, ∑ J : Finset (Fin n), k I J m :=
        Finset.sum_congr rfl fun I _ => Finset.sum_comm
    _ = ∑ m ∈ s, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), k I J m := Finset.sum_comm

lemma sum_sum_ite {n : ℕ} (I₀ J₀ : Finset (Fin n)) (p : Prop) [Decidable p] (k x : ℂ) :
    (∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      k * (if I = I₀ ∧ J = J₀ ∧ p then x else 0)) = k * (if p then x else 0) := by
  rw [Finset.sum_eq_single I₀, Finset.sum_eq_single J₀]
  · simp
  · intro J _ hJ; simp [hJ]
  · simp
  · intro I _ hI
    exact Finset.sum_eq_zero fun J _ => by simp [hI]
  · simp

lemma prod_subtype_eq {n : ℕ} {M : Type*} [CommMonoid M] (S : Fin n → Kind) (k : Kind)
    (f : Fin n → M) :
    ∏ j ∈ Finset.univ.filter (fun j => S j = k), f j = ∏ i : {j // S j = k}, f i :=
  Finset.prod_subtype _ (fun j => by simp) f

/-- `∏_j u(S j, m j) = ∏_{𝒮₊} Λ(m_i) ∏_{𝒮₋} Λ(m_j)` when `m = 1` on `𝒮₀`. -/
lemma prod_u_eq {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (h0 : ∀ j, S j = Kind.zero → m j = 1) :
    ∏ j, Sec3.GroupAux.u (S j) (m j) =
      (∏ i : {j // S j = Kind.plus}, vonMangoldt (m i)) *
        ∏ j : {j // S j = Kind.minus}, vonMangoldt (m j) := by
  rw [← prod_subtype_eq S Kind.plus (fun j => vonMangoldt (m j)),
    ← prod_subtype_eq S Kind.minus (fun j => vonMangoldt (m j)), Finset.prod_filter,
    Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hS : S j with
  | zero => simp [Sec3.GroupAux.u, h0 j hS]
  | _ => simp [Sec3.GroupAux.u]


end DSplitAux

open DSplitAux in
/-- `D(T; 𝒮, φ) = M(T; 𝒮, φ)/√(ab)` plus the non-main configurations. -/
theorem Dterm_split {n : ℕ} {T σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (S : Fin n → Kind) :
    Dterm T a b ψ S = Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ) +
      ((-1 / Real.log T : ℝ) : ℂ) ^ numS S * ∑' m : Fin n → ℕ,
        if b * Mp S m = a * Nm S m ∧ ¬ MainS a b S m then wt S m * ψ (X T S m) else 0 := by
  set s : Finset (Fin n → ℕ) :=
    Fintype.piFinset fun _ => Finset.range (Expand2.bound T σ 0 + 2) with hs_def
  have hF : ∀ m ∉ s, wt S m * ψ (X T S m) = 0 := fun m hm =>
    Sec3.Prop37Aux.wt_mul_psi_eq_zero le_rfl hT hs S hm
  have hsab : (Real.sqrt ((a : ℝ) * b) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < a * b := by positivity
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 this).ne'
  rw [Dterm, Mterm]
  simp only [ite_tsum]
  simp only [term_eq ha hb hab]
  rw [sum_tsum_swap s]
  · simp only [sum_sum_ite]
    rw [tsum_eq_sum (s := s), tsum_eq_sum (s := s), ← Finset.mul_sum, mul_div_assoc,
      mul_div_cancel_left₀ _ hsab, ← mul_add, ← Finset.sum_add_distrib]
    · congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hE : b * Mp S m = a * Nm S m <;> by_cases hM : MainS a b S m <;> simp [hE, hM]
    · intro m hm; simp [hF m hm]
    · intro m hm; simp [hF m hm]
  · intro I J m hm; simp [hF m hm]


open DSplitAux in
/-- The non-main part of `D(T; 𝒮, φ)` as a sum over `(m|_{𝒮₊}, m|_{𝒮₋})`. -/
theorem nonmain_reindex {n : ℕ} (a b : ℕ) (S : Fin n → Kind) (X : ℝ) (B : ℕ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (B + 1)),
      (if b * Mp S m = a * Nm S m ∧ ((Mp S m * Nm S m : ℕ) : ℝ) ≤ X ∧ ¬ MainS a b S m then
        ‖wt S m‖ else 0) ≤
    ∑ x ∈ Fintype.piFinset (fun _ : {j // S j = Kind.plus} => Finset.Icc 1 B),
      ∑ y ∈ Fintype.piFinset (fun _ : {j // S j = Kind.minus} => Finset.Icc 1 B),
        (if b * ∏ i, x i = a * ∏ j, y j ∧ (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ X ∧
            ¬ MainCfg a b x y then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
            Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
        else 0) := by
  refine le_trans (le_of_eq (Finset.sum_filter_ne_zero _).symm)
    (le_trans ?_ (le_of_eq (Finset.sum_product' _ _ _)))
  have hwt : ∀ m ∈ (Fintype.piFinset (fun _ : Fin n => Finset.range (B + 1))).filter
      (fun m => (if b * Mp S m = a * Nm S m ∧ ((Mp S m * Nm S m : ℕ) : ℝ) ≤ X ∧
        ¬ MainS a b S m then ‖wt S m‖ else 0) ≠ 0),
      (b * Mp S m = a * Nm S m ∧ ((Mp S m * Nm S m : ℕ) : ℝ) ≤ X ∧ ¬ MainS a b S m) ∧
        wt S m ≠ 0 := by
    intro m hm
    have hne := (Finset.mem_filter.1 hm).2
    by_cases hc : b * Mp S m = a * Nm S m ∧ ((Mp S m * Nm S m : ℕ) : ℝ) ≤ X ∧ ¬ MainS a b S m
    · refine ⟨hc, fun h => hne ?_⟩
      simp [h]
    · exact absurd (ite_eq_right hc) hne
  refine Finset.sum_le_sum_of_injOn
    (fun m => ((fun i : {j // S j = Kind.plus} => m i), (fun j : {j // S j = Kind.minus} => m j)))
    ?_ ?_ ?_ ?_
  · intro m₁ hm₁ m₂ hm₂ h
    have h₁ := Sec3.Prop37Aux.wt_ne_zero_one (hwt m₁ hm₁).2
    have h₂ := Sec3.Prop37Aux.wt_ne_zero_one (hwt m₂ hm₂).2
    simp only [Prod.mk.injEq] at h
    funext j
    cases hS : S j with
    | plus => exact congrFun h.1 ⟨j, hS⟩
    | minus => exact congrFun h.2 ⟨j, hS⟩
    | zero => rw [h₁ j hS, h₂ j hS]
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    have hw := (hwt m hm).2
    have hB := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hm).1
    have hpos := Sec3.Prop37Aux.wt_ne_zero_pos hw
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun i => ⟨hpos i (by rw [i.2]; exact Kind.noConfusion), ?_⟩,
      fun j => ⟨hpos j (by rw [j.2]; exact Kind.noConfusion), ?_⟩⟩
    · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (hB i))
    · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (hB j))
  · intro m hm
    obtain ⟨hc, hw⟩ := hwt m hm
    have h0 := Sec3.Prop37Aux.wt_ne_zero_one hw
    have hMp : Mp S m = ∏ i : {j // S j = Kind.plus}, m i := prod_subtype_eq S _ _
    have hNm : Nm S m = ∏ j : {j // S j = Kind.minus}, m j := prod_subtype_eq S _ _
    rw [ite_eq_left hc]
    rw [hMp, hNm] at hc
    unfold MainS at hc
    dsimp only
    rw [ite_eq_left hc, Sec3.GroupAux.norm_wt, prod_u_eq h0, hMp, hNm]
    push_cast
    rfl
  · intro p _ _
    split_ifs
    · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
        (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
    · exact le_rfl

end TwistedCorrelations.Proof.Sec4
