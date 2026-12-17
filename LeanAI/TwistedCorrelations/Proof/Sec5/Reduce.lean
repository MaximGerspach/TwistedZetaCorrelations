/-
  Section 5 of the paper, proof of Lemma 5.1 [LemmaMT.1]: reduction to distinct primes, then
  to all `n`.

  On the support, `ψ(X_𝒮(m)) ≠ 0` gives `Σ_{𝓘∪𝓙} log m_j ≤ σ log T ≤ 2 log T`, so
  `∏_𝓘 m = ∏_𝓙 m ≤ T` and all `m_j ≤ T`.
  * By [RS1, Lemma 3.8] (`RS_Lemma3_8 u 1`, after `𝓘 ≃ Fin u`, `𝓙 ≃ Fin u`), the tuples
    `(m_i)_{i∈𝓘}` that are not `u` distinct primes contribute `≪ M (log T)^{2u-2}`.
  * If `(m_i)_{i∈𝓘} = (p_i)` are distinct primes and `∏_𝓘 m = ∏_𝓙 m` with prime powers on `𝓙`,
    then `m_{σ(i)} = p_i` for exactly one bijection `σ : 𝓘 → 𝓙`; the weight is
    `∏_i (log p_i)²/p_i` and `X_𝒮(m) = X̃_{𝒮,σ}(y, m₀)` with `y_i = log p_i/log T`.
  * Removing the conditions on the `n_i` in `Σ_σ Σ_{n : 𝓘 → [1,T]} ∏ Λ(n_i)²/n_i ψ(X̃(log n/log T))`
    (distinct primes coprime to `ab`) costs `≪ M (log T)^{2u-2}`: higher prime powers
    (`Σ_{p, k ≥ 2} Λ(p^k)²/p^k < ∞`), repeated primes (`Σ_p (log p)⁴/p² < ∞`), and primes
    dividing `ab` (at most `ω(ab) ≤ n` primes, each with `(log p)²/p ≤ 1`), the other
    variables giving `Σ_{n ≤ T} Λ(n)²/n ≪ (log T)²` each.  (The paper removes the coprimality
    first; the cost is the same.)
-/
import LeanAI.TwistedCorrelations.Proof.Sec5.Defs
import LeanAI.TwistedCorrelations.Proof.RudnickSarnak
import Zeta23.Chebyshev

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5.ReduceAux

variable {n : ℕ}

/-- `m` equal to `x` on `I`, to `z` on `J` and to `m₀` elsewhere. -/
def glue (I J : Finset (Fin n)) (m₀ : Fin n → ℕ) (x : I → ℕ) (z : J → ℕ) : Fin n → ℕ :=
  fun ℓ => if h : ℓ ∈ I then x ⟨ℓ, h⟩ else if h' : ℓ ∈ J then z ⟨ℓ, h'⟩ else m₀ ℓ

section glue
variable {I J : Finset (Fin n)} {m₀ : Fin n → ℕ} {x : I → ℕ} {z : J → ℕ}

lemma glue_I (i : I) : glue I J m₀ x z i = x i := by
  simp [glue, i.2]

lemma glue_J (hIJ : Disjoint I J) (j : J) : glue I J m₀ x z j = z j := by
  have : (j : Fin n) ∉ I := Finset.disjoint_right.1 hIJ j.2
  simp [glue, this, j.2]

lemma glue_off {ℓ : Fin n} (h : ℓ ∉ I ∪ J) : glue I J m₀ x z ℓ = m₀ ℓ := by
  rw [Finset.mem_union, not_or] at h
  simp [glue, h.1, h.2]

lemma prod_I_glue {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ ℓ ∈ I, f (glue I J m₀ x z ℓ) = ∏ i, f (x i) := by
  rw [← Finset.prod_coe_sort]; simp only [glue_I]

lemma prod_J_glue (hIJ : Disjoint I J) {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ ℓ ∈ J, f (glue I J m₀ x z ℓ) = ∏ j, f (z j) := by
  rw [← Finset.prod_coe_sort]; simp only [glue_J hIJ]

lemma glue_inj (hIJ : Disjoint I J) {x x' : I → ℕ} {z z' : J → ℕ}
    (h : glue I J m₀ x z = glue I J m₀ x' z') : x = x' ∧ z = z' := by
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · have := congr_fun h i; rwa [glue_I, glue_I] at this
  · have := congr_fun h j; rwa [glue_J hIJ, glue_J hIJ] at this

end glue

lemma disjoint_of_labels {S : Fin n → Kind} {I J : Finset (Fin n)}
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) : Disjoint I J :=
  Finset.disjoint_left.2 fun j hjI hjJ => by
    have := (hI j hjI).symm.trans (hJ j hjJ); cases this

/-- The summand of `inner`. -/
def Fm (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind)
    (I J : Finset (Fin n)) (m₀ : Fin n → ℕ) (m : Fin n → ℕ) : ℂ :=
  if (∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
      (∏ i ∈ I, m i) = (∏ j ∈ J, m j) then
    (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
  else 0

lemma inner_eq (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind)
    (I J : Finset (Fin n)) (m₀ : Fin n → ℕ) :
    inner T a b ψ S I J m₀ = ∑' m, Fm T a b ψ S I J m₀ m := rfl

section support
variable {T σ : ℝ} {a b : ℕ} {ψ : (Fin n → ℝ) → ℂ} {S : Fin n → Kind} {I J : Finset (Fin n)}
  {m₀ : Fin n → ℕ}

/-- Support: a nonzero term of `inner` has `m = m₀` off `𝓘 ∪ 𝓙` and `1 ≤ m_j ≤ T` on `𝓘 ∪ 𝓙`. -/
lemma le_of_Fm_ne_zero (hT : 1 < T) (hσ : σ ≤ 2) (hψ : SuppIn σ ψ)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) {m : Fin n → ℕ}
    (hm : Fm T a b ψ S I J m₀ m ≠ 0) :
    (∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ ∀ j ∈ I ∪ J, 1 ≤ m j ∧ m j ≤ ⌊T⌋₊ := by
  unfold Fm at hm
  split_ifs at hm with hc
  swap
  · exact absurd rfl hm
  obtain ⟨hoff, -, hprod⟩ := hc
  refine ⟨hoff, ?_⟩
  have hIJ : Disjoint I J := disjoint_of_labels hI hJ
  have hw : ∀ j ∈ I ∪ J, vonMangoldt (m j) ≠ 0 := by
    intro j hj h0
    apply hm
    rw [Finset.prod_eq_zero hj (by simp [h0]), zero_mul]
  have hψ0 : ψ (X T S m) ≠ 0 := fun h0 => hm (by rw [h0, mul_zero])
  have hsum := hψ _ hψ0
  have hpos : ∀ j ∈ I ∪ J, 1 ≤ m j := fun j hj =>
    Nat.one_le_iff_ne_zero.2 (fun h0 => hw j hj (by simp [h0]))
  have hposR : ∀ j ∈ I ∪ J, (1 : ℝ) ≤ m j := fun j hj => by exact_mod_cast hpos j hj
  have hL : 0 < Real.log T := Real.log_pos hT
  have habs : ∀ j ∈ I ∪ J, |X T S m j| = Real.log (m j) / Real.log T := by
    intro j hj
    have hlog : 0 ≤ Real.log (m j) / Real.log T :=
      div_nonneg (Real.log_nonneg (hposR j hj)) hL.le
    rcases Finset.mem_union.1 hj with hj' | hj'
    · simp only [X, hI j hj', X1, abs_neg, abs_of_nonneg hlog]
    · simp only [X, hJ j hj', X1, abs_of_nonneg hlog]
  have h1 : ∑ j ∈ I ∪ J, |X T S m j| ≤ ∑ j, |X T S m j| :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => abs_nonneg _)
  rw [Finset.sum_congr rfl habs, ← Finset.sum_div, div_le_iff₀ hL,
    Finset.sum_union hIJ] at h1
  have hlogIJ : ∑ i ∈ I, Real.log (m i) = ∑ j ∈ J, Real.log (m j) := by
    rw [← Real.log_prod (fun i hi => by linarith [hposR i (Finset.mem_union_left _ hi)]),
      ← Real.log_prod (fun i hi => by linarith [hposR i (Finset.mem_union_right _ hi)])]
    congr 1; exact_mod_cast hprod
  have h2 : (∑ j, |X T S m j|) * Real.log T ≤ 2 * Real.log T :=
    mul_le_mul_of_nonneg_right (by linarith) hL.le
  have hI' : ∑ i ∈ I, Real.log (m i) ≤ Real.log T := by linarith
  have hJ' : ∑ i ∈ J, Real.log (m i) ≤ Real.log T := by linarith
  intro j hj
  refine ⟨hpos j hj, Nat.le_floor ?_⟩
  have hlj : Real.log (m j) ≤ Real.log T := by
    rcases Finset.mem_union.1 hj with hj' | hj'
    · refine le_trans (Finset.single_le_sum (fun i hi => Real.log_nonneg
        (hposR i (Finset.mem_union_left _ hi))) hj') hI'
    · refine le_trans (Finset.single_le_sum (fun i hi => Real.log_nonneg
        (hposR i (Finset.mem_union_right _ hi))) hj') hJ'
  exact (Real.log_le_log_iff (by linarith [hposR j hj]) (by linarith)).1 hlj

/-- `inner` as a finite sum over `x : 𝓘 → [1, T]`, `z : 𝓙 → [1, T]`. -/
lemma inner_eq_sum (hT : 1 < T) (hσ : σ ≤ 2) (hψ : SuppIn σ ψ)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) :
    inner T a b ψ S I J m₀ =
      ∑ x ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 ⌊T⌋₊),
        ∑ z ∈ Fintype.piFinset (fun _ : J => Finset.Icc 1 ⌊T⌋₊),
          Fm T a b ψ S I J m₀ (glue I J m₀ x z) := by
  have hIJ := disjoint_of_labels hI hJ
  rw [inner_eq, tsum_eq_sum (s := (Fintype.piFinset (fun _ : I => Finset.Icc 1 ⌊T⌋₊) ×ˢ
      Fintype.piFinset (fun _ : J => Finset.Icc 1 ⌊T⌋₊)).image
        (fun p => glue I J m₀ p.1 p.2)), Finset.sum_image, Finset.sum_product]
  · intro p _ q _ h
    obtain ⟨h1, h2⟩ := glue_inj hIJ h
    exact Prod.ext h1 h2
  · intro m hm
    by_contra hne
    obtain ⟨hoff, hb⟩ := le_of_Fm_ne_zero hT hσ hψ hI hJ hne
    apply hm
    refine Finset.mem_image.2 ⟨(fun i => m i, fun j => m j), ?_, ?_⟩
    · simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun i => hb i (Finset.mem_union_left _ i.2),
        fun j => hb j (Finset.mem_union_right _ j.2)⟩
    · funext ℓ
      by_cases hℓI : ℓ ∈ I
      · simp [glue, hℓI]
      · by_cases hℓJ : ℓ ∈ J
        · simp [glue, hℓI, hℓJ]
        · simp only [glue, hℓI, hℓJ, dite_false]
          exact (hoff ℓ (by simp [hℓI, hℓJ])).symm

end support

lemma squarefree_prod_primes {ι : Type*} [Fintype ι] (x : ι → ℕ) (hx : ∀ i, (x i).Prime)
    (hxi : Function.Injective x) : Squarefree (∏ i, x i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hx i) (hx j)).2 (hxi.ne hij))
  · intro i _; exact (hx i).prime.squarefree

/-- Distinct primes and prime powers with the same product: the prime powers are a
permutation of the primes. -/
lemma exists_equiv_of_prod_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card ι = Fintype.card κ)
    (x : ι → ℕ) (hx : ∀ i, (x i).Prime) (hxi : Function.Injective x)
    (z : κ → ℕ) (hz : ∀ j, IsPrimePow (z j)) (h : ∏ i, x i = ∏ j, z j) :
    ∃ e : ι ≃ κ, ∀ i, z (e i) = x i := by
  classical
  have hsq : Squarefree (∏ j, z j) := h ▸ squarefree_prod_primes x hx hxi
  have hzp : ∀ j, (z j).Prime := fun j =>
    Nat.squarefree_and_prime_pow_iff_prime.1
      ⟨hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)), hz j⟩
  have hzinj : Function.Injective z := by
    intro j₁ j₂ hj
    by_contra hne
    have hd : z j₁ * z j₁ ∣ ∏ j, z j := by
      have := Finset.prod_dvd_prod_of_subset {j₁, j₂} Finset.univ z (Finset.subset_univ _)
      rwa [Finset.prod_pair hne, ← hj] at this
    exact (hzp j₁).one_lt.ne' (Nat.isUnit_iff.1 (hsq _ hd))
  have hmem : ∀ j, ∃ i, x i = z j := by
    intro j
    have hd : z j ∣ ∏ i, x i := h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff (hzp j).prime _).1 hd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq (hzp j) (hx i)).1 hi).symm⟩
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro j₁ j₂ hj; apply hzinj; rw [← hf, ← hf, hj]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard.symm⟩
  refine ⟨(Equiv.ofBijective f hbij).symm, fun i => ?_⟩
  rw [← hf]; congr 1; exact Equiv.ofBijective_apply_symm_apply f hbij i

lemma log_sq_le (k : ℕ) : Real.log k ^ 2 ≤ 4 * k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hs : Real.log √(k : ℝ) ≤ √(k : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_sqrt (by positivity)] at hs
  have h1 : Real.log k ≤ 2 * √(k : ℝ) := by linarith
  calc Real.log k ^ 2 ≤ (2 * √(k : ℝ)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 * k := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num

lemma vonMangoldt_sq_div_le (k : ℕ) : vonMangoldt k ^ 2 / k ≤ 4 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk']
  calc vonMangoldt k ^ 2 ≤ Real.log k ^ 2 :=
        pow_le_pow_left₀ vonMangoldt_nonneg vonMangoldt_le_log 2
    _ ≤ 4 * k := log_sq_le k


section terms
variable {T : ℝ} {a b : ℕ} {ψ : (Fin n → ℝ) → ℂ} {S : Fin n → Kind} {I J : Finset (Fin n)}
  {m₀ : Fin n → ℕ}

lemma Fm_glue (hIJ : Disjoint I J) (x : I → ℕ) (z : J → ℕ) :
    Fm T a b ψ S I J m₀ (glue I J m₀ x z) =
      if (∀ i, Nat.Coprime (x i) (a * b)) ∧ (∀ j, Nat.Coprime (z j) (a * b)) ∧
          ∏ i, x i = ∏ j, z j then
        ((∏ i, ((vonMangoldt (x i) / Real.sqrt (x i) : ℝ) : ℂ)) *
          ∏ j, ((vonMangoldt (z j) / Real.sqrt (z j) : ℝ) : ℂ)) * ψ (X T S (glue I J m₀ x z))
      else 0 := by
  unfold Fm
  have hc : ((∀ j, j ∉ I ∪ J → glue I J m₀ x z j = m₀ j) ∧
      (∀ j ∈ I ∪ J, Nat.Coprime (glue I J m₀ x z j) (a * b)) ∧
      (∏ i ∈ I, glue I J m₀ x z i) = (∏ j ∈ J, glue I J m₀ x z j)) ↔
      ((∀ i, Nat.Coprime (x i) (a * b)) ∧ (∀ j, Nat.Coprime (z j) (a * b)) ∧
          ∏ i, x i = ∏ j, z j) := by
    rw [show (∏ i ∈ I, glue I J m₀ x z i) = ∏ i, x i from prod_I_glue id,
      show (∏ j ∈ J, glue I J m₀ x z j) = ∏ j, z j from prod_J_glue hIJ id]
    constructor
    · rintro ⟨-, hc, hp⟩
      refine ⟨fun i => ?_, fun j => ?_, hp⟩
      · have := hc i (Finset.mem_union_left _ i.2); rwa [glue_I] at this
      · have := hc j (Finset.mem_union_right _ j.2); rwa [glue_J hIJ] at this
    · rintro ⟨hx, hz, hp⟩
      refine ⟨fun j hj => glue_off hj, fun j hj => ?_, hp⟩
      rcases Finset.mem_union.1 hj with hj' | hj'
      · rw [show glue I J m₀ x z j = x ⟨j, hj'⟩ from glue_I ⟨j, hj'⟩]; exact hx _
      · rw [show glue I J m₀ x z j = z ⟨j, hj'⟩ from glue_J hIJ ⟨j, hj'⟩]; exact hz _
  rw [Finset.prod_union hIJ, prod_I_glue (fun k => ((vonMangoldt k / Real.sqrt k : ℝ) : ℂ)),
    prod_J_glue hIJ (fun k => ((vonMangoldt k / Real.sqrt k : ℝ) : ℂ))]
  exact if_congr hc rfl rfl

lemma X_glue_perm (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    (e : I ≃ J) (x : I → ℕ) :
    X T S (glue I J m₀ x (fun j => x (e.symm j))) =
      Xtil T S m₀ e (fun i => Real.log (x i) / Real.log T) := by
  funext ℓ
  by_cases hℓI : ℓ ∈ I
  · simp [X, Xtil, glue, hℓI, hI ℓ hℓI, X1]
  · by_cases hℓJ : ℓ ∈ J
    · simp [X, Xtil, glue, hℓI, hℓJ, hJ ℓ hℓJ, X1]
    · simp [X, Xtil, glue, hℓI, hℓJ]

lemma Fm_glue_perm (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    (e : I ≃ J) (x : I → ℕ) :
    Fm T a b ψ S I J m₀ (glue I J m₀ x (fun j => x (e.symm j))) =
      if ∀ i, Nat.Coprime (x i) (a * b) then
        ((∏ i, vonMangoldt (x i) ^ 2 / x i : ℝ) : ℂ) *
          ψ (Xtil T S m₀ e (fun i => Real.log (x i) / Real.log T))
      else 0 := by
  rw [Fm_glue (disjoint_of_labels hI hJ), X_glue_perm hI hJ]
  have hp : ∏ j, x (e.symm j) = ∏ i, x i := Equiv.prod_comp e.symm x
  have hc : ((∀ i, Nat.Coprime (x i) (a * b)) ∧ (∀ j, Nat.Coprime (x (e.symm j)) (a * b)) ∧
      ∏ i, x i = ∏ j, x (e.symm j)) ↔ ∀ i, Nat.Coprime (x i) (a * b) :=
    ⟨fun h => h.1, fun h => ⟨h, fun j => h _, hp.symm⟩⟩
  refine if_congr hc ?_ rfl
  congr 1
  rw [Equiv.prod_comp e.symm (fun i => ((vonMangoldt (x i) / Real.sqrt (x i) : ℝ) : ℂ)),
    ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_mul_div_comm, ← sq]
  congr 1
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

lemma weight_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → ℕ) (z : κ → ℕ) :
    (∏ i, (vonMangoldt (x i) / Real.sqrt (x i))) * ∏ j, (vonMangoldt (z j) / Real.sqrt (z j)) =
      (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
        Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) := by
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm]
  congr 1
  push_cast
  rw [Real.sqrt_mul (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _),
    Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg _), Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg _)]

lemma norm_Fm_glue_le {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ ξ, ‖ψ ξ‖ ≤ M) (hIJ : Disjoint I J)
    (x : I → ℕ) (z : J → ℕ) :
    ‖Fm T a b ψ S I J m₀ (glue I J m₀ x z)‖ ≤
      M * (if ∏ i, x i = ∏ j, z j then
        (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
          Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) else 0) := by
  rw [Fm_glue hIJ]
  have hnn : 0 ≤ (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
      Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
  split_ifs with h1 h2
  · rw [norm_mul, mul_comm M]
    refine mul_le_mul ?_ (hψM _) (norm_nonneg _) hnn
    rw [← weight_eq, norm_mul, norm_prod, norm_prod]
    refine le_of_eq ?_
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_ <;>
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))]
  · exact absurd h1.2.2 h2
  · simp only [norm_zero]; exact mul_nonneg hM hnn
  · simp

end terms


section mainterms
variable {T : ℝ} {a b : ℕ} {ψ : (Fin n → ℝ) → ℂ} {S : Fin n → Kind} {I J : Finset (Fin n)}
  {m₀ : Fin n → ℕ}

/-- For `x` distinct primes, the sum over `z` is the sum over bijections `σ : 𝓘 → 𝓙`. -/
lemma sum_Fm_of_DP (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    (hcard : Fintype.card I = Fintype.card J) (N : ℕ)
    (x : I → ℕ) (hx : x ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 N))
    (hP : (∀ i, (x i).Prime) ∧ Function.Injective x) :
    ∑ z ∈ Fintype.piFinset (fun _ : J => Finset.Icc 1 N), Fm T a b ψ S I J m₀ (glue I J m₀ x z) =
      ∑ e : I ≃ J, if ∀ i, Nat.Coprime (x i) (a * b) then
        ((∏ i, vonMangoldt (x i) ^ 2 / x i : ℝ) : ℂ) *
          ψ (Xtil T S m₀ e (fun i => Real.log (x i) / Real.log T)) else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun e _ _ => fun j => x (e.symm j)) ?_ ?_ ?_ ?_
  · intro e _ _
    rw [Fintype.mem_piFinset] at hx ⊢
    exact fun j => hx _
  · intro e₁ _ _ e₂ _ _ h
    have : e₁.symm = e₂.symm := Equiv.ext fun j => hP.2 (congr_fun h j)
    rw [← Equiv.symm_symm e₁, this, Equiv.symm_symm]
  · intro z _ hne
    have hne' := hne
    rw [Fm_glue (disjoint_of_labels hI hJ)] at hne'
    split_ifs at hne' with hc
    swap
    · exact absurd rfl hne'
    have hzpp : ∀ j, IsPrimePow (z j) := by
      intro j
      apply vonMangoldt_ne_zero_iff.1
      intro h0
      apply hne'
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0]), mul_zero, zero_mul]
    obtain ⟨e, he⟩ := exists_equiv_of_prod_eq hcard x hP.1 hP.2 z hzpp hc.2.2
    have hz : (fun j => x (e.symm j)) = z := funext fun j => by
      rw [← he, Equiv.apply_symm_apply]
    refine ⟨e, Finset.mem_univ _, ?_, hz⟩
    rw [← Fm_glue_perm hI hJ, hz]
    exact hne
  · intro e _ _
    exact (Fm_glue_perm hI hJ e x).symm

end mainterms

/-- [RS1, Lemma 3.8] (`RS_Lemma3_8 u 1`) for tuples indexed by types of cardinality `u`. -/
lemma RS_reindex (u : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ], Fintype.card ι = u → Fintype.card κ = u →
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊T⌋₊),
      ∑ z ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊T⌋₊),
        (if ∏ i, x i = ∏ j, z j ∧ ¬ ((∀ i, (x i).Prime) ∧ Function.Injective x) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
            Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) else 0) ≤
      C * Real.log T ^ (2 * u - 2) := by
  obtain ⟨C, hC⟩ := RS_Lemma3_8 u 1
  refine ⟨C, fun T hT ι κ _ _ _ _ hι hκ => ?_⟩
  have h := hC T hT
  rw [Real.rpow_one] at h
  refine le_trans (le_of_eq ?_) h
  let eι : ι ≃ Fin u := Fintype.equivFinOfCardEq hι
  let eκ : κ ≃ Fin u := Fintype.equivFinOfCardEq hκ
  refine Finset.sum_equiv (Equiv.arrowCongr eι (Equiv.refl ℕ)) ?_ ?_
  · intro x
    simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun h t => h _, fun h i => by simpa using h (eι i)⟩
  · intro x _
    refine Finset.sum_equiv (Equiv.arrowCongr eκ (Equiv.refl ℕ)) ?_ ?_
    · intro z
      simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl,
        Function.comp_apply, id_eq]
      exact ⟨fun h t => h _, fun h i => by simpa using h (eκ i)⟩
    · intro z _
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      have h1 : ∏ t, x (eι.symm t) = ∏ i, x i := Equiv.prod_comp eι.symm x
      have h2 : ∏ t, z (eκ.symm t) = ∏ j, z j := Equiv.prod_comp eκ.symm z
      have h3 : ∏ t, vonMangoldt (x (eι.symm t)) = ∏ i, vonMangoldt (x i) :=
        Equiv.prod_comp eι.symm (fun i => vonMangoldt (x i))
      have h4 : ∏ t, vonMangoldt (z (eκ.symm t)) = ∏ j, vonMangoldt (z j) :=
        Equiv.prod_comp eκ.symm (fun i => vonMangoldt (z i))
      have h5 : ((∀ i, (x i).Prime) ∧ Function.Injective x) ↔
          ((∀ t, (x (eι.symm t)).Prime) ∧ Function.Injective (fun t => x (eι.symm t))) := by
        refine and_congr ⟨fun h t => h _, fun h i => by simpa using h (eι i)⟩ ?_
        exact (EquivLike.injective_comp eι.symm x).symm
      rw [h1, h2, h3, h4]
      exact if_congr (and_congr Iff.rfl (not_congr h5)) rfl rfl


/-- `Σ_{n ≤ T} Λ(n)²/n ≪ (log T)²`. -/
lemma sum_vonMangoldt_sq_le : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ T : ℝ, 3 ≤ T →
    ∑ k ∈ Finset.Icc 1 ⌊T⌋₊, vonMangoldt k ^ 2 / k ≤ C₀ * Real.log T ^ 2 := by
  obtain ⟨C, hC, h⟩ := Zeta23.Cheb.sum_vonMangoldt_sq_div_eq
  refine ⟨1 / 2 + C, by positivity, fun T hT => ?_⟩
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hT
  have h1 := (abs_le.1 (h T (by linarith))).2
  have hIcc : Finset.Icc 1 ⌊T⌋₊ = Finset.Ioc 0 ⌊T⌋₊ := Finset.Icc_add_one_left_eq_Ioc 0 _
  rw [hIcc]
  have h2 : Real.log T ≤ Real.log T ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hC.le
  linarith

/-- One constrained coordinate (sum `≤ A`) and free coordinates (sum `≤ B` each). -/
lemma sum_bad_coord_le {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) (s : Finset ℕ)
    (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (A B : ℝ)
    (hA : ∑ k ∈ s, (if p k then f k else 0) ≤ A) (hB : ∑ k ∈ s, f k ≤ B) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => s), (if p (x i₀) then ∏ i, f (x i) else 0) ≤
      A * B ^ (Fintype.card ι - 1) := by
  let g : ι → ℕ → ℝ := fun i k => if i = i₀ then (if p k then f k else 0) else f k
  have hg : ∀ x : ι → ℕ, (if p (x i₀) then ∏ i, f (x i) else 0) = ∏ i, g i (x i) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun i => g i (x i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i => f (x i)) (Finset.mem_univ i₀)]
    have : ∏ i ∈ Finset.univ.erase i₀, g i (x i) = ∏ i ∈ Finset.univ.erase i₀, f (x i) :=
      Finset.prod_congr rfl fun i hi => by simp [g, Finset.ne_of_mem_erase hi]
    rw [this]
    simp only [g, ↓reduceIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun x _ => hg x, Finset.sum_prod_piFinset,
    ← Finset.mul_prod_erase Finset.univ (fun i => ∑ k ∈ s, g i k) (Finset.mem_univ i₀)]
  have h2 : ∏ i ∈ Finset.univ.erase i₀, ∑ k ∈ s, g i k =
      (∑ k ∈ s, f k) ^ (Fintype.card ι - 1) := by
    rw [Finset.prod_congr rfl fun i hi =>
      (by simp [g, Finset.ne_of_mem_erase hi] : ∑ k ∈ s, g i k = ∑ k ∈ s, f k),
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hg0 : ∑ k ∈ s, g i₀ k = ∑ k ∈ s, (if p k then f k else 0) := by simp [g]
  rw [h2, hg0]
  have hS0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg fun k _ => hf k
  have hA0 : 0 ≤ ∑ k ∈ s, (if p k then f k else 0) :=
    Finset.sum_nonneg fun k _ => by split_ifs; exacts [hf k, le_refl 0]
  exact mul_le_mul hA (pow_le_pow_left₀ hS0 hB _) (pow_nonneg hS0 _) (hA0.trans hA)

/-- `Σ_{p | ab} (log p)²/p ≤ 4 ω(ab) ≤ 4n`. -/
lemma sum_prime_dvd_le (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : numPrimeFactors a + numPrimeFactors b ≤ n) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (if k.Prime ∧ k ∣ a * b then vonMangoldt k ^ 2 / k else 0) ≤
      4 * n := by
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.Prime ∧ k ∣ a * b), (4 : ℝ) :=
        Finset.sum_le_sum fun k _ => vonMangoldt_sq_div_le k
    _ = 4 * ((Finset.Icc 1 N).filter (fun k => k.Prime ∧ k ∣ a * b)).card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ 4 * n := by
      gcongr
      have h1 : (Finset.Icc 1 N).filter (fun k => k.Prime ∧ k ∣ a * b) ⊆ (a * b).primeFactors := by
        intro k hk
        rw [Finset.mem_filter] at hk
        exact Nat.mem_primeFactors.2 ⟨hk.2.1, hk.2.2, by positivity⟩
      have h2 := Finset.card_le_card h1
      rw [Nat.primeFactors_mul ha.ne' hb.ne'] at h2
      have h3 := Finset.card_union_le a.primeFactors b.primeFactors
      unfold numPrimeFactors at hab
      exact_mod_cast (h2.trans h3).trans hab

/-- The tuples `x` that are not distinct primes, with weight `∏ Λ(x_i)²/x_i`, are part of the
sum of [RS1, Lemma 3.8] (take `z = x ∘ σ⁻¹`). -/
lemma diag_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e₀ : ι ≃ κ) (N : ℕ) (x : ι → ℕ)
    (hx : x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 N)) :
    (if (∀ i, (x i).Prime) ∧ Function.Injective x then 0
      else ∏ i, vonMangoldt (x i) ^ 2 / x i) ≤
      ∑ z ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 N),
        (if ∏ i, x i = ∏ j, z j ∧ ¬ ((∀ i, (x i).Prime) ∧ Function.Injective x) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
            Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) else 0) := by
  have hz : (fun j => x (e₀.symm j)) ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 N) := by
    rw [Fintype.mem_piFinset] at hx ⊢; exact fun j => hx _
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun z _ => ?_) hz)
  · have hp : ∏ j, x (e₀.symm j) = ∏ i, x i := Equiv.prod_comp e₀.symm x
    have hpl : ∏ j, vonMangoldt (x (e₀.symm j)) = ∏ i, vonMangoldt (x i) :=
      Equiv.prod_comp e₀.symm (fun i => vonMangoldt (x i))
    simp only [hp, hpl, true_and]
    split_ifs with h
    · rfl
    · rw [Finset.prod_div_distrib, Finset.prod_pow]
      push_cast
      rw [Real.sqrt_mul_self (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _), sq]
  · split_ifs
    · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
        (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
    · exact le_refl 0


/-- Distinct primes, one of which divides `ab`. -/
lemma coprime_part_le (a b n : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : numPrimeFactors a + numPrimeFactors b ≤ n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (B : ℝ) (hB : ∑ k ∈ Finset.Icc 1 N, vonMangoldt k ^ 2 / k ≤ B) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 N),
      (if ((∀ i, (x i).Prime) ∧ Function.Injective x) ∧ ¬ ∀ i, Nat.Coprime (x i) (a * b) then
        ∏ i, vonMangoldt (x i) ^ 2 / x i else 0) ≤
      Fintype.card ι * (4 * n * B ^ (Fintype.card ι - 1)) := by
  have hW0 : ∀ x : ι → ℕ, 0 ≤ ∏ i, vonMangoldt (x i) ^ 2 / (x i : ℝ) := fun x =>
    Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  calc _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 N), ∑ i₀,
        (if (x i₀).Prime ∧ x i₀ ∣ a * b then ∏ i, vonMangoldt (x i) ^ 2 / x i else 0) := by
        refine Finset.sum_le_sum fun x _ => ?_
        split_ifs with h
        · obtain ⟨i₀, hi₀⟩ := not_forall.1 h.2
          have hp : (x i₀).Prime ∧ x i₀ ∣ a * b :=
            ⟨h.1.1 i₀, by rwa [Nat.Prime.coprime_iff_not_dvd (h.1.1 i₀), not_not] at hi₀⟩
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i₀ =>
            if (x i₀).Prime ∧ x i₀ ∣ a * b then ∏ i, vonMangoldt (x i) ^ 2 / (x i : ℝ) else 0)
            (fun i _ => ?_) (Finset.mem_univ i₀))
          · simp [hp]
          · split_ifs; exacts [hW0 x, le_refl 0]
        · exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [hW0 x, le_refl 0]
    _ = ∑ i₀, ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 N),
        (if (x i₀).Prime ∧ x i₀ ∣ a * b then ∏ i, vonMangoldt (x i) ^ 2 / x i else 0) :=
        Finset.sum_comm
    _ ≤ ∑ _i₀ : ι, 4 * n * B ^ (Fintype.card ι - 1) :=
        Finset.sum_le_sum fun i₀ _ => sum_bad_coord_le i₀ _ (fun k => k.Prime ∧ k ∣ a * b)
          (fun k => vonMangoldt k ^ 2 / k) (fun k => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          _ _ (sum_prime_dvd_le a b n ha hb hab N) hB
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma bad_le {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℕ) (x : ι → ℕ) :
    (if ((∀ i, (x i).Prime) ∧ Function.Injective x) ∧ ∀ i, Nat.Coprime (x i) c then 0
      else ∏ i, vonMangoldt (x i) ^ 2 / x i) ≤
    (if (∀ i, (x i).Prime) ∧ Function.Injective x then 0
      else ∏ i, vonMangoldt (x i) ^ 2 / x i) +
    (if ((∀ i, (x i).Prime) ∧ Function.Injective x) ∧ ¬ ∀ i, Nat.Coprime (x i) c then
      ∏ i, vonMangoldt (x i) ^ 2 / x i else 0) := by
  have hW0 : 0 ≤ ∏ i, vonMangoldt (x i) ^ 2 / (x i : ℝ) :=
    Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  split_ifs <;> first | linarith | (exfalso; tauto)

section pointwise
variable {T : ℝ} {a b : ℕ} {ψ : (Fin n → ℝ) → ℂ} {S : Fin n → Kind} {I J : Finset (Fin n)}
  {m₀ : Fin n → ℕ}

/-- The comparison for a fixed `x : 𝓘 → [1, T]`. -/
lemma pointwise_le {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ ξ, ‖ψ ξ‖ ≤ M)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    (hcard : Fintype.card I = Fintype.card J) (N : ℕ)
    (x : I → ℕ) (hx : x ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 N)) :
    ‖∑ z ∈ Fintype.piFinset (fun _ : J => Finset.Icc 1 N), Fm T a b ψ S I J m₀ (glue I J m₀ x z) -
      ∑ e : I ≃ J, ((∏ i, vonMangoldt (x i) ^ 2 / x i : ℝ) : ℂ) *
        ψ (Xtil T S m₀ e (fun i => Real.log (x i) / Real.log T))‖ ≤
    M * ∑ z ∈ Fintype.piFinset (fun _ : J => Finset.Icc 1 N),
        (if ∏ i, x i = ∏ j, z j ∧ ¬ ((∀ i, (x i).Prime) ∧ Function.Injective x) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
            Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) else 0) +
      ((Fintype.card I).factorial : ℝ) * M *
        (if ((∀ i, (x i).Prime) ∧ Function.Injective x) ∧ ∀ i, Nat.Coprime (x i) (a * b) then 0
          else ∏ i, vonMangoldt (x i) ^ 2 / x i) := by
  set W : ℝ := ∏ i, vonMangoldt (x i) ^ 2 / x i with hW
  have hW0 : 0 ≤ W := Finset.prod_nonneg fun i _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hR0 : 0 ≤ ∑ z ∈ Fintype.piFinset (fun _ : J => Finset.Icc 1 N),
      (if ∏ i, x i = ∏ j, z j ∧ ¬ ((∀ i, (x i).Prime) ∧ Function.Injective x) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (z j)) /
            Real.sqrt (((∏ i, x i) * ∏ j, z j : ℕ) : ℝ) else 0) := by
    refine Finset.sum_nonneg fun z _ => ?_
    split_ifs
    · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
        (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
    · exact le_refl 0
  have hHsum : ‖∑ e : I ≃ J, ((W : ℝ) : ℂ) *
      ψ (Xtil T S m₀ e (fun i => Real.log (x i) / Real.log T))‖ ≤
      ((Fintype.card I).factorial : ℝ) * M * W := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun e _ => (?_ : _ ≤ W * M)).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0]
      exact mul_le_mul_of_nonneg_left (hψM _) hW0
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_equiv (Fintype.equivOfCardEq hcard),
        nsmul_eq_mul]
      exact le_of_eq (by ring)
  by_cases hP : (∀ i, (x i).Prime) ∧ Function.Injective x
  · rw [sum_Fm_of_DP hI hJ hcard N x hx hP]
    by_cases hc : ∀ i, Nat.Coprime (x i) (a * b)
    · rw [Finset.sum_congr rfl fun e _ => ite_eq_left_of_eq_true _ _ (eq_true hc),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hP, hc⟩), sub_self, norm_zero, mul_zero, add_zero]
      exact mul_nonneg hM hR0
    · rw [Finset.sum_congr rfl fun e _ => ite_eq_right_of_eq_false _ _ (eq_false hc),
        ite_eq_right_of_eq_false _ _ (eq_false fun h => hc h.2), Finset.sum_const_zero, zero_sub,
        norm_neg]
      exact hHsum.trans (le_add_of_nonneg_left (mul_nonneg hM hR0))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hP h.1)]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hHsum)
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (norm_Fm_glue_le hM hψM (disjoint_of_labels hI hJ) x z).trans (le_of_eq ?_)
    congr 1
    exact if_congr (by tauto) rfl rfl

end pointwise

end TwistedCorrelations.Proof.Sec5.ReduceAux

namespace TwistedCorrelations.Proof.Sec5

/-- The sum of [LemmaMT.1] is the sum over all `n : 𝓘 → [1, T]` of
`∏ Λ(n_i)²/n_i ψ(X̃_{𝒮,σ}(log n/log T, m₀))`, summed over `σ`, up to `O(M (log T)^{2u-2})`. -/
theorem reduce_le (n u : ℕ) : ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ (ψ : (Fin n → ℝ) → ℂ) (M σ : ℝ),
    (∀ ξ, ‖ψ ξ‖ ≤ M) → σ ≤ 2 → SuppIn σ ψ →
    ∀ (a b : ℕ), 0 < a → 0 < b → numPrimeFactors a + numPrimeFactors b ≤ n →
    ∀ (S : Fin n → Kind) (I J : Finset (Fin n)), (∀ i ∈ I, S i = Kind.plus) →
      (∀ j ∈ J, S j = Kind.minus) → I.card = u → J.card = u → ∀ m₀ : Fin n → ℕ,
        ‖inner T a b ψ S I J m₀ -
            ∑ e : I ≃ J, ∑ y ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 ⌊T⌋₊),
              ((∏ i, vonMangoldt (y i) ^ 2 / y i : ℝ) : ℂ) *
                ψ (Xtil T S m₀ e (fun i => Real.log (y i) / Real.log T))‖ ≤
          C * M * Real.log T ^ (2 * u - 2) := by
  obtain ⟨C₁, hC₁⟩ := ReduceAux.RS_reindex u
  obtain ⟨C₀, -, hC₀⟩ := ReduceAux.sum_vonMangoldt_sq_le
  refine ⟨C₁ + (u.factorial : ℝ) * (C₁ + u * (4 * n * C₀ ^ (u - 1))), 3, ?_⟩
  intro T hT ψ M σ hψM hσ hψ a b ha hb hab S I J hI hJ hIc hJc m₀
  have hM : 0 ≤ M := (norm_nonneg _).trans (hψM 0)
  have hT1 : 1 < T := by linarith
  have hcI : Fintype.card I = u := by rw [Fintype.card_coe, hIc]
  have hcJ : Fintype.card J = u := by rw [Fintype.card_coe, hJc]
  have hcard : Fintype.card I = Fintype.card J := hcI.trans hcJ.symm
  have hRS := hC₁ T (by linarith) I J hcI hcJ
  have hcop := ReduceAux.coprime_part_le a b n ha hb hab (ι := I) ⌊T⌋₊ _ (hC₀ T hT)
  rw [hcI] at hcop
  rw [ReduceAux.inner_eq_sum hT1 hσ hψ hI hJ, Finset.sum_comm (s := (Finset.univ : Finset (I ≃ J))),
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x hx =>
    ReduceAux.pointwise_le hM hψM hI hJ hcard _ x hx).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcI]
  have hBad := Finset.sum_le_sum fun x (_ : x ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 ⌊T⌋₊)) =>
    ReduceAux.bad_le (a * b) x
  rw [Finset.sum_add_distrib] at hBad
  have hdiag := Finset.sum_le_sum fun x
    (hx : x ∈ Fintype.piFinset (fun _ : I => Finset.Icc 1 ⌊T⌋₊)) =>
      ReduceAux.diag_le (Fintype.equivOfCardEq hcard) _ x hx
  have e1 := mul_le_mul_of_nonneg_left hRS hM
  have e2 := mul_le_mul_of_nonneg_left (hBad.trans (add_le_add (hdiag.trans hRS) hcop))
    (by positivity : (0 : ℝ) ≤ u.factorial * M)
  have hpow : (C₀ * Real.log T ^ 2) ^ (u - 1) = C₀ ^ (u - 1) * Real.log T ^ (2 * u - 2) := by
    rw [mul_pow, ← pow_mul, show 2 * (u - 1) = 2 * u - 2 by omega]
  rw [hpow] at e2
  linarith

end TwistedCorrelations.Proof.Sec5
