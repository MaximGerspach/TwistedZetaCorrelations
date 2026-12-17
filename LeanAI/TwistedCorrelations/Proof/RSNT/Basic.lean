/-
  [RS1] Lemmas 3.8, 3.9: elementary properties of `Fsum`, `Fbad`, `Gsum`, `Gbad`, and the bounds
  for the factors of (3.59).

  * Invariance under renumbering (`Equiv.piCongrLeft`/`Finset.sum_equiv`, `Equiv.prod_comp`),
    nonnegativity (`vonMangoldt_nonneg`), monotonicity in `Y` (more nonnegative terms).
  * An empty side: `∏ x = 1` forces every entry of the other side to be `1`, and `Λ(1) = 0`.
  * The factors of (3.59), as in the proof of [RS1, Lemma 3.8]: with `a` entries `p^{k_i}` and `b`
    entries `p^{l_j}` (`Λ ≠ 0` forces prime powers, `primeFactors ⊆ {p}` the prime `p`), the
    weight is `(log p)^{a+b}/p^K` with `K = Σ k_i = Σ l_j`.
    - `a = b = 1`: `Σ_{p^k ≤ Y} (log p)²/p^k ≤ Σ_{n ≤ Y} Λ(n)²/n ≪ (log Y)²`
      (`Zeta23.Cheb.sum_vonMangoldt_sq_div_eq`, or `Λ(n) ≤ log Y` and Mertens
      `Zeta23.Cheb.mertensFirst`); the part with `k ≥ 2` is `≤ Σ_p Σ_{k ≥ 2} (log p)²/p^k < ∞`.
    - `a, b ≥ 1`, `(a, b) ≠ (1, 1)`: `K ≥ 2`, and there are at most `K^{a+b}` exponent tuples
      with total `K`, so the factor is `≤ Σ_p (log p)^{a+b} Σ_{K ≥ 2} K^{a+b} p^{-K}
      ≪ Σ_p (log p)^{a+b}/p² < ∞`, uniformly in `Y`.
    - `a ≥ 1`, `b = 0`: `∏ x ≥ 2 > 1 = ∏ y`, so the factor is `0`.

  Implementation of the bounds for `Gsum`, `Gbad`: since `∏ x = ∏ y`, the weight is
  `∏ Λ(x_i)/√x_i · ∏ Λ(y_j)/√y_j` (`BasicAux.term_eq`); dropping the constraint `∏ x = ∏ y`
  the sum over `x, y` factorises into `T_p^{a+b}`, `T_p = Σ_{k ≥ 1} log p/p^{k/2} ≤ 4 log p/√p`
  (resp. `Σ_{k ≥ 2} ≤ 4 log p/p` for `Gbad`).  Then `Σ_p T_p² ≤ 16 Σ_{p ≤ Y} Λ(p)²/p`, and
  for `a + b ≥ 3` the sum `Σ_p (log p)^{a+b}/p^{(a+b)/2}` converges (`log p ≤ 12 p^{1/12}`).
-/
import LeanAI.TwistedCorrelations.Proof.RSNT.Defs
import Zeta23.Chebyshev

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.RSNT

namespace BasicAux

theorem term_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℕ) (y : κ → ℕ) :
    0 ≤ (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ) :=
  div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
    (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Nat.cast_nonneg _)

theorem ite_le_ite {p q : Prop} [Decidable p] [Decidable q] {v : ℝ} (h : p → q) (hv : 0 ≤ v) :
    (if p then v else 0) ≤ if q then v else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · simp only [hp, ite_false]; split_ifs <;> linarith

theorem ite_le_self {p : Prop} [Decidable p] {v : ℝ} (hv : 0 ≤ v) : (if p then v else 0) ≤ v := by
  split_ifs <;> linarith

/-- Double sums of nonnegative terms grow with the ranges and the summands. -/
theorem dsum_mono {A B : Type} {S S' : Finset A} {T T' : Finset B} (hS : S ⊆ S') (hT : T ⊆ T')
    (f g : A → B → ℝ) (hfg : ∀ a b, f a b ≤ g a b) (hg : ∀ a b, 0 ≤ g a b) :
    ∑ a ∈ S, ∑ b ∈ T, f a b ≤ ∑ a ∈ S', ∑ b ∈ T', g a b := by
  calc ∑ a ∈ S, ∑ b ∈ T, f a b ≤ ∑ a ∈ S, ∑ b ∈ T', g a b := by
        gcongr with a ha
        exact (Finset.sum_le_sum fun b _ => hfg a b).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hT fun b _ _ => hg a b)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hS fun a _ _ =>
        Finset.sum_nonneg fun b _ => hg a b

theorem piFinset_mono (α : Type) [Fintype α] [DecidableEq α] {N N' : ℕ} (h : N ≤ N') :
    Fintype.piFinset (fun _ : α => Finset.Icc 1 N) ⊆ Fintype.piFinset (fun _ : α => Finset.Icc 1 N') :=
  Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc le_rfl h

theorem mem_piFinset_arrowCongr {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (s : Finset ℕ) (x : α → ℕ) :
    x ∈ Fintype.piFinset (fun _ : α => s) ↔
      (e.arrowCongr (Equiv.refl ℕ)) x ∈ Fintype.piFinset (fun _ : β => s) := by
  simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
    id_eq]
  exact (e.symm.forall_congr_right (q := fun i => x i ∈ s)).symm

/-- If some entry of `y` is forced to be `1`, its `Λ` vanishes. -/
theorem prod_vonMangoldt_eq_zero {κ : Type} [Fintype κ] [Nonempty κ] (y : κ → ℕ)
    (h : ∏ j, y j = 1) : ∏ j, vonMangoldt (y j) = 0 := by
  obtain ⟨j0⟩ := ‹Nonempty κ›
  have hy : y j0 = 1 := by
    have : y j0 ∣ ∏ j, y j := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    rw [h] at this
    exact Nat.dvd_one.mp this
  exact Finset.prod_eq_zero (Finset.mem_univ j0) (by rw [hy, vonMangoldt_apply_one])

theorem prod_sqrt {α : Type} [Fintype α] (z : α → ℕ) :
    ∏ i, Real.sqrt (z i) = Real.sqrt ((∏ i, z i : ℕ) : ℝ) := by
  rw [Nat.cast_prod, Real.sqrt_prod _ fun i _ => Nat.cast_nonneg _]

/-- For `∏ x = ∏ y` the weight is `∏ Λ(x_i)/√x_i · ∏ Λ(y_j)/√y_j`. -/
theorem term_eq {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℕ) (y : κ → ℕ)
    (h : ∏ i, x i = ∏ j, y j) :
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ) =
      (∏ i, (vonMangoldt (x i) / Real.sqrt (x i))) *
        ∏ j, (vonMangoldt (y j) / Real.sqrt (y j)) := by
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_mul_div_comm, prod_sqrt x,
    prod_sqrt y, ← h, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- The weight `[primeFactors n ⊆ {p}] Λ(n)/√n`. -/
def wA (p n : ℕ) : ℝ := if n.primeFactors ⊆ {p} then vonMangoldt n / Real.sqrt n else 0

/-- The weight `[primeFactors n ⊆ {p}, n not prime] Λ(n)/√n`. -/
def wB (p n : ℕ) : ℝ :=
  if n.primeFactors ⊆ {p} ∧ ¬ n.Prime then vonMangoldt n / Real.sqrt n else 0

theorem wA_nonneg (p n : ℕ) : 0 ≤ wA p n := by
  unfold wA; split_ifs
  · exact div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  · exact le_rfl

theorem wB_nonneg (p n : ℕ) : 0 ≤ wB p n := by
  unfold wB; split_ifs
  · exact div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)
  · exact le_rfl

theorem sqrt_pow (p k : ℕ) : Real.sqrt ((p ^ k : ℕ) : ℝ) = Real.sqrt p ^ k := by
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  rw [show ((p ^ k : ℕ) : ℝ) = (Real.sqrt p ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt h0]; push_cast; ring]
  exact Real.sqrt_sq (by positivity)

/-- A nonzero `Λ(n)` with `primeFactors n ⊆ {p}`: `n = p^k`, `k ≥ 1`, `Λ(n)/√n = log p/√p^k`. -/
theorem eq_prime_pow {p n : ℕ} (hpf : n.primeFactors ⊆ {p}) (hΛ : vonMangoldt n ≠ 0) :
    ∃ k, 1 ≤ k ∧ p.Prime ∧ n = p ^ k ∧
      vonMangoldt n / Real.sqrt n = Real.log p / Real.sqrt p ^ k := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
  rw [Nat.primeFactors_prime_pow hk.ne' hq] at hpf
  have hqp : q = p := Finset.singleton_subset_singleton.mp hpf
  subst hqp
  refine ⟨k, hk, hq, rfl, ?_⟩
  rw [vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hq, sqrt_pow]

theorem wA_spec (p n : ℕ) (h : wA p n ≠ 0) :
    ∃ k, 1 ≤ k ∧ n = p ^ k ∧ wA p n ≤ Real.log p / Real.sqrt p ^ k := by
  unfold wA at h ⊢
  split_ifs at h ⊢ with hpf
  · have hΛ : vonMangoldt n ≠ 0 := by intro h0; apply h; rw [h0, zero_div]
    obtain ⟨k, hk, -, hn, he⟩ := eq_prime_pow hpf hΛ
    exact ⟨k, hk, hn, he.le⟩
  · exact absurd rfl h

theorem wB_spec (p n : ℕ) (h : wB p n ≠ 0) :
    ∃ k, 2 ≤ k ∧ n = p ^ k ∧ wB p n ≤ Real.log p / Real.sqrt p ^ k := by
  unfold wB at h ⊢
  split_ifs at h ⊢ with hpf
  · have hΛ : vonMangoldt n ≠ 0 := by intro h0; apply h; rw [h0, zero_div]
    obtain ⟨k, hk, hp, hn, he⟩ := eq_prime_pow hpf.1 hΛ
    refine ⟨k, ?_, hn, he.le⟩
    by_contra hk2
    have : k = 1 := by omega
    subst this
    exact hpf.2 (by rw [hn, pow_one]; exact hp)
  · exact absurd rfl h

/-- `Σ_{n ≤ N} w(n) ≤ 4 log p/√p^{m₀}` for a weight supported on `p^k`, `k ≥ m₀`, with
`w(p^k) ≤ log p/√p^k`. -/
theorem sum_wt_le {p : ℕ} (hp : p.Prime) (m0 N : ℕ) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hw : ∀ n, w n ≠ 0 → ∃ k, m0 ≤ k ∧ n = p ^ k ∧ w n ≤ Real.log p / Real.sqrt p ^ k) :
    ∑ n ∈ Finset.Icc 1 N, w n ≤ 4 * Real.log p / Real.sqrt p ^ m0 := by
  set r : ℝ := (Real.sqrt p)⁻¹ with hr_def
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsp : (4 / 3 : ℝ) ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hr0 : 0 ≤ r := by positivity
  have hr : r ≤ 3 / 4 := by
    rw [hr_def, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  calc ∑ n ∈ Finset.Icc 1 N, w n = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => w n ≠ 0), w n :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ n ∈ (Finset.Ico m0 (N + 1)).image (fun k => p ^ k), w n := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨k, hk, hnk, -⟩ := hw n hn.2
          rw [Finset.mem_image]
          refine ⟨k, Finset.mem_Ico.mpr ⟨hk, ?_⟩, hnk.symm⟩
          have := Nat.lt_pow_self (n := k) hp.one_lt
          omega
        · intro n _ _; exact hw0 n
    _ = ∑ k ∈ Finset.Ico m0 (N + 1), w (p ^ k) :=
        Finset.sum_image fun a _ b _ h => Nat.pow_right_injective hp.two_le h
    _ ≤ ∑ k ∈ Finset.Ico m0 (N + 1), Real.log p * r ^ k := by
        gcongr with k hk
        by_cases h : w (p ^ k) = 0
        · rw [h]; positivity
        · obtain ⟨k', -, hk', hle⟩ := hw _ h
          have : k = k' := Nat.pow_right_injective hp.two_le hk'
          subst this
          rw [hr_def, inv_pow, ← div_eq_mul_inv]; exact hle
    _ = Real.log p * ∑ k ∈ Finset.Ico m0 (N + 1), r ^ k := by rw [Finset.mul_sum]
    _ ≤ Real.log p * (r ^ m0 / (1 - r)) := by
        gcongr; exact geom_sum_Ico_le_of_lt_one hr0 (by linarith)
    _ ≤ Real.log p * (4 * r ^ m0) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hr0 m0]
    _ = 4 * Real.log p / Real.sqrt p ^ m0 := by rw [hr_def, inv_pow]; ring

/-- Dropping `∏ x = ∏ y`, the sum over `x, y` factorises. -/
theorem sum_le_sum_pow {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P : Finset ℕ) (N : ℕ) (F : ℕ → (ι → ℕ) → (κ → ℕ) → ℝ) (w : ℕ → ℕ → ℝ)
    (hF : ∀ p x y, F p x y ≤ (∏ i, w p (x i)) * ∏ j, w p (y j)) :
    ∑ p ∈ P, ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 N),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 N), F p x y ≤
    ∑ p ∈ P, (∑ n ∈ Finset.Icc 1 N, w p n) ^ Fintype.card ι *
      (∑ n ∈ Finset.Icc 1 N, w p n) ^ Fintype.card κ := by
  gcongr with p hp
  have h1 : ∀ (α : Type) [Fintype α] [DecidableEq α],
      (∑ n ∈ Finset.Icc 1 N, w p n) ^ Fintype.card α =
        ∑ x ∈ Fintype.piFinset (fun _ : α => Finset.Icc 1 N), ∏ i, w p (x i) := by
    intro α _ _
    calc (∑ n ∈ Finset.Icc 1 N, w p n) ^ Fintype.card α
        = ∏ _i : α, ∑ n ∈ Finset.Icc 1 N, w p n := by simp
      _ = _ := Finset.prod_univ_sum (fun _ : α => Finset.Icc 1 N) (fun _ n => w p n)
  rw [h1 ι, h1 κ, Finset.sum_mul_sum]
  gcongr with x hx y hy
  exact hF p x y

theorem gsum_term_le {ι κ : Type} [Fintype ι] [Fintype κ] (p : ℕ) (Y : ℝ) (x : ι → ℕ)
    (y : κ → ℕ) :
    (if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧
            (∀ i, (x i).primeFactors ⊆ {p}) ∧ (∀ j, (y j).primeFactors ⊆ {p}) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)
        else 0) ≤ (∏ i, wA p (x i)) * ∏ j, wA p (y j) := by
  split_ifs with h
  · rw [term_eq x y h.1]
    apply le_of_eq
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [wA, h.2.2.1 i]
    · exact Finset.prod_congr rfl fun j _ => by simp [wA, h.2.2.2 j]
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => wA_nonneg _ _)
      (Finset.prod_nonneg fun _ _ => wA_nonneg _ _)

theorem gbad_term_le {ι κ : Type} [Fintype ι] [Fintype κ] (hι : Fintype.card ι = 1)
    (hκ : Fintype.card κ = 1) (p : ℕ) (Y : ℝ) (x : ι → ℕ) (y : κ → ℕ) :
    (if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧
            (∀ i, (x i).primeFactors ⊆ {p}) ∧ (∀ j, (y j).primeFactors ⊆ {p}) ∧
            ¬ (∀ i, (x i).Prime) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)
        else 0) ≤ (∏ i, wB p (x i)) * ∏ j, wB p (y j) := by
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.mp hι
  obtain ⟨j0, hj0⟩ := Fintype.card_eq_one_iff.mp hκ
  split_ifs with h
  · obtain ⟨hxy, -, hx, hy, hnp⟩ := h
    have hxi : ∏ i, x i = x i0 := Fintype.prod_eq_single i0 fun i hi => absurd (hi0 i) hi
    have hyj : ∏ j, y j = y j0 := Fintype.prod_eq_single j0 fun j hj => absurd (hj0 j) hj
    have hnp' : ¬ (x i0).Prime := fun hpr => hnp fun i => by rw [hi0 i]; exact hpr
    have hyx : y j0 = x i0 := by rw [← hxi, ← hyj, hxy]
    rw [term_eq x y hxy]
    apply le_of_eq
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hi0 i]; simp [wB, hx i0, hnp']
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [hj0 j]; simp [wB, hx i0, hyx, hnp']
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => wB_nonneg _ _)
      (Finset.prod_nonneg fun _ _ => wB_nonneg _ _)

/-- `Σ_{p ≤ N} (log p)^m/√p^j` is bounded when `j/2 - m/12 > 1`. -/
theorem sum_primes_le (m j : ℕ) (hmj : 12 + m < 6 * j) : ∃ C : ℝ, ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log p ^ m / Real.sqrt p ^ j ≤ C := by
  set s : ℝ := (j : ℝ) / 2 - m / 12 with hs_def
  have hs : 1 < s := by
    have : ((12 + m : ℕ) : ℝ) < ((6 * j : ℕ) : ℝ) := by exact_mod_cast hmj
    push_cast at this
    rw [hs_def]; linarith
  have hsum : Summable (fun n : ℕ => 12 ^ m * ((n : ℝ) ^ s)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr hs).mul_left _
  refine ⟨∑' n : ℕ, 12 ^ m * ((n : ℝ) ^ s)⁻¹, fun N => ?_⟩
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, 12 ^ m * ((p : ℝ) ^ s)⁻¹ := by
        gcongr with p hp
        have hpp := (Finset.mem_filter.mp hp).2
        have hq : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hq1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
        have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hq1
        have hlog : Real.log p ≤ 12 * (p : ℝ) ^ ((1 : ℝ) / 12) := by
          calc Real.log p ≤ (p : ℝ) ^ ((1 : ℝ) / 12) / (1 / 12) :=
                Real.log_le_rpow_div hq.le (by norm_num)
            _ = 12 * (p : ℝ) ^ ((1 : ℝ) / 12) := by ring
        have h1 : Real.log p ^ m ≤ 12 ^ m * (p : ℝ) ^ ((m : ℝ) / 12) := by
          calc Real.log p ^ m ≤ (12 * (p : ℝ) ^ ((1 : ℝ) / 12)) ^ m :=
                pow_le_pow_left₀ hlog0 hlog m
            _ = 12 ^ m * (p : ℝ) ^ ((m : ℝ) / 12) := by
                rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hq.le,
                  show (1 : ℝ) / 12 * m = m / 12 by ring]
        have h2 : Real.sqrt p ^ j = (p : ℝ) ^ ((j : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le,
            show (1 : ℝ) / 2 * j = j / 2 by ring]
        rw [h2, div_le_iff₀ (by positivity)]
        calc Real.log p ^ m ≤ 12 ^ m * (p : ℝ) ^ ((m : ℝ) / 12) := h1
          _ = 12 ^ m * ((p : ℝ) ^ s)⁻¹ * (p : ℝ) ^ ((j : ℝ) / 2) := by
            rw [← Real.rpow_neg hq.le, mul_assoc, ← Real.rpow_add hq, hs_def]
            congr 2; ring
    _ ≤ _ := hsum.sum_le_tsum _ fun n _ => by positivity

end BasicAux

open BasicAux

variable {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']

theorem Fsum_congr (e : ι ≃ ι') (e' : κ ≃ κ') (Y : ℝ) : Fsum ι κ Y = Fsum ι' κ' Y := by
  unfold Fsum
  refine Finset.sum_equiv (e.arrowCongr (Equiv.refl ℕ)) (mem_piFinset_arrowCongr e _) ?_
  intro x _
  refine Finset.sum_equiv (e'.arrowCongr (Equiv.refl ℕ)) (mem_piFinset_arrowCongr e' _) ?_
  intro y _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
  have h1 : ∏ i, x (e.symm i) = ∏ i, x i := Equiv.prod_comp e.symm x
  have h2 : ∏ j, y (e'.symm j) = ∏ j, y j := Equiv.prod_comp e'.symm y
  have h3 : ∏ i, vonMangoldt (x (e.symm i)) = ∏ i, vonMangoldt (x i) :=
    Equiv.prod_comp e.symm (fun i => vonMangoldt (x i))
  have h4 : ∏ j, vonMangoldt (y (e'.symm j)) = ∏ j, vonMangoldt (y j) :=
    Equiv.prod_comp e'.symm (fun j => vonMangoldt (y j))
  rw [h1, h2, h3, h4]

theorem Fbad_congr (e : ι ≃ ι') (e' : κ ≃ κ') (Y : ℝ) : Fbad ι κ Y = Fbad ι' κ' Y := by
  unfold Fbad
  refine Finset.sum_equiv (e.arrowCongr (Equiv.refl ℕ)) (mem_piFinset_arrowCongr e _) ?_
  intro x _
  refine Finset.sum_equiv (e'.arrowCongr (Equiv.refl ℕ)) (mem_piFinset_arrowCongr e' _) ?_
  intro y _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
  have h1 : ∏ i, x (e.symm i) = ∏ i, x i := Equiv.prod_comp e.symm x
  have h2 : ∏ j, y (e'.symm j) = ∏ j, y j := Equiv.prod_comp e'.symm y
  have h3 : ∏ i, vonMangoldt (x (e.symm i)) = ∏ i, vonMangoldt (x i) :=
    Equiv.prod_comp e.symm (fun i => vonMangoldt (x i))
  have h4 : ∏ j, vonMangoldt (y (e'.symm j)) = ∏ j, vonMangoldt (y j) :=
    Equiv.prod_comp e'.symm (fun j => vonMangoldt (y j))
  have h5 : (∀ i, (x (e.symm i)).Prime) ↔ ∀ i, (x i).Prime :=
    e.symm.forall_congr_right (q := fun i => (x i).Prime)
  have h6 : Function.Injective ((e.arrowCongr (Equiv.refl ℕ)) x) ↔ Function.Injective x :=
    e.symm.injective_comp x
  simp only [h1, h2, h3, h4, h5, h6]

theorem Fsum_nonneg (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Y : ℝ) : 0 ≤ Fsum ι κ Y := by
  unfold Fsum
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact term_nonneg x y
  · exact le_rfl

theorem Fbad_nonneg (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Y : ℝ) : 0 ≤ Fbad ι κ Y := by
  unfold Fbad
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact term_nonneg x y
  · exact le_rfl

theorem Gsum_nonneg (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Y : ℝ) : 0 ≤ Gsum ι κ Y := by
  unfold Gsum
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact term_nonneg x y
  · exact le_rfl

theorem Gbad_nonneg (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Y : ℝ) : 0 ≤ Gbad ι κ Y := by
  unfold Gbad
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact term_nonneg x y
  · exact le_rfl

theorem Fsum_mono (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Y Y' : ℝ} (h : Y ≤ Y') : Fsum ι κ Y ≤ Fsum ι κ Y' := by
  unfold Fsum
  have hN : ⌊Y⌋₊ ≤ ⌊Y'⌋₊ := Nat.floor_le_floor h
  refine dsum_mono (piFinset_mono ι hN) (piFinset_mono κ hN) _ _ (fun x y => ?_) (fun x y => ?_)
  · exact ite_le_ite (fun hc => ⟨hc.1, hc.2.trans h⟩) (term_nonneg x y)
  · split_ifs
    · exact term_nonneg x y
    · exact le_rfl

theorem Fbad_mono (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {Y Y' : ℝ} (h : Y ≤ Y') : Fbad ι κ Y ≤ Fbad ι κ Y' := by
  unfold Fbad
  have hN : ⌊Y⌋₊ ≤ ⌊Y'⌋₊ := Nat.floor_le_floor h
  refine dsum_mono (piFinset_mono ι hN) (piFinset_mono κ hN) _ _ (fun x y => ?_) (fun x y => ?_)
  · exact ite_le_ite (fun hc => ⟨hc.1, hc.2.1.trans h, hc.2.2⟩) (term_nonneg x y)
  · split_ifs
    · exact term_nonneg x y
    · exact le_rfl

theorem Fbad_le_Fsum (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Y : ℝ) : Fbad ι κ Y ≤ Fsum ι κ Y := by
  unfold Fbad Fsum
  gcongr with x hx y hy
  exact ite_le_ite (fun hc => ⟨hc.1, hc.2.1⟩) (term_nonneg x y)

theorem Fsum_eq_zero_left (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [IsEmpty ι] [Nonempty κ] (Y : ℝ) : Fsum ι κ Y = 0 := by
  unfold Fsum
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨hxy, -⟩
  have hx1 : ∏ i, x i = 1 := Finset.prod_of_isEmpty _
  rw [prod_vonMangoldt_eq_zero y (by rw [← hxy, hx1]), mul_zero, zero_div]

theorem Fsum_eq_zero_right (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [Nonempty ι] [IsEmpty κ] (Y : ℝ) : Fsum ι κ Y = 0 := by
  unfold Fsum
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨hxy, -⟩
  have hy1 : ∏ j, y j = 1 := Finset.prod_of_isEmpty _
  rw [prod_vonMangoldt_eq_zero x (by rw [hxy, hy1]), zero_mul, zero_div]

theorem Fsum_empty_le (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [IsEmpty ι] [IsEmpty κ] (Y : ℝ) : Fsum ι κ Y ≤ 1 := by
  unfold Fsum
  calc _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
        ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊), (1 : ℝ) := by
        gcongr with x hx y hy
        refine (ite_le_self (term_nonneg x y)).trans (le_of_eq ?_)
        simp [Finset.prod_of_isEmpty]
    _ = 1 := by simp

theorem Fbad_empty (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [IsEmpty ι] (Y : ℝ) : Fbad ι κ Y = 0 := by
  unfold Fbad
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨-, -, h⟩
  exact absurd ⟨fun i => isEmptyElim i, Function.injective_of_subsingleton x⟩ h

theorem Gsum_eq_zero_right (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [Nonempty ι] [IsEmpty κ] (Y : ℝ) : Gsum ι κ Y = 0 := by
  unfold Gsum
  refine Finset.sum_eq_zero fun p _ =>
    Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rw [ite_eq_right_iff]
  rintro ⟨hxy, -⟩
  have hy1 : ∏ j, y j = 1 := Finset.prod_of_isEmpty _
  rw [prod_vonMangoldt_eq_zero x (by rw [hxy, hy1]), zero_mul, zero_div]

/-- `Gsum ≤ Σ_{p ≤ Y} T_p^{|ι|+|κ|}` with `T_p = Σ_{n ≤ Y} wA p n ≤ 4 log p/√p`. -/
theorem BasicAux.Gsum_le_sum (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (Y : ℝ) :
    Gsum ι κ Y ≤ ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
      (4 * Real.log p / Real.sqrt p) ^ (Fintype.card ι + Fintype.card κ) := by
  unfold Gsum
  refine (sum_le_sum_pow _ _ _ wA fun p x y => gsum_term_le p Y x y).trans ?_
  gcongr with p hp
  have hpp := (Finset.mem_filter.mp hp).2
  have hT := sum_wt_le hpp 1 ⌊Y⌋₊ (wA p) (wA_nonneg p) (wA_spec p)
  rw [pow_one] at hT
  rw [← pow_add]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => wA_nonneg p n) hT _

/-- The factor `a = b = 1` of (3.59): `≪ (log Y)²`. -/
theorem Gsum_one_le : ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y → ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ], Fintype.card ι = 1 → Fintype.card κ = 1 →
      Gsum ι κ Y ≤ C * Real.log Y ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := Zeta23.Cheb.sum_vonMangoldt_sq_div_eq
  refine ⟨16 * (1 / 2 + C), fun Y hY ι κ _ _ _ _ hι hκ => ?_⟩
  have hlogY : 1 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hS := (abs_le.mp (hC Y (by linarith))).2
  calc Gsum ι κ Y ≤ ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (4 * Real.log p / Real.sqrt p) ^ (Fintype.card ι + Fintype.card κ) :=
        Gsum_le_sum ι κ Y
    _ = ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, 16 * (vonMangoldt p ^ 2 / p) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        rw [hι, hκ, vonMangoldt_apply_prime hpp, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        ring
    _ = 16 * ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, vonMangoldt p ^ 2 / p := by
        rw [Finset.mul_sum]
    _ ≤ 16 * ∑ n ∈ Finset.Ioc 0 ⌊Y⌋₊, vonMangoldt n ^ 2 / n := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          rw [Finset.mem_Ioc]; omega
        · intro n _ _; positivity
    _ ≤ 16 * (Real.log Y ^ 2 / 2 + C * Real.log Y) := by gcongr; linarith
    _ ≤ 16 * (1 / 2 + C) * Real.log Y ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hC0.le (by linarith : (0 : ℝ) ≤ Real.log Y))
          (sub_nonneg.mpr hlogY)]

/-- Its part with a higher prime power: bounded. -/
theorem Gbad_one_le : ∃ C : ℝ, ∀ Y : ℝ, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ], Fintype.card ι = 1 → Fintype.card κ = 1 →
      Gbad ι κ Y ≤ C := by
  obtain ⟨C, hC⟩ := sum_primes_le 2 4 (by norm_num)
  refine ⟨16 * C, fun Y ι κ _ _ _ _ hι hκ => ?_⟩
  unfold Gbad
  refine (sum_le_sum_pow _ _ _ wB fun p x y => gbad_term_le hι hκ p Y x y).trans ?_
  calc _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        16 * (Real.log p ^ 2 / Real.sqrt p ^ 4) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have hT := sum_wt_le hpp 2 ⌊Y⌋₊ (wB p) (wB_nonneg p) (wB_spec p)
        rw [hι, hκ, pow_one, ← sq]
        calc _ ≤ (4 * Real.log p / Real.sqrt p ^ 2) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => wB_nonneg p n) hT _
          _ = _ := by ring
    _ = 16 * ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, Real.log p ^ 2 / Real.sqrt p ^ 4 := by
        rw [Finset.mul_sum]
    _ ≤ 16 * C := by gcongr; exact hC _

/-- The other factors of (3.59): bounded. -/
theorem Gsum_le (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : ¬ (a = 1 ∧ b = 1)) :
    ∃ C : ℝ, ∀ Y : ℝ, ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ],
      Fintype.card ι = a → Fintype.card κ = b → Gsum ι κ Y ≤ C := by
  obtain ⟨C, hC⟩ := sum_primes_le (a + b) (a + b) (by omega)
  refine ⟨4 ^ (a + b) * C, fun Y ι κ _ _ _ _ hι hκ => ?_⟩
  calc Gsum ι κ Y ≤ ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (4 * Real.log p / Real.sqrt p) ^ (Fintype.card ι + Fintype.card κ) :=
        Gsum_le_sum ι κ Y
    _ = 4 ^ (a + b) * ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        Real.log p ^ (a + b) / Real.sqrt p ^ (a + b) := by
        rw [Finset.mul_sum, hι, hκ]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [div_pow, mul_pow]; ring
    _ ≤ 4 ^ (a + b) * C := by gcongr; exact hC _

end TwistedCorrelations.Proof.RSNT
