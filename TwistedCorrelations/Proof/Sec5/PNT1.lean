/-
  Section 5 of the paper, proof of Lemma 5.1 [LemmaMT.1]: the prime number theorem in the form
  `Σ_{n ≤ T} Λ(n)²/n · F(log n/log T) = (log T)² ∫₀¹ y F(y) dy + O(log T)` (the paper's form
  with `Σ_{p ≤ T} (log p)²/p`; prime powers contribute `O(1)`), for `F` bounded by `A` and
  `A`-Lipschitz on `[0, 1]`, with `O(A log T)` uniform in `F`.

  Input: `Zeta23.Cheb.sum_vonMangoldt_sq_div_eq`, `Σ_{n ≤ x} Λ(n)²/n = (log x)²/2 + E(x)` with
  `|E(x)| ≤ C log x` for `x ≥ 2` (and `E(x) = 0` for `1 ≤ x < 2`).  Partial summation for a
  Lipschitz `F`: split `[1, T]` into `K = ⌈log T⌉` blocks `T^{k/K} < n ≤ T^{(k+1)/K}`.  On a
  block, `F(log n/log T) = F(k/K) + O(A/K)`; the `O(A/K)` costs `(A/K) Σ_{n ≤ T} Λ(n)²/n
  ≪ A log T`.  Then `Σ_k F(k/K)(S(x_{k+1}) - S(x_k))` with `S = (log x)²/2 + E`: the
  `(log x)²/2` part is a Riemann sum of `(log T)² ∫ y F(y) dy` with error `≪ A (log T)²/K`,
  and the `E` part is `≪ A log T` after summation by parts
  (`|F(k/K) - F((k-1)/K)| ≤ A/K`).  (Abel summation with a `C¹` `F` is the same argument.)

  Formalised route (a unit-step version of the same argument): with `u_i = log i/log T` and
  `S(k) = (log k)²/2 + E(k)`, write `Λ(i+1)²/(i+1) = ((log(i+1))² - (log i)²)/2 + E(i+1) - E(i)`.
  The first part gives `Σ_i (log T)² ∫_{u_i}^{u_{i+1}} y F(u_{i+1}) dy`, within
  `A Σ_i (log(i+1) - log i)² ≤ A log T` of `(log T)² ∫_0^{u_N} y F`; the tail `∫_{u_N}^1` is
  `≤ A log T`; the `E` part is `≤ 2 C A log T` by discrete summation by parts.
-/
import Mathlib
import Zeta23.Chebyshev

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5

namespace PNT1Aux

/-- Discrete summation by parts. -/
lemma abel_sum (F E : ℕ → ℂ) (N : ℕ) :
    ∑ i ∈ Finset.range N, F (i + 1) * (E (i + 1) - E i) =
      F N * E N - F 0 * E 0 - ∑ i ∈ Finset.range N, (F (i + 1) - F i) * E i := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

lemma integral_ofReal_mul_const (a b : ℝ) (c : ℂ) :
    ∫ y in a..b, (y : ℂ) * c = (((b ^ 2 - a ^ 2) / 2 : ℝ) : ℂ) * c := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_id]

lemma log_succ_sub_log (i : ℕ) :
    0 ≤ Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) ∧
      Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have hi' : (0 : ℝ) < i := by exact_mod_cast hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    constructor
    · have := Real.log_le_log hi' (show (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) by push_cast; linarith)
      linarith
    · have h2 : Real.log ((i + 1 : ℕ) : ℝ) - Real.log (i : ℝ) =
          Real.log (((i + 1 : ℕ) : ℝ) / i) := by
        rw [Real.log_div h1.ne' hi'.ne']
      rw [h2]
      have h3 := Real.log_le_sub_one_of_pos (div_pos h1 hi')
      have h4 : ((i + 1 : ℕ) : ℝ) / i - 1 ≤ 1 := by
        rw [div_sub_one hi'.ne', div_le_one hi']; push_cast; linarith
      linarith

lemma sum_Icc_one_eq_sum_range (g : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ i ∈ Finset.range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

end PNT1Aux
open PNT1Aux in
theorem prime_sum_one : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (f : ℝ → ℂ) (A : ℝ),
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ‖f y‖ ≤ A) →
    (∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1, ‖f y - f z‖ ≤ A * |y - z|) →
      ‖∑ n ∈ Finset.Icc 1 ⌊T⌋₊, ((vonMangoldt n ^ 2 / n : ℝ) : ℂ) * f (Real.log n / Real.log T) -
          ((Real.log T ^ 2 : ℝ) : ℂ) * ∫ y in (0 : ℝ)..1, (y : ℂ) * f y‖ ≤
        C * A * Real.log T := by
  obtain ⟨C, hC0, hC⟩ := Zeta23.Cheb.sum_vonMangoldt_sq_div_eq
  refine ⟨2 + 2 * C, ?_⟩
  intro T hT f A hfA hfL
  have hA : 0 ≤ A := le_trans (norm_nonneg _) (hfA 0 ⟨le_refl _, zero_le_one⟩)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log T := ⟨_, rfl⟩
  have hLpos : 0 < L := hL ▸ Real.log_pos (by linarith)
  rw [← hL]
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊T⌋₊ := ⟨_, rfl⟩
  rw [← hN]
  have hNT : (N : ℝ) ≤ T := hN ▸ Nat.floor_le (by linarith)
  have hTN : T < N + 1 := hN ▸ Nat.lt_floor_add_one T
  have hN1 : 1 ≤ N := hN ▸ Nat.le_floor (by norm_num; linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  -- logarithms of integers
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ∀ i, ℓ i = Real.log (i : ℝ) := ⟨_, fun _ => rfl⟩
  have hδ : ∀ i, 0 ≤ ℓ (i + 1) - ℓ i ∧ ℓ (i + 1) - ℓ i ≤ 1 := by
    intro i; rw [hℓ, hℓ]; exact log_succ_sub_log i
  have hℓ0 : ℓ 0 = 0 := by rw [hℓ]; simp
  have hℓmono : Monotone ℓ := monotone_nat_of_le_succ fun i => by linarith [(hδ i).1]
  have hℓnn : ∀ i, 0 ≤ ℓ i := fun i => hℓ0 ▸ hℓmono (Nat.zero_le i)
  have hℓN : ℓ N ≤ L := by
    rw [hℓ, hL]; exact Real.log_le_log hN0 hNT
  have hLN : L ≤ ℓ N + 1 := by
    have h1 : L ≤ ℓ (N + 1) := by
      rw [hℓ, hL]; exact Real.log_le_log (by linarith) (by push_cast; linarith)
    linarith [(hδ N).2]
  have htele : ∑ i ∈ Finset.range N, (ℓ (i + 1) - ℓ i) ≤ L := by
    rw [Finset.sum_range_sub, hℓ0, sub_zero]; exact hℓN
  -- the points `u i = log i / log T`
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ i, u i = ℓ i / L := ⟨_, fun _ => rfl⟩
  have hu0 : u 0 = 0 := by rw [hu, hℓ0, zero_div]
  have hu_mem : ∀ i ≤ N, u i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    rw [hu]
    exact ⟨div_nonneg (hℓnn i) hLpos.le, (div_le_one hLpos).2 ((hℓmono hi).trans hℓN)⟩
  have hu_step : ∀ i, u (i + 1) - u i = (ℓ (i + 1) - ℓ i) / L := by
    intro i; rw [hu, hu, sub_div]
  have hu_le : ∀ i, u i ≤ u (i + 1) := by
    intro i; have := hu_step i; have := div_nonneg (hδ i).1 hLpos.le; linarith
  -- continuity and integrability
  have hfLip : LipschitzOnWith (Real.toNNReal A) f (Set.Icc 0 1) :=
    LipschitzOnWith.of_dist_le' fun x hx y hy => by
      rw [dist_eq_norm, Real.dist_eq]; exact hfL x hx y hy
  have hfc : ContinuousOn f (Set.Icc 0 1) := hfLip.continuousOn
  have hGc : ContinuousOn (fun y : ℝ => (y : ℂ) * f y) (Set.Icc 0 1) :=
    (Complex.continuous_ofReal.continuousOn).mul hfc
  have hGint : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (fun y : ℝ => (y : ℂ) * f y) MeasureTheory.volume a b :=
    fun a ha b hb => (hGc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hcint : ∀ (c : ℂ) (a b : ℝ),
      IntervalIntegrable (fun y : ℝ => (y : ℂ) * c) MeasureTheory.volume a b :=
    fun c a b => (Complex.continuous_ofReal.mul continuous_const).intervalIntegrable a b
  -- split the integral at the points `u i`
  have hsplit : ∫ y in (0 : ℝ)..1, (y : ℂ) * f y =
      ∑ i ∈ Finset.range N, (∫ y in u i..u (i + 1), (y : ℂ) * f y) +
        ∫ y in u N..1, (y : ℂ) * f y := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k hk => hGint _ (hu_mem k hk.le) _ (hu_mem (k + 1) hk)), hu0,
      intervalIntegral.integral_add_adjacent_intervals
        (hGint _ ⟨le_refl _, zero_le_one⟩ _ (hu_mem N le_rfl))
        (hGint _ (hu_mem N le_rfl) _ ⟨zero_le_one, le_refl _⟩)]
  -- partial sums `S` and the error term `E`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ k,
      S k = ∑ n ∈ Finset.Ioc 0 k, vonMangoldt n ^ 2 / (n : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ k, E k = S k - ℓ k ^ 2 / 2 := ⟨_, fun _ => rfl⟩
  have hE0 : E 0 = 0 := by rw [hE, hS, hℓ0]; simp
  have hEb : ∀ i ≤ N, |E i| ≤ C * L := by
    intro i hi
    rcases lt_or_ge i 2 with h2 | h2
    · have : E i = 0 := by
        interval_cases i
        · exact hE0
        · rw [hE, hS, hℓ]; simp
      rw [this, abs_zero]; exact mul_nonneg hC0.le hLpos.le
    · have h := hC (i : ℝ) (by exact_mod_cast h2)
      rw [Nat.floor_natCast] at h
      rw [hE, hS, hℓ]
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
      rw [← hℓ]; exact (hℓmono hi).trans hℓN
  have hstep : ∀ i, vonMangoldt (i + 1) ^ 2 / ((i + 1 : ℕ) : ℝ) =
      (ℓ (i + 1) ^ 2 / 2 - ℓ i ^ 2 / 2) + (E (i + 1) - E i) := by
    intro i
    rw [hE, hE, hS, hS, Finset.sum_Ioc_succ_top (Nat.zero_le i)]
    ring
  -- rewrite the sum
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ, ∀ i, F i = f (u i) := ⟨_, fun _ => rfl⟩
  have hsum : ∑ n ∈ Finset.Icc 1 N, ((vonMangoldt n ^ 2 / n : ℝ) : ℂ) * f (Real.log n / L) =
      ∑ i ∈ Finset.range N, ((L ^ 2 : ℝ) : ℂ) * (∫ y in u i..u (i + 1), (y : ℂ) * F (i + 1)) +
      ∑ i ∈ Finset.range N, F (i + 1) * ((E (i + 1) : ℂ) - (E i : ℂ)) := by
    rw [sum_Icc_one_eq_sum_range, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_ofReal_mul_const, hstep, hF, hu (i + 1), hu i, ← hℓ (i + 1)]
    have key : L ^ 2 * (((ℓ (i + 1) / L) ^ 2 - (ℓ i / L) ^ 2) / 2) =
        ℓ (i + 1) ^ 2 / 2 - ℓ i ^ 2 / 2 := by
      field_simp
    rw [← key]; push_cast; ring
  rw [hsum, hsplit]
  have hrearr : ∑ i ∈ Finset.range N,
        ((L ^ 2 : ℝ) : ℂ) * (∫ y in u i..u (i + 1), (y : ℂ) * F (i + 1)) +
      ∑ i ∈ Finset.range N, F (i + 1) * ((E (i + 1) : ℂ) - (E i : ℂ)) -
      ((L ^ 2 : ℝ) : ℂ) * (∑ i ∈ Finset.range N, (∫ y in u i..u (i + 1), (y : ℂ) * f y) +
        ∫ y in u N..1, (y : ℂ) * f y) =
      ∑ i ∈ Finset.range N, ((L ^ 2 : ℝ) : ℂ) *
        ((∫ y in u i..u (i + 1), (y : ℂ) * F (i + 1)) - ∫ y in u i..u (i + 1), (y : ℂ) * f y) +
      ∑ i ∈ Finset.range N, F (i + 1) * ((E (i + 1) : ℂ) - (E i : ℂ)) -
      ((L ^ 2 : ℝ) : ℂ) * ∫ y in u N..1, (y : ℂ) * f y := by
    rw [mul_add, Finset.mul_sum]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hrearr]
  -- the Riemann-sum error
  have hD : ∀ i < N, ‖((L ^ 2 : ℝ) : ℂ) * ((∫ y in u i..u (i + 1), (y : ℂ) * F (i + 1)) -
        ∫ y in u i..u (i + 1), (y : ℂ) * f y)‖ ≤ A * (ℓ (i + 1) - ℓ i) := by
    intro i hi
    have hmi := hu_mem i hi.le
    have hmi1 := hu_mem (i + 1) hi
    rw [← intervalIntegral.integral_sub (hcint (F (i + 1)) (u i) (u (i + 1)))
      (hGint _ hmi _ hmi1), norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg L)]
    have hbound : ‖∫ y in u i..u (i + 1), ((y : ℂ) * F (i + 1) - (y : ℂ) * f y)‖ ≤
        (A * (u (i + 1) - u i)) * |u (i + 1) - u i| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le (hu_le i)] at hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hmi.1 hy.1.le, le_trans hy.2 hmi1.2⟩
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy01.1, hF]
      calc y * ‖f (u (i + 1)) - f y‖ ≤ 1 * (A * |u (i + 1) - y|) :=
            mul_le_mul hy01.2 (hfL _ hmi1 _ hy01) (norm_nonneg _) zero_le_one
        _ ≤ A * (u (i + 1) - u i) := by
            rw [one_mul, abs_of_nonneg (sub_nonneg.2 hy.2)]
            exact mul_le_mul_of_nonneg_left (by linarith [hy.1]) hA
    calc L ^ 2 * ‖∫ y in u i..u (i + 1), ((y : ℂ) * F (i + 1) - (y : ℂ) * f y)‖
        ≤ L ^ 2 * ((A * (u (i + 1) - u i)) * |u (i + 1) - u i|) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg L)
      _ = A * (ℓ (i + 1) - ℓ i) ^ 2 := by
          rw [hu_step, abs_of_nonneg (div_nonneg (hδ i).1 hLpos.le)]; field_simp
      _ ≤ A * (ℓ (i + 1) - ℓ i) := mul_le_mul_of_nonneg_left (by nlinarith [hδ i]) hA
  have hX : ‖∑ i ∈ Finset.range N, ((L ^ 2 : ℝ) : ℂ) *
      ((∫ y in u i..u (i + 1), (y : ℂ) * F (i + 1)) - ∫ y in u i..u (i + 1), (y : ℂ) * f y)‖ ≤
        A * L := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i hi => hD i (Finset.mem_range.1 hi)).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htele hA
  -- the error term `E`, by summation by parts
  have hFdiff : ∀ i < N, ‖F (i + 1) - F i‖ ≤ A * ((ℓ (i + 1) - ℓ i) / L) := by
    intro i hi
    rw [hF, hF, ← hu_step]
    refine (hfL _ (hu_mem (i + 1) hi) _ (hu_mem i hi.le)).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.2 (hu_le i))]
  have hY : ‖∑ i ∈ Finset.range N, F (i + 1) * ((E (i + 1) : ℂ) - (E i : ℂ))‖ ≤
      2 * C * A * L := by
    have h : ∑ i ∈ Finset.range N, F (i + 1) * ((E (i + 1) : ℂ) - (E i : ℂ)) =
        F N * (E N : ℂ) - F 0 * (E 0 : ℂ) -
          ∑ i ∈ Finset.range N, (F (i + 1) - F i) * (E i : ℂ) :=
      abel_sum F (fun k => (E k : ℂ)) N
    rw [h, hE0, Complex.ofReal_zero, mul_zero, sub_zero]
    have h1 : ‖F N * (E N : ℂ)‖ ≤ A * (C * L) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hF]
      exact mul_le_mul (hfA _ (hu_mem N le_rfl)) (hEb N le_rfl) (abs_nonneg _) hA
    have h2 : ‖∑ i ∈ Finset.range N, (F (i + 1) - F i) * (E i : ℂ)‖ ≤ C * A * L := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i ∈ Finset.range N, ‖(F (i + 1) - F i) * (E i : ℂ)‖
          ≤ ∑ i ∈ Finset.range N, C * A * (ℓ (i + 1) - ℓ i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := Finset.mem_range.1 hi
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖F (i + 1) - F i‖ * |E i| ≤ (A * ((ℓ (i + 1) - ℓ i) / L)) * (C * L) :=
                  mul_le_mul (hFdiff i hi') (hEb i hi'.le) (abs_nonneg _)
                    (mul_nonneg hA (div_nonneg (hδ i).1 hLpos.le))
              _ = C * A * (ℓ (i + 1) - ℓ i) := by field_simp
        _ = C * A * ∑ i ∈ Finset.range N, (ℓ (i + 1) - ℓ i) := by rw [Finset.mul_sum]
        _ ≤ C * A * L := mul_le_mul_of_nonneg_left htele (mul_nonneg hC0.le hA)
    calc _ ≤ ‖F N * (E N : ℂ)‖ + ‖∑ i ∈ Finset.range N, (F (i + 1) - F i) * (E i : ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ A * (C * L) + C * A * L := add_le_add h1 h2
      _ = 2 * C * A * L := by ring
  -- the tail `∫_{u N}^1` of the integral
  have hZ : ‖((L ^ 2 : ℝ) : ℂ) * ∫ y in u N..1, (y : ℂ) * f y‖ ≤ A * L := by
    have hmN := hu_mem N le_rfl
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg L)]
    have hbound : ‖∫ y in u N..1, (y : ℂ) * f y‖ ≤ A * |1 - u N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro y hy
      rw [Set.uIoc_of_le hmN.2] at hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hmN.1 hy.1.le, hy.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy01.1]
      calc y * ‖f y‖ ≤ 1 * A := mul_le_mul hy01.2 (hfA y hy01) (norm_nonneg _) zero_le_one
        _ = A := one_mul A
    calc L ^ 2 * ‖∫ y in u N..1, (y : ℂ) * f y‖ ≤ L ^ 2 * (A * |1 - u N|) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg L)
      _ = A * L * (L - ℓ N) := by
          rw [abs_of_nonneg (sub_nonneg.2 hmN.2), hu]; field_simp
      _ ≤ A * L * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hA hLpos.le)
      _ = A * L := mul_one _
  calc _ ≤ ‖∑ i ∈ Finset.range N, ((L ^ 2 : ℝ) : ℂ) *
        ((∫ y in u i..u (i + 1), (y : ℂ) * F (i + 1)) - ∫ y in u i..u (i + 1), (y : ℂ) * f y) +
      ∑ i ∈ Finset.range N, F (i + 1) * ((E (i + 1) : ℂ) - (E i : ℂ))‖ +
      ‖((L ^ 2 : ℝ) : ℂ) * ∫ y in u N..1, (y : ℂ) * f y‖ := norm_sub_le _ _
    _ ≤ (A * L + 2 * C * A * L) + A * L :=
        add_le_add ((norm_add_le _ _).trans (add_le_add hX hY)) hZ
    _ = (2 + 2 * C) * A * L := by ring

end TwistedCorrelations.Proof.Sec5
