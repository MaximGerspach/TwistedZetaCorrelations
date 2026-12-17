/-
  Section 3 of the paper: where `A_𝒮(m)` and `Ã_𝒮(m)` can be non-zero.  Lemma 3.1
  [Lemma3.2], the near-diagonal condition Lemma 3.2 [LemmaDraft.2] and Lemma 3.3 [Lemma3.3],
  with the variants used later.

  Proofs, as in the paper.  If `A_𝒮(m) ≠ 0` (or `Ã_𝒮(m) ≠ 0`), the integrand does not vanish
  at some `ξ` with `Σ ξ = -L`.  So `ψ(ξ) ≠ 0`, hence `Σ |ξ_j| ≤ σ`, and every factor is
  non-zero.  With `g_j` vanishing outside `[-R, R]`, `|ξ_j log T ± log m_j| ≤ R/T` for
  `j ∈ 𝒮±`; for `Ã`, also `|ξ_ℓ T log T| ≤ T^{δ/3}` for `ℓ ∈ 𝒮₀`.
  * Lemma 3.1: `log m_j ≤ |ξ_j| log T + R/T` and `2|ξ_j| ≤ |ξ_j| + |Σ_{i ≠ j} ξ_i + L| ≤ σ + L`;
    multiplying, `MN ≤ e^{nR} T^{Σ|ξ_j|} ≤ e^{nR} T^σ`.
  * Lemma 3.2: `log(M/qN) = Σ_{𝒮₊} (ξ_i log T + log m_i) + Σ_{𝒮₋} (ξ_j log T - log m_j)
    + Σ_{𝒮₀} ξ_ℓ log T`, since `Σ ξ + L = 0` and `L log T = log q`.
  * Lemma 3.3: if `aN ≠ bM`, then `|log(bM/aN)| ≥ |bM - aN|/max(bM, aN) ≫ 1/√(abMN) ≫
    T^{-1+δ/2}` by (K2), which contradicts Lemma 3.2 for large `T`.  (If `Ã ≠ 0` then
    `σ ≥ 0`, and (K2) gives `δ ≤ 2`.)
-/
import LeanAI.TwistedCorrelations.Proof.Sec2.Polar
import LeanAI.TwistedCorrelations.Proof.Sec2.Expand

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Sec3.SupportAux

open Expand2

theorem sum_hyp {k : ℕ} (L : ℝ) (u : Fin k → ℝ) : ∑ j, hyp L u j = -L := by
  rw [Fin.sum_univ_succ]
  simp only [hyp, Fin.cons_zero, Fin.cons_succ]
  ring

/-- If `∫ F(ξ) δ(Σ ξ + L) dξ ≠ 0`, then `F ξ ≠ 0` at some `ξ` with `Σ ξ = -L`. -/
theorem exists_of_intDelta_ne_zero {n : ℕ} (hn : 0 < n) {L : ℝ} {F : (Fin n → ℝ) → ℂ}
    (h : intDelta n L F ≠ 0) : ∃ ξ : Fin n → ℝ, F ξ ≠ 0 ∧ ∑ j, ξ j = -L := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  by_contra hc
  push Not at hc
  apply h
  have h0 : ∀ u, F (hyp L u) = 0 := fun u => by
    by_contra hu
    exact hc _ hu (sum_hyp L u)
  rw [intDelta_succ]
  simp [h0]

/-- A point where the integrand of `A_𝒮(m)` does not vanish. -/
theorem A_witness {n : ℕ} (hn : 0 < n) {T q : ℝ} {ψ : (Fin n → ℝ) → ℂ}
    {g : Fin n → ℝ → ℂ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : A T q ψ g S m ≠ 0) :
    ∃ ξ : Fin n → ℝ, ψ ξ ≠ 0 ∧ ∑ j, ξ j = -L T q ∧
      ∀ j, kern T (g j) (S j) (m j) (ξ j) ≠ 0 := by
  have h2 : intDelta n (L T q) (fun ξ => ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j)) ≠ 0 :=
    fun h0 => h (by unfold A; rw [h0, mul_zero])
  obtain ⟨ξ, hξ, hs⟩ := exists_of_intDelta_ne_zero hn h2
  exact ⟨ξ, left_ne_zero_of_mul hξ, hs, fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)⟩

/-- A point where the integrand of `Ã_𝒮(m)` does not vanish. -/
theorem Atil_witness {n : ℕ} (hn : 0 < n) {T q δ : ℝ} {ψ : (Fin n → ℝ) → ℂ}
    {g : Fin n → ℝ → ℂ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : Atil T q δ ψ g S m ≠ 0) :
    ∃ ξ : Fin n → ℝ, ψ ξ ≠ 0 ∧ ∑ j, ξ j = -L T q ∧
      ∀ j, kern T (g j) (S j) (m j) (ξ j) ≠ 0 ∧ cut T δ (S j) (ξ j) ≠ 0 := by
  have h2 : intDelta n (L T q) (fun ξ =>
      ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) * cut T δ (S j) (ξ j)) ≠ 0 :=
    fun h0 => h (by unfold Atil; rw [h0, mul_zero])
  obtain ⟨ξ, hξ, hs⟩ := exists_of_intDelta_ne_zero hn h2
  refine ⟨ξ, left_ne_zero_of_mul hξ, hs, fun j => ?_⟩
  have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hξ) j (Finset.mem_univ j)
  exact ⟨left_ne_zero_of_mul this, right_ne_zero_of_mul this⟩

/-- `|ξ_i log T + log m_i| ≤ R/T` for `i ∈ 𝒮₊`. -/
theorem abs_plus_le {g : ℝ → ℂ} {R T x : ℝ} {m : ℕ} (hR : ∀ x, g x ≠ 0 → |x| ≤ R)
    (hT : 0 < T) (h : kern T g Kind.plus m x ≠ 0) :
    |x * Real.log T + Real.log m| ≤ R / T := by
  have h1 := hR (x * T * Real.log T + T * Real.log m) h
  rw [show x * T * Real.log T + T * Real.log m = (x * Real.log T + Real.log m) * T by ring,
    abs_mul, abs_of_pos hT] at h1
  rwa [le_div_iff₀ hT]

/-- `|ξ_j log T - log m_j| ≤ R/T` for `j ∈ 𝒮₋`. -/
theorem abs_minus_le {g : ℝ → ℂ} {R T x : ℝ} {m : ℕ} (hR : ∀ x, g x ≠ 0 → |x| ≤ R)
    (hT : 0 < T) (h : kern T g Kind.minus m x ≠ 0) :
    |x * Real.log T - Real.log m| ≤ R / T := by
  have h1 := hR (x * T * Real.log T - T * Real.log m) h
  rw [show x * T * Real.log T - T * Real.log m = (x * Real.log T - Real.log m) * T by ring,
    abs_mul, abs_of_pos hT] at h1
  rwa [le_div_iff₀ hT]

/-- `|ξ_ℓ log T| ≤ T^{δ/3}/T` for `ℓ ∈ 𝒮₀`. -/
theorem abs_zero_le {T δ x : ℝ} (hT : 0 < T) (h : cut T δ Kind.zero x ≠ 0) :
    |x * Real.log T| ≤ T ^ (δ / 3) / T := by
  have h1 : |x * T * Real.log T| ≤ T ^ (δ / 3) := by
    by_contra hc
    exact h (by simp only [cut, hc, ↓reduceIte])
  rw [show x * T * Real.log T = (x * Real.log T) * T by ring, abs_mul, abs_of_pos hT] at h1
  rwa [le_div_iff₀ hT]

/-- For `j ∈ 𝒮₊ ∪ 𝒮₋`: `log m_j ≤ |ξ_j| log T + |R|`. -/
theorem log_le {g : ℝ → ℂ} {R T x : ℝ} {k : Kind} {m : ℕ} (hR : ∀ x, g x ≠ 0 → |x| ≤ R)
    (hT : 1 < T) (hk : k ≠ Kind.zero) (h : kern T g k m x ≠ 0) :
    Real.log m ≤ |x| * Real.log T + |R| := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hRT : R / T ≤ |R| := by
    rw [div_le_iff₀ hT0]
    have := mul_le_mul_of_nonneg_left hT.le (abs_nonneg R)
    linarith [le_abs_self R]
  have hx1 : -(|x| * Real.log T) ≤ x * Real.log T := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le x) hlog.le
  have hx2 : x * Real.log T ≤ |x| * Real.log T :=
    mul_le_mul_of_nonneg_right (le_abs_self x) hlog.le
  cases k with
  | plus => have := abs_le.1 (abs_plus_le hR hT0 h); linarith [this.1, this.2]
  | minus => have := abs_le.1 (abs_minus_le hR hT0 h); linarith [this.1, this.2]
  | zero => exact absurd rfl hk

/-- `2|ξ_j| ≤ |ξ_j| + |Σ_{i ≠ j} ξ_i + L| ≤ σ + L`. -/
theorem two_abs_le {n : ℕ} {ξ : Fin n → ℝ} {σ L : ℝ} (hL : 0 ≤ L) (hs : ∑ j, |ξ j| ≤ σ)
    (hsum : ∑ j, ξ j = -L) (j : Fin n) : 2 * |ξ j| ≤ σ + L := by
  have h1 := Finset.add_sum_erase Finset.univ ξ (Finset.mem_univ j)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => |ξ i|) (Finset.mem_univ j)
  have h3 := abs_le.1 (Finset.abs_sum_le_sum_abs ξ (Finset.univ.erase j))
  have h5 : |ξ j| ≤ L + ∑ i ∈ Finset.univ.erase j, |ξ i| :=
    abs_le.2 ⟨by linarith [h3.1, h3.2], by linarith [h3.1, h3.2]⟩
  linarith

theorem Mp_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) : 0 < Mp S m :=
  Finset.prod_pos fun j hj => hm j (by rw [(Finset.mem_filter.1 hj).2]; simp)

theorem Nm_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) : 0 < Nm S m :=
  Finset.prod_pos fun j hj => hm j (by rw [(Finset.mem_filter.1 hj).2]; simp)

theorem log_Mp {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) :
    Real.log (Mp S m : ℝ) = ∑ j, if S j = Kind.plus then Real.log (m j) else 0 := by
  rw [Mp, Nat.cast_prod, Real.log_prod, Finset.sum_filter]
  intro j hj
  exact Nat.cast_ne_zero.2 (hm j (by rw [(Finset.mem_filter.1 hj).2]; simp)).ne'

theorem log_Nm {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) :
    Real.log (Nm S m : ℝ) = ∑ j, if S j = Kind.minus then Real.log (m j) else 0 := by
  rw [Nm, Nat.cast_prod, Real.log_prod, Finset.sum_filter]
  intro j hj
  exact Nat.cast_ne_zero.2 (hm j (by rw [(Finset.mem_filter.1 hj).2]; simp)).ne'

/-- Lemma 3.1 at a point `ξ` of the support where all factors `±` are non-zero. -/
theorem bounds {n : ℕ} {g : Fin n → ℝ → ℂ} {R : ℝ} (hR : ∀ j x, g j x ≠ 0 → |x| ≤ R)
    {T q σ : ℝ} (hT : 1 < T) (hq : 1 ≤ q) {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) {ξ : Fin n → ℝ} (hσ : ∑ j, |ξ j| ≤ σ)
    (hsum : ∑ j, ξ j = -L T q) (hk : ∀ j, kern T (g j) (S j) (m j) (ξ j) ≠ 0) :
    (∀ j, S j ≠ Kind.zero → (m j : ℝ) ≤ Real.exp (n * |R|) * T ^ ((σ + L T q) / 2)) ∧
      ((Mp S m : ℝ) * Nm S m ≤ Real.exp (n * |R|) * T ^ σ) := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hL : 0 ≤ L T q := div_nonneg (Real.log_nonneg hq) hlog.le
  have hlm : ∀ j, S j ≠ Kind.zero → Real.log (m j) ≤ |ξ j| * Real.log T + |R| :=
    fun j hj => log_le (hR j) hT hj (hk j)
  constructor
  · intro j hj
    have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Fin.pos j)
    have h2 := two_abs_le hL hσ hsum j
    have hmj : (0 : ℝ) < m j := by exact_mod_cast hm j hj
    rw [← Real.exp_log hmj, Real.rpow_def_of_pos hT0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : |ξ j| * Real.log T ≤ (σ + L T q) / 2 * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) hlog.le
    have h4 : |R| ≤ n * |R| := le_mul_of_one_le_left (abs_nonneg R) hn
    linarith [hlm j hj]
  · have hM : (0 : ℝ) < Mp S m := by exact_mod_cast Mp_pos hm
    have hN : (0 : ℝ) < Nm S m := by exact_mod_cast Nm_pos hm
    rw [← Real.exp_log (mul_pos hM hN), Real.rpow_def_of_pos hT0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_mul hM.ne' hN.ne', log_Mp hm, log_Nm hm, ← Finset.sum_add_distrib]
    have h1 : ∀ j, ((if S j = Kind.plus then Real.log (m j) else 0) +
        if S j = Kind.minus then Real.log (m j) else 0) ≤ |ξ j| * Real.log T + |R| := by
      intro j
      have h0 : 0 ≤ |ξ j| * Real.log T := mul_nonneg (abs_nonneg _) hlog.le
      cases hSj : S j with
      | plus => simpa using hlm j (by rw [hSj]; simp)
      | minus => simpa using hlm j (by rw [hSj]; simp)
      | zero => simp; linarith [abs_nonneg R]
    have h2 : (∑ j, |ξ j|) * Real.log T ≤ σ * Real.log T :=
      mul_le_mul_of_nonneg_right hσ hlog.le
    calc ∑ j, ((if S j = Kind.plus then Real.log (m j) else 0) +
          if S j = Kind.minus then Real.log (m j) else 0)
        ≤ ∑ j, (|ξ j| * Real.log T + |R|) := Finset.sum_le_sum fun j _ => h1 j
      _ = (∑ j, |ξ j|) * Real.log T + n * |R| := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ n * |R| + Real.log T * σ := by linarith

/-- Lemma 3.2 [LemmaDraft.2] at a point `ξ` of the hyperplane where all factors are non-zero. -/
theorem near_diag {n : ℕ} {g : Fin n → ℝ → ℂ} {R : ℝ} (hR : ∀ j x, g j x ≠ 0 → |x| ≤ R)
    {T q δ : ℝ} (hT : 1 < T) (hq : 1 ≤ q) (hδ : 0 ≤ δ) {S : Fin n → Kind} {m : Fin n → ℕ}
    (hm : ∀ j, S j ≠ Kind.zero → 0 < m j) {ξ : Fin n → ℝ} (hsum : ∑ j, ξ j = -L T q)
    (hk : ∀ j, kern T (g j) (S j) (m j) (ξ j) ≠ 0 ∧ cut T δ (S j) (ξ j) ≠ 0) :
    |Real.log ((Mp S m : ℝ) / (q * Nm S m))| ≤ n * (|R| + 1) * T ^ (-1 + δ / 3) := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hM : (0 : ℝ) < Mp S m := by exact_mod_cast Mp_pos hm
  have hN : (0 : ℝ) < Nm S m := by exact_mod_cast Nm_pos hm
  have hq0 : 0 < q := by linarith
  have hE : T ^ (-1 + δ / 3) = T ^ (δ / 3) / T := by
    rw [Real.rpow_add hT0, Real.rpow_neg_one, ← div_eq_inv_mul]
  have hTd : 1 ≤ T ^ (δ / 3) := Real.one_le_rpow hT.le (by linarith)
  have hlq : Real.log q = -(∑ j, ξ j) * Real.log T := by
    rw [hsum, neg_neg, L, div_mul_cancel₀ _ hlog.ne']
  have heq : Real.log ((Mp S m : ℝ) / (q * Nm S m)) = ∑ j, (ξ j * Real.log T +
      ((if S j = Kind.plus then Real.log (m j) else 0) -
        if S j = Kind.minus then Real.log (m j) else 0)) := by
    rw [Real.log_div hM.ne' (mul_pos hq0 hN).ne', Real.log_mul hq0.ne' hN.ne',
      log_Mp hm, log_Nm hm, hlq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hRT : R / T ≤ (|R| + 1) * T ^ (-1 + δ / 3) := by
    rw [hE, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hT0.le
    nlinarith [le_abs_self R, abs_nonneg R]
  have h1 : ∀ j, |ξ j * Real.log T + ((if S j = Kind.plus then Real.log (m j) else 0) -
      if S j = Kind.minus then Real.log (m j) else 0)| ≤ (|R| + 1) * T ^ (-1 + δ / 3) := by
    intro j
    obtain ⟨hk1, hk2⟩ := hk j
    cases hSj : S j with
    | plus =>
      rw [hSj] at hk1
      rw [show ((if Kind.plus = Kind.plus then Real.log (m j) else 0) -
        if Kind.plus = Kind.minus then Real.log (m j) else 0) = Real.log (m j) by simp]
      exact (abs_plus_le (hR j) hT0 hk1).trans hRT
    | minus =>
      rw [hSj] at hk1
      rw [show ((if Kind.minus = Kind.plus then Real.log (m j) else 0) -
        if Kind.minus = Kind.minus then Real.log (m j) else 0) = -Real.log (m j) by simp,
        ← sub_eq_add_neg]
      exact (abs_minus_le (hR j) hT0 hk1).trans hRT
    | zero =>
      rw [hSj] at hk2
      rw [show ((if Kind.zero = Kind.plus then Real.log (m j) else 0) -
        if Kind.zero = Kind.minus then Real.log (m j) else 0) = 0 by simp, add_zero]
      refine (abs_zero_le hT0 hk2).trans ?_
      rw [hE]
      exact le_mul_of_one_le_left (div_nonneg (by linarith) hT0.le)
        (by linarith [abs_nonneg R])
  rw [heq]
  calc _ ≤ ∑ j, |ξ j * Real.log T + ((if S j = Kind.plus then Real.log (m j) else 0) -
          if S j = Kind.minus then Real.log (m j) else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (|R| + 1) * T ^ (-1 + δ / 3) := Finset.sum_le_sum fun j _ => h1 j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- If `x ≥ y + 1 > 1` and `log x - log y ≤ 1`, then `e x y (log x - log y)² ≥ 1`. -/
theorem one_le_aux {x y : ℝ} (hy : 0 < y) (hxy : y + 1 ≤ x)
    (h1 : Real.log x - Real.log y ≤ 1) :
    1 ≤ Real.exp 1 * (x * y) * (Real.log x - Real.log y) ^ 2 := by
  have hx : 0 < x := by linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h2
  have h3 : 1 ≤ x * (Real.log x - Real.log y) := by
    have h4 : x * (Real.log y - Real.log x) ≤ y - x :=
      calc x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h2 hx.le
        _ = y - x := by rw [mul_sub, mul_div_cancel₀ _ hx.ne', mul_one]
    linarith
  have h5 : x ≤ Real.exp 1 * y := by
    have := Real.exp_le_exp.2 (show Real.log x ≤ 1 + Real.log y by linarith)
    rwa [Real.exp_add, Real.exp_log hx, Real.exp_log hy] at this
  have h6 : 0 ≤ (Real.log x - Real.log y) ^ 2 := sq_nonneg _
  calc (1 : ℝ) ≤ (x * (Real.log x - Real.log y)) ^ 2 := by nlinarith
    _ = x * x * (Real.log x - Real.log y) ^ 2 := by ring
    _ ≤ (Real.exp 1 * y) * x * (Real.log x - Real.log y) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ h6
        exact mul_le_mul_of_nonneg_right h5 hx.le
    _ = _ := by ring

end Sec3.SupportAux

open Sec3.SupportAux in
/-- **Lemma 3.1**, parts (i) and (ii) [Lemma3.2] (analogue of [RS1, Lemma 3.2]): if
`A_𝒮^{(q)}(m,T) ≠ 0` then `m_j ≪ T^{(σ+L)/2}` for `j ∈ 𝒮₊ ∪ 𝒮₋`, and `MN ≪ T^σ`. -/
theorem Lemma3_2 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 1 < T → ∀ q, 1 ≤ q → ∀ σ (ψ : (Fin n → ℝ) → ℂ), SuppIn σ ψ →
      ∀ (S : Fin n → Kind) (m : Fin n → ℕ), (∀ j, S j ≠ Kind.zero → 0 < m j) →
        A T q ψ g S m ≠ 0 →
          (∀ j, S j ≠ Kind.zero → (m j : ℝ) ≤ C * T ^ ((σ + L T q) / 2)) ∧
            ((Mp S m : ℝ) * Nm S m ≤ C * T ^ σ) := by
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  refine ⟨Real.exp (n * |R|), Real.exp_pos _, fun T hT q hq σ ψ hs S m hm hA => ?_⟩
  obtain ⟨ξ, hψ, hsum, hk⟩ := A_witness hn hA
  exact bounds hR hT hq hm (hs ξ hψ) hsum hk

namespace Sec3

/-- Lemma 3.1 for `Ã_𝒮(m) ≠ 0`. -/
theorem Lemma3_2_til {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 1 < T → ∀ q, 1 ≤ q → ∀ δ σ (ψ : (Fin n → ℝ) → ℂ), SuppIn σ ψ →
      ∀ (S : Fin n → Kind) (m : Fin n → ℕ), (∀ j, S j ≠ Kind.zero → 0 < m j) →
        Atil T q δ ψ g S m ≠ 0 →
          (∀ j, S j ≠ Kind.zero → (m j : ℝ) ≤ C * T ^ ((σ + L T q) / 2)) ∧
            ((Mp S m : ℝ) * Nm S m ≤ C * T ^ σ) := by
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  refine ⟨Real.exp (n * |R|), Real.exp_pos _, fun T hT q hq δ σ ψ hs S m hm hA => ?_⟩
  obtain ⟨ξ, hψ, hsum, hk⟩ := SupportAux.Atil_witness hn hA
  exact SupportAux.bounds hR hT hq hm (hs ξ hψ) hsum fun j => (hk j).1

/-- Lemma 3.1 for `A_𝒮(m) - Ã_𝒮(m) ≠ 0`. -/
theorem Lemma3_2_sub {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 1 < T → ∀ q, 1 ≤ q → ∀ δ σ (ψ : (Fin n → ℝ) → ℂ), SuppIn σ ψ →
      ∀ (S : Fin n → Kind) (m : Fin n → ℕ), (∀ j, S j ≠ Kind.zero → 0 < m j) →
        A T q ψ g S m - Atil T q δ ψ g S m ≠ 0 →
          (∀ j, S j ≠ Kind.zero → (m j : ℝ) ≤ C * T ^ ((σ + L T q) / 2)) ∧
            ((Mp S m : ℝ) * Nm S m ≤ C * T ^ σ) := by
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  refine ⟨Real.exp (n * |R|), Real.exp_pos _, fun T hT q hq δ σ ψ hs S m hm hA => ?_⟩
  by_cases hA0 : A T q ψ g S m = 0
  · rw [hA0, zero_sub, neg_ne_zero] at hA
    obtain ⟨ξ, hψ, hsum, hk⟩ := SupportAux.Atil_witness hn hA
    exact SupportAux.bounds hR hT hq hm (hs ξ hψ) hsum fun j => (hk j).1
  · obtain ⟨ξ, hψ, hsum, hk⟩ := SupportAux.A_witness hn hA0
    exact SupportAux.bounds hR hT hq hm (hs ξ hψ) hsum hk

/-- Outside the finite set `{m : m_j ≤ B + 1}`, the terms of `Σ_m wt_𝒮(m) Ã_𝒮(m)` vanish
(as `Expand2.wt_mul_A_eq_zero` for `A`). -/
theorem wt_mul_Atil_eq_zero {n : ℕ} {g : Fin n → ℝ → ℂ} {R : ℝ}
    (hR : ∀ j x, g j x ≠ 0 → |x| ≤ R) {T q δ σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ}
    (hs : SuppIn σ ψ) (S : Fin n → Kind) {m : Fin n → ℕ}
    (hm : m ∉ Fintype.piFinset fun _ => Finset.range (Expand2.bound T σ R + 2)) :
    wt S m * Atil T q δ ψ g S m = 0 := by
  rw [Fintype.mem_piFinset, not_forall] at hm
  obtain ⟨j, hj⟩ := hm
  by_cases hSj : S j = Kind.zero
  · have hw : wt S m = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hSj]
      have : m j ≠ 1 := fun h => hj (h ▸ Expand2.one_mem_range _)
      simp [wt1, this]
    rw [hw, zero_mul]
  · have hF : (fun ξ : Fin n → ℝ =>
        ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) * cut T δ (S j) (ξ j)) = fun _ => 0 := by
      funext ξ
      by_cases hψ : ψ ξ = 0
      · simp [hψ]
      · have hξ : |ξ j| ≤ σ := (Finset.single_le_sum (f := fun i => |ξ i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (hs ξ hψ)
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
        rw [Expand2.kern_eq_zero (hR j) hT hξ hSj (Expand2.exp_lt_of_notMem_range hj),
          zero_mul]
    unfold Atil
    rw [hF]
    cases n with
    | zero => exact j.elim0
    | succ k => rw [Expand2.intDelta_zero_fun, mul_zero, mul_zero]

end Sec3

/-- **Lemma 3.2** [LemmaDraft.2], the near-diagonal condition: if `Ã_𝒮^{(q)}(m,T) ≠ 0` then
`|log(M/qN)| ≪ T^{-1+δ/3}`. -/
theorem LemmaDraft_2 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) :
    ∃ C : ℝ, 0 < C ∧ ∀ T, 1 < T → ∀ q, 1 ≤ q → ∀ δ, 0 ≤ δ → ∀ σ (ψ : (Fin n → ℝ) → ℂ),
      SuppIn σ ψ → ∀ (S : Fin n → Kind) (m : Fin n → ℕ), (∀ j, S j ≠ Kind.zero → 0 < m j) →
        Atil T q δ ψ g S m ≠ 0 →
          |Real.log ((Mp S m : ℝ) / (q * Nm S m))| ≤ C * T ^ (-1 + δ / 3) := by
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  refine ⟨n * (|R| + 1), mul_pos (Nat.cast_pos.2 hn) (by positivity),
    fun T hT q hq δ hδ σ ψ hs S m hm hA => ?_⟩
  obtain ⟨ξ, -, hsum, hk⟩ := Sec3.SupportAux.Atil_witness hn hA
  exact Sec3.SupportAux.near_diag hR hT hq hδ hm hsum hk

/-- **Lemma 3.3** [Lemma3.3] (analogue of [RS1, Lemma 3.3]): for rational `q = a/b`, only the
diagonal `aN = bM` remains in `C̃`. -/
theorem Lemma3_3 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ (a b : ℕ) (σ : ℝ) (ψ : (Fin n → ℝ) → ℂ),
      0 < b → b ≤ a → Nat.Coprime a b → K2 T a b δ σ → SuppIn σ ψ →
      ∀ (S : Fin n → Kind) (m : Fin n → ℕ), (∀ j, S j ≠ Kind.zero → 0 < m j) →
        Atil T ((a : ℝ) / b) δ ψ g S m ≠ 0 → a * Nm S m = b * Mp S m := by
  obtain ⟨C₁, hC₁, h₁⟩ := LemmaDraft_2 hn hg
  obtain ⟨C₂, hC₂, h₂⟩ := Sec3.Lemma3_2_til hn hg
  have hK1 : 0 ≤ Real.exp 1 * C₂ * C₁ ^ 2 := by positivity
  refine ⟨max 2 ((C₁ + Real.exp 1 * C₂ * C₁ ^ 2 + 1) ^ (δ / 6)⁻¹),
    fun T hT a b σ ψ hb hba hab hK2 hs S m hm hA => ?_⟩
  have hT1 : 1 < T := by linarith [le_max_left 2 ((C₁ + Real.exp 1 * C₂ * C₁ ^ 2 + 1) ^ (δ / 6)⁻¹)]
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT1
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 (by omega)
  have hq : 1 ≤ (a : ℝ) / b := (one_le_div hb0).2 (Nat.cast_le.2 hba)
  have hM : (0 : ℝ) < Mp S m := by exact_mod_cast Sec3.SupportAux.Mp_pos hm
  have hN : (0 : ℝ) < Nm S m := by exact_mod_cast Sec3.SupportAux.Nm_pos hm
  -- `Ã ≠ 0` forces `σ ≥ 0`, so (K2) gives `δ ≤ 2` and `ab ≤ T^{2-δ-σ}`.
  have hσ : 0 ≤ σ := by
    obtain ⟨ξ, hψ, -, -⟩ := Sec3.SupportAux.Atil_witness hn hA
    exact (Finset.sum_nonneg fun j _ => abs_nonneg (ξ j)).trans (hs ξ hψ)
  have hab1 : (1 : ℝ) ≤ a * b := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ a by omega)) (by exact_mod_cast hb)
  unfold K2 at hK2
  have hδ2 : δ ≤ 2 := by
    have : 0 ≤ Real.log ((a : ℝ) * b) / Real.log T := div_nonneg (Real.log_nonneg hab1) hlog.le
    linarith
  have hlab : Real.log ((a : ℝ) * b) ≤ Real.log T * (2 - δ - σ) := by
    have := (div_le_iff₀ hlog).1 (show Real.log ((a : ℝ) * b) / Real.log T ≤ 2 - δ - σ by
      linarith)
    linarith
  have habT : (a : ℝ) * b ≤ T ^ (2 - δ - σ) := by
    calc (a : ℝ) * b = Real.exp (Real.log ((a : ℝ) * b)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log T * (2 - δ - σ)) := Real.exp_le_exp.2 hlab
      _ = T ^ (2 - δ - σ) := (Real.rpow_def_of_pos hT0 _).symm
  -- The bounds of Lemma 3.2 [LemmaDraft.2] and Lemma 3.1 [Lemma3.2].
  have hlogq := h₁ T hT1 ((a : ℝ) / b) hq δ hδ.le σ ψ hs S m hm hA
  have hMN := (h₂ T hT1 ((a : ℝ) / b) hq δ σ ψ hs S m hm hA).2
  have hx : (Mp S m : ℝ) / ((a : ℝ) / b * Nm S m) = (b * Mp S m) / (a * Nm S m) := by
    field_simp
  rw [hx, Real.log_div (by positivity) (by positivity)] at hlogq
  -- `T^{δ/6} ≥ K`.
  have hu : C₁ + Real.exp 1 * C₂ * C₁ ^ 2 + 1 ≤ T ^ (δ / 6) := by
    calc C₁ + Real.exp 1 * C₂ * C₁ ^ 2 + 1
        = ((C₁ + Real.exp 1 * C₂ * C₁ ^ 2 + 1) ^ (δ / 6)⁻¹) ^ (δ / 6) :=
          (Real.rpow_inv_rpow (by positivity) (by positivity)).symm
      _ ≤ T ^ (δ / 6) := Real.rpow_le_rpow (by positivity) (le_max_right _ _ |>.trans hT)
          (by positivity)
  have hEu : T ^ (-1 + δ / 3) * T ^ (δ / 6) ≤ 1 := by
    rw [← Real.rpow_add hT0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hT1.le (by linarith)
  have hE0 : 0 ≤ T ^ (-1 + δ / 3) := by positivity
  have hC₁E : C₁ * T ^ (-1 + δ / 3) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show C₁ ≤ T ^ (δ / 6) by linarith) hE0
    linarith
  have hℓ1 := abs_le.1 (hlogq.trans hC₁E)
  have hkey : T ^ (-1 + δ / 3) * T ^ (-1 + δ / 3) * T ^ (2 - δ) * (T ^ (δ / 6) * T ^ (δ / 6))
      = 1 := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_add hT0,
      show -1 + δ / 3 + (-1 + δ / 3) + (2 - δ) + (δ / 6 + δ / 6) = 0 by ring, Real.rpow_zero]
  have hxy : ((b : ℝ) * Mp S m) * (a * Nm S m) ≤ C₂ * T ^ (2 - δ) := by
    calc ((b : ℝ) * Mp S m) * (a * Nm S m) = ((a : ℝ) * b) * (Mp S m * Nm S m) := by ring
      _ ≤ T ^ (2 - δ - σ) * (C₂ * T ^ σ) := mul_le_mul habT hMN (by positivity) (by positivity)
      _ = C₂ * T ^ (2 - δ) := by
        rw [mul_left_comm, ← Real.rpow_add hT0, show 2 - δ - σ + σ = 2 - δ by ring]
  have hsq : (Real.log ((b : ℝ) * Mp S m) - Real.log ((a : ℝ) * Nm S m)) ^ 2 ≤
      (C₁ * T ^ (-1 + δ / 3)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlogq 2
  -- If `aN ≠ bM`, then `1 ≤ e · bM · aN · log(bM/aN)²`.
  by_contra hne
  have hmain : 1 ≤ Real.exp 1 * (((b : ℝ) * Mp S m) * (a * Nm S m)) *
      (Real.log ((b : ℝ) * Mp S m) - Real.log ((a : ℝ) * Nm S m)) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have h' : (a : ℝ) * Nm S m + 1 ≤ b * Mp S m := by exact_mod_cast h
      exact Sec3.SupportAux.one_le_aux (by positivity) h' (by linarith)
    · have h' : (b : ℝ) * Mp S m + 1 ≤ a * Nm S m := by exact_mod_cast h
      have := Sec3.SupportAux.one_le_aux (by positivity) h' (by linarith)
      calc (1 : ℝ) ≤ _ := this
        _ = _ := by ring
  have hfin : T ^ (δ / 6) * T ^ (δ / 6) ≤ Real.exp 1 * C₂ * C₁ ^ 2 := by
    calc T ^ (δ / 6) * T ^ (δ / 6) = 1 * (T ^ (δ / 6) * T ^ (δ / 6)) := (one_mul _).symm
      _ ≤ (Real.exp 1 * (((b : ℝ) * Mp S m) * (a * Nm S m)) *
          (Real.log ((b : ℝ) * Mp S m) - Real.log ((a : ℝ) * Nm S m)) ^ 2) *
            (T ^ (δ / 6) * T ^ (δ / 6)) := mul_le_mul_of_nonneg_right hmain (by positivity)
      _ ≤ (Real.exp 1 * (C₂ * T ^ (2 - δ)) * (C₁ * T ^ (-1 + δ / 3)) ^ 2) *
            (T ^ (δ / 6) * T ^ (δ / 6)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hxy (by positivity)) hsq (sq_nonneg _)
            (by positivity)
      _ = Real.exp 1 * C₂ * C₁ ^ 2 * (T ^ (-1 + δ / 3) * T ^ (-1 + δ / 3) * T ^ (2 - δ) *
            (T ^ (δ / 6) * T ^ (δ / 6))) := by ring
      _ = _ := by rw [hkey, mul_one]
  have hu1 : 1 ≤ T ^ (δ / 6) := by linarith
  have := mul_le_mul_of_nonneg_left hu1 (show 0 ≤ T ^ (δ / 6) by positivity)
  linarith

end TwistedCorrelations.Proof
