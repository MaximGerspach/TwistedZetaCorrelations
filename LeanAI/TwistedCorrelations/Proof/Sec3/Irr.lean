/-
  Section 3 of the paper: Proposition 3.8 [Prop3.1++Irr], irrational twists.

  Proof, following the paper.  `C_n^{(q)} = Csum + O(T^{σ/2} (log T)^n)` (`polarTerms`,
  `Cnopol_eq_Csum`), and `T^{σ/2} ≤ T^{1-δ/2}/√q` by (K3), since `T^{L/2} = √q`.  The sum
  over `m` in `Csum` is finite (`Expand2.wt_mul_A_eq_zero`), and only `m` with `MN ≪ T^σ`
  contribute (`Lemma3_2`).  Let `C₁` be the constant of `LemmaDraft_2`, and split each sum
  over `m` by `|log(M/qN)| ≤ η := C₁ T^{-1+δ/3}` (`Σ_near`) or `> η` (`Σ_far`).
  * `Σ_far`: there `Ã_𝒮(m) = 0` (`LemmaDraft_2`), so the second bound of `Lemma3_4` bounds
    `A_𝒮(m)`.  Group by `(M, N)` (`Sec3.sum_wt_le`) and apply `Sec3.far_sum_le`:
    `≪ (log T)^{n+1} (T^{σ/2} + T^{1-δ/3}/√q)`.
  * `Σ_near`: the trivial bound `A_𝒮(m) ≪ T (log T)^n/(log T)^{|𝒮±|}` (`Sec3.norm_A_le`), and
    `ω(MN) ≤ n` (`Sec3.numPrimeFactors_of_wt_ne_zero`).  (K4) excludes the pairs with
    `N ≤ T^{δ/6}`, since `η < T^{-1+δ/2}` for large `T`.  `Sec3.near_sum_le` with
    `H₀ = T^{δ/6}` gives `≪ T (log T)^{n+1} (T^{-δ/6}/√q + T^{-1+δ/3} T^{σ/2})
    ≪ T^{1-δ/6} (log T)^{n+1}/√q`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec3.Support
import LeanAI.TwistedCorrelations.Proof.Sec3.Lemma34
import LeanAI.TwistedCorrelations.Proof.Sec3.Group
import LeanAI.TwistedCorrelations.Proof.Sec3.SumsIrr

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Sec3.IrrAux

/-- The weight of a pair `(M, N)` in `Σ_far`. -/
def Ff (q X η : ℝ) (M N : ℕ) : ℝ :=
  if (M : ℝ) * N ≤ X ∧ η < |Real.log ((M : ℝ) / (q * N))| then
    1 / |Real.log ((M : ℝ) / (q * N))| else 0

/-- The weight of a pair `(M, N)` in `Σ_near`. -/
def Fn (n : ℕ) (q X η : ℝ) (M N : ℕ) : ℝ :=
  if (M : ℝ) * N ≤ X ∧ numPrimeFactors (M * N) ≤ n ∧ |Real.log ((M : ℝ) / (q * N))| ≤ η then 1
  else 0

theorem Ff_nonneg (q X η : ℝ) (M N : ℕ) : 0 ≤ Ff q X η M N := by
  unfold Ff; split_ifs <;> positivity

theorem Fn_nonneg (n : ℕ) (q X η : ℝ) (M N : ℕ) : 0 ≤ Fn n q X η M N := by
  unfold Fn; split_ifs <;> norm_num

/-- `Sec3.far_sum_le` for the weight `Ff`. -/
theorem far_le : ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q → ∀ X : ℝ, 1 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
    ∀ K : ℕ, ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        Ff q X η M N / Real.sqrt ((M : ℝ) * N) ≤
      C * (Real.sqrt X * (1 + Real.log X + Real.log (1 / η)) +
        (1 + Real.log X) / (Real.sqrt q * η)) := by
  obtain ⟨C, hC⟩ := far_sum_le
  refine ⟨C, fun q hq X hX η hη hη2 K => le_trans ?_ (hC q hq X hX η hη hη2 K)⟩
  refine Finset.sum_le_sum fun M _ => Finset.sum_le_sum fun N _ => ?_
  unfold Ff
  by_cases h1 : (M : ℝ) * N ≤ X ∧ η < |Real.log ((M : ℝ) / (q * N))|
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, h1.2.le⟩, div_div, mul_comm]
  · rw [ite_eq_right h1, zero_div]
    split_ifs <;> positivity

/-- `Sec3.near_sum_le` for the weight `Fn`. -/
theorem near_le : ∃ C : ℝ, ∀ (n : ℕ) (q : ℝ), 1 ≤ q → ∀ X : ℝ, 1 ≤ X →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ H₀ : ℝ, 1 ≤ H₀ →
    (∀ M N : ℕ, 0 < M → 0 < N → numPrimeFactors (M * N) ≤ n → (N : ℝ) ≤ H₀ →
      η < |Real.log ((M : ℝ) / (q * N))|) → ∀ K : ℕ,
      ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, Fn n q X η M N / Real.sqrt ((M : ℝ) * N) ≤
        C * (1 + Real.log X) * (1 / (Real.sqrt q * H₀) + η * Real.sqrt X) := by
  obtain ⟨C, hC⟩ := near_sum_le
  refine ⟨C, fun n q hq X hX η hη hη2 H₀ hH₀ hK K =>
    le_trans (le_of_eq ?_) (hC n q hq X hX η hη hη2 H₀ hH₀ hK K)⟩
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  unfold Fn
  split_ifs <;> simp

/-- `T^{L/2} = √q`. -/
theorem rpow_L_half {T q : ℝ} (hT : 1 < T) (hq : 0 < q) : T ^ (L T q / 2) = Real.sqrt q := by
  have hT0 : 0 < T := by linarith
  have h1 : T ^ L T q = q := by
    rw [Real.rpow_def_of_pos hT0, L, mul_div_cancel₀ _ (Real.log_pos hT).ne', Real.exp_log hq]
  rw [Real.sqrt_eq_rpow]
  calc T ^ (L T q / 2) = (T ^ L T q) ^ (1 / (2 : ℝ)) := by
        rw [← Real.rpow_mul hT0.le]; ring_nf
    _ = q ^ (1 / (2 : ℝ)) := by rw [h1]

/-- (K3) gives `T^{σ/2} ≤ T^{1-δ/2}/√q`. -/
theorem rpow_half_le {T q δ σ : ℝ} (hT : 1 < T) (hq : 0 < q) (h3 : K3 T q δ σ) :
    T ^ (σ / 2) ≤ T ^ (1 - δ / 2) / Real.sqrt q := by
  rw [← rpow_L_half hT hq, ← Real.rpow_sub (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hT.le
  unfold K3 at h3
  linarith

theorem rpow_e1 {T : ℝ} (hT : 0 < T) (δ : ℝ) : T ^ (1 - δ / 6) = T / T ^ (δ / 6) := by
  rw [Real.rpow_sub hT, Real.rpow_one]

theorem rpow_e2 {T : ℝ} (hT : 0 < T) (δ : ℝ) : T ^ (-1 + δ / 3) = (T ^ (δ / 6)) ^ 2 / T := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le,
    show -1 + δ / 3 = δ / 6 * ((2 : ℕ) : ℝ) - 1 by push_cast; ring, Real.rpow_sub hT,
    Real.rpow_one]

theorem rpow_e3 {T : ℝ} (hT : 0 < T) (δ : ℝ) : T ^ (1 - δ / 2) = T / (T ^ (δ / 6)) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le,
    show 1 - δ / 2 = 1 - δ / 6 * ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub hT,
    Real.rpow_one]

theorem rpow_e4 {T : ℝ} (hT : 0 < T) (δ : ℝ) : T ^ (-1 + δ / 2) = (T ^ (δ / 6)) ^ 3 / T := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le,
    show -1 + δ / 2 = δ / 6 * ((3 : ℕ) : ℝ) - 1 by push_cast; ring, Real.rpow_sub hT,
    Real.rpow_one]

theorem rpow_e5 {T : ℝ} (hT : 0 < T) (δ : ℝ) : T ^ (1 - δ / 3) = T / (T ^ (δ / 6)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le,
    show 1 - δ / 3 = 1 - δ / 6 * ((2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_sub hT,
    Real.rpow_one]

theorem numS_le {n : ℕ} (S : Fin n → Kind) : numS S ≤ n := by
  unfold numS
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `Sec3.far_sum_le` for the weight `Ff`, with a non-negative constant. -/
theorem far_le' : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 ≤ q → ∀ X : ℝ, 1 ≤ X → ∀ η : ℝ, 0 < η →
    η ≤ 1 / 2 → ∀ K : ℕ, ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        Ff q X η M N / Real.sqrt ((M : ℝ) * N) ≤
      C * (Real.sqrt X * (1 + Real.log X + Real.log (1 / η)) +
        (1 + Real.log X) / (Real.sqrt q * η)) := by
  obtain ⟨C, hC⟩ := far_le
  refine ⟨max C 0, le_max_right _ _, fun q hq X hX η hη hη2 K =>
    (hC q hq X hX η hη hη2 K).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_)⟩
  have h1 : 0 ≤ Real.log X := Real.log_nonneg hX
  have h2 : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη]; linarith)
  positivity

/-- `Sec3.near_sum_le` for the weight `Fn`, with a non-negative constant. -/
theorem near_le' : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (q : ℝ), 1 ≤ q → ∀ X : ℝ, 1 ≤ X →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ H₀ : ℝ, 1 ≤ H₀ →
    (∀ M N : ℕ, 0 < M → 0 < N → numPrimeFactors (M * N) ≤ n → (N : ℝ) ≤ H₀ →
      η < |Real.log ((M : ℝ) / (q * N))|) → ∀ K : ℕ,
      ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, Fn n q X η M N / Real.sqrt ((M : ℝ) * N) ≤
        C * (1 + Real.log X) * (1 / (Real.sqrt q * H₀) + η * Real.sqrt X) := by
  obtain ⟨C, hC⟩ := near_le
  refine ⟨max C 0, le_max_right _ _, fun n q hq X hX η hη hη2 H₀ hH₀ hK K =>
    (hC n q hq X hX η hη hη2 H₀ hH₀ hK K).trans ?_⟩
  have h1 : 0 ≤ Real.log X := Real.log_nonneg hX
  have h2 : 0 ≤ 1 / (Real.sqrt q * H₀) + η * Real.sqrt X := by
    have : 0 ≤ H₀ := by linarith
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by linarith)) h2

/-- If `wt_𝒮(m) ≠ 0`, then `m_j > 0` on `𝒮₊ ∪ 𝒮₋`. -/
theorem pos_of_wt_ne_zero {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : wt S m ≠ 0) :
    ∀ j, S j ≠ Kind.zero → 0 < m j := by
  intro j hj
  have h1 : wt1 (S j) (m j) ≠ 0 := Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)
  rw [Nat.pos_iff_ne_zero]
  intro h0
  rw [h0] at h1
  cases hS : S j with
  | zero => exact hj hS
  | plus => rw [hS] at h1; simp [wt1] at h1
  | minus => rw [hS] at h1; simp [wt1] at h1

/-- The bound for one term `wt_𝒮(m) A_𝒮(m)`, in the near and in the far case. -/
theorem term_le {n k : ℕ} {w a a' : ℂ} {lam C₄ C₅ T q X η : ℝ} {M N : ℕ}
    (hlam : 0 ≤ lam) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hT : 0 ≤ T) (hη : 0 ≤ η) (hk : k ≤ n)
    (hω : w ≠ 0 → numPrimeFactors (M * N) ≤ k)
    (hMN : w ≠ 0 → a ≠ 0 → (M : ℝ) * N ≤ X)
    (hnear : ‖a‖ ≤ C₅ * T * lam)
    (htil : w ≠ 0 → a' ≠ 0 → |Real.log ((M : ℝ) / (q * N))| ≤ η)
    (hfar : w ≠ 0 → ‖a - a'‖ * |Real.log ((M : ℝ) / (q * N))| ≤ C₄ * lam) :
    ‖w‖ * ‖a‖ ≤ lam * (C₄ * (‖w‖ * Ff q X η M N) + C₅ * T * (‖w‖ * Fn n q X η M N)) := by
  have hFf := Ff_nonneg q X η M N
  have hFn := Fn_nonneg n q X η M N
  have h0 : 0 ≤ lam * (C₄ * (‖w‖ * Ff q X η M N) + C₅ * T * (‖w‖ * Fn n q X η M N)) := by
    positivity
  by_cases hw : w = 0
  · simp [hw]
  by_cases ha : a = 0
  · simp [ha, h0]
  have hX := hMN hw ha
  by_cases hn : |Real.log ((M : ℝ) / (q * N))| ≤ η
  · have hF : Fn n q X η M N = 1 := by
      unfold Fn; rw [ite_eq_left ⟨hX, (hω hw).trans hk, hn⟩]
    rw [hF, mul_one]
    calc ‖w‖ * ‖a‖ ≤ ‖w‖ * (C₅ * T * lam) := by gcongr
      _ = lam * (C₅ * T * ‖w‖) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (by positivity)
  · replace hn := not_le.1 hn
    have ha' : a' = 0 := by
      by_contra h
      exact absurd (htil hw h) (not_le.2 hn)
    have hl0 : 0 < |Real.log ((M : ℝ) / (q * N))| := lt_of_le_of_lt hη hn
    have hF : Ff q X η M N = 1 / |Real.log ((M : ℝ) / (q * N))| := by
      unfold Ff; rw [ite_eq_left ⟨hX, hn⟩]
    have h1 : ‖a‖ * |Real.log ((M : ℝ) / (q * N))| ≤ C₄ * lam := by
      simpa [ha'] using hfar hw
    have h2 : ‖a‖ ≤ C₄ * lam / |Real.log ((M : ℝ) / (q * N))| := (le_div_iff₀ hl0).2 h1
    rw [hF]
    calc ‖w‖ * ‖a‖ ≤ ‖w‖ * (C₄ * lam / |Real.log ((M : ℝ) / (q * N))|) := by gcongr
      _ = lam * (C₄ * (‖w‖ * (1 / |Real.log ((M : ℝ) / (q * N))|))) := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)

/-- `log B ≪ log T` for the bound `B = Expand2.bound T σ R + 2` on the `m_j`. -/
theorem log_bound_le {T σ R : ℝ} (hT : 3 ≤ T) (hσ : σ ≤ 2) (hR : 0 ≤ R) :
    Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ (Real.log 3 + R + 2) * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hℓ : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT
  have h1 : ((Expand2.bound T σ R : ℕ) : ℝ) ≤ Real.exp ((R + σ * T * Real.log T) / T) :=
    Nat.floor_le (Real.exp_pos _).le
  have h2 : (R + σ * T * Real.log T) / T ≤ R + 2 * Real.log T := by
    rw [div_le_iff₀ hT0]
    nlinarith [mul_nonneg hR (by linarith : (0 : ℝ) ≤ T - 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - σ) (mul_nonneg hT0.le (by linarith : (0 : ℝ) ≤ Real.log T))]
  have h3 : Real.exp ((R + σ * T * Real.log T) / T) ≤ Real.exp (R + 2 * Real.log T) :=
    Real.exp_le_exp.2 h2
  have h4 : 1 ≤ Real.exp (R + 2 * Real.log T) := Real.one_le_exp (by positivity)
  have h5 : ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ 3 * Real.exp (R + 2 * Real.log T) := by
    push_cast; linarith
  have h6 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  calc Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ)
      ≤ Real.log (3 * Real.exp (R + 2 * Real.log T)) := Real.log_le_log (by positivity) h5
    _ = Real.log 3 + R + 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]; ring
    _ ≤ (Real.log 3 + R + 2) * Real.log T := by nlinarith

/-- The final estimate of `Σ_far`. -/
theorem far_alg {CF C₁ C₂' a b ℓ P Q w u v s η : ℝ} (hCF : 0 ≤ CF)
    (hℓ : 1 ≤ ℓ) (hP0 : 0 ≤ P) (hPQ : P ≤ Q) (hs : 0 < s) (hη : 0 < η)
    (hw : w = Real.sqrt C₂' * P) (hu0 : 0 ≤ u) (hu : u ≤ a * ℓ) (hv0 : 0 ≤ v) (hv : v ≤ b * ℓ)
    (hsη : 1 / (s * η) ≤ Q / C₁) :
    CF * (w * (1 + u + v) + (1 + u) / (s * η)) ≤
      CF * (Real.sqrt C₂' * (1 + a + b) + (1 + a) / C₁) * Q * ℓ := by
  have hQ : 0 ≤ Q := hP0.trans hPQ
  have h1 : w * (1 + u + v) ≤ Real.sqrt C₂' * (1 + a + b) * Q * ℓ := by
    rw [hw]
    have : 1 + u + v ≤ (1 + a + b) * ℓ := by nlinarith
    calc Real.sqrt C₂' * P * (1 + u + v) ≤ Real.sqrt C₂' * Q * ((1 + a + b) * ℓ) := by
          gcongr
      _ = _ := by ring
  have h2 : (1 + u) / (s * η) ≤ (1 + a) / C₁ * Q * ℓ := by
    rw [div_eq_mul_one_div]
    have : 1 + u ≤ (1 + a) * ℓ := by nlinarith
    calc (1 + u) * (1 / (s * η)) ≤ ((1 + a) * ℓ) * (Q / C₁) :=
          mul_le_mul this hsη (by positivity) (by nlinarith)
      _ = _ := by ring
  calc CF * (w * (1 + u + v) + (1 + u) / (s * η))
      ≤ CF * (Real.sqrt C₂' * (1 + a + b) * Q * ℓ + (1 + a) / C₁ * Q * ℓ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCF
    _ = _ := by ring

/-- The final estimate of `Σ_near`. -/
theorem near_alg {CN C₁ C₂' a ℓ Q T u w s t η : ℝ} (hCN : 0 ≤ CN)
    (hℓ : 1 ≤ ℓ) (hT : 0 ≤ T) (hu0 : 0 ≤ u) (hu : u ≤ a * ℓ)
    (hst : 0 ≤ 1 / (s * t) + η * w)
    (h1 : T * (1 / (s * t)) = Q) (h2 : T * (η * w) ≤ C₁ * Real.sqrt C₂' * Q) :
    T * (CN * (1 + u) * (1 / (s * t) + η * w)) ≤
      CN * ((1 + a) * (1 + C₁ * Real.sqrt C₂')) * Q * ℓ := by
  have h3 : T * (1 / (s * t) + η * w) ≤ (1 + C₁ * Real.sqrt C₂') * Q := by
    rw [mul_add]; linarith
  have h4 : 1 + u ≤ (1 + a) * ℓ := by nlinarith
  calc T * (CN * (1 + u) * (1 / (s * t) + η * w))
      = CN * ((1 + u) * (T * (1 / (s * t) + η * w))) := by ring
    _ ≤ CN * (((1 + a) * ℓ) * ((1 + C₁ * Real.sqrt C₂') * Q)) := by
        apply mul_le_mul_of_nonneg_left _ hCN
        exact mul_le_mul h4 h3 (mul_nonneg hT hst) (by nlinarith)
    _ = _ := by ring

/-- Summing the bounds of `term_le` over `m`, after grouping (`Sec3.sum_wt_le`). -/
theorem sum_alg {ι : Type*} (s : Finset ι) (f w F₁ F₂ : ι → ℝ)
    {lam K C₄ C₅ T FB NB c E₁ E₂ : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 ≤ K) (hC₄ : 0 ≤ C₄) (hC₅ : 0 ≤ C₅) (hT : 0 ≤ T)
    (hterm : ∀ i ∈ s, f i ≤ lam * (C₄ * (w i * F₁ i) + C₅ * T * (w i * F₂ i)))
    (h1 : ∑ i ∈ s, w i * F₁ i ≤ K * FB) (h2 : ∑ i ∈ s, w i * F₂ i ≤ K * NB)
    (hlamK : lam * K ≤ c) (hFB : FB ≤ E₁) (hNB : T * NB ≤ E₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂) :
    ∑ i ∈ s, f i ≤ c * (C₄ * E₁ + C₅ * E₂) := by
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, lam * (C₄ * (w i * F₁ i) + C₅ * T * (w i * F₂ i)) :=
        Finset.sum_le_sum hterm
    _ = lam * (C₄ * ∑ i ∈ s, w i * F₁ i + C₅ * T * ∑ i ∈ s, w i * F₂ i) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ lam * (C₄ * (K * FB) + C₅ * T * (K * NB)) := by gcongr
    _ = (lam * K) * (C₄ * FB + C₅ * (T * NB)) := by ring
    _ ≤ (lam * K) * (C₄ * E₁ + C₅ * E₂) := by gcongr
    _ ≤ c * (C₄ * E₁ + C₅ * E₂) := by gcongr

end Sec3.IrrAux

/-- **Proposition 3.8** [Prop3.1++Irr]: irrational twists satisfying (K3) and (K4).

Deviation: `(log T)^{n+3}` in place of `(log T)²`, from `RS_Lemma3_1`. -/
theorem Prop3_1ppIrr {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ q, 1 ≤ q → Irrational q → ∀ σ, 0 < σ → K3 T q δ σ → K4 n T q δ → SuppIn σ ψ →
        ‖Cpsi T q ψ g‖ ≤ C * (T ^ (1 - δ / 6) * Real.log T ^ (n + 3) / Real.sqrt q) := by
  classical
  -- For `δ ≥ 2`, (K3) cannot hold with `σ > 0`.
  by_cases hδ2 : 2 ≤ δ
  · refine ⟨0, 2, fun T hT ψ _ q hq _ σ hσ h3 _ _ => absurd h3 ?_⟩
    have hL : 0 ≤ L T q := div_nonneg (Real.log_nonneg hq) (Real.log_nonneg (by linarith))
    unfold K3
    linarith
  replace hδ2 := not_le.1 hδ2
  obtain ⟨CP, TP, hP⟩ := polarTerms hn hg M
  obtain ⟨C₂, -, h32⟩ := Lemma3_2 hn hg
  obtain ⟨C₁, hC₁, hD2⟩ := LemmaDraft_2 hn hg
  obtain ⟨C₄, T₄, h34⟩ := Lemma3_4 hn hg hδ M
  obtain ⟨C₅, T₅, hA5⟩ := Sec3.norm_A_le hn hg M
  obtain ⟨CF, hCF, hF⟩ := Sec3.IrrAux.far_le'
  obtain ⟨CN, hCN, hN⟩ := Sec3.IrrAux.near_le'
  obtain ⟨R₀, hR₀⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ j x, g j x ≠ 0 → |x| ≤ R :=
    ⟨max R₀ 0, le_max_right _ _, fun j x h => (hR₀ j x h).trans (le_max_left _ _)⟩
  obtain ⟨C₂', hC₂'1, hC₂'⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₂ ≤ C :=
    ⟨max C₂ 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₄', hC₄'0, hC₄'⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₄ ≤ C :=
    ⟨max C₄ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C₅', hC₅'0, hC₅'⟩ : ∃ C : ℝ, 0 ≤ C ∧ C₅ ≤ C :=
    ⟨max C₅ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨CP', hCP'0, hCP'⟩ : ∃ C : ℝ, 0 ≤ C ∧ CP ≤ C :=
    ⟨max CP 0, le_max_right _ _, le_max_left _ _⟩
  set a := Real.log C₂' + 2 with ha_def
  set b := |Real.log C₁| + 1 with hb_def
  set c₀ := (n : ℝ) * (Real.log 3 + R + 2) with hc₀_def
  set DF := CF * (Real.sqrt C₂' * (1 + a + b) + (1 + a) / C₁)
  set DN := CN * ((1 + a) * (1 + C₁ * Real.sqrt C₂'))
  set card := (Fintype.card (Fin n → Kind) : ℝ)
  have ha0 : 0 ≤ a := by have := Real.log_nonneg hC₂'1; linarith
  have hb0 : 0 ≤ b := by positivity
  have hc₀1 : 1 ≤ c₀ := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn)
    (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)])
  have hDF0 : 0 ≤ DF := mul_nonneg hCF (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (by linarith)) (div_nonneg (by linarith) hC₁.le))
  have hDN0 : 0 ≤ DN := mul_nonneg hCN (mul_nonneg (by linarith) (by positivity))
  have hev : ∀ᶠ T : ℝ in Filter.atTop, max (max 3 TP) (max T₄ T₅) ≤ T ∧
      2 * C₁ ≤ T ^ (1 - δ / 3) ∧ C₁ < T ^ (δ / 6) :=
    (Filter.eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _).and
        ((tendsto_rpow_atTop (by linarith)).eventually_gt_atTop _))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨CP' + card * c₀ ^ n * (C₄' * DF + C₅' * DN), T₀,
    fun T hT ψ hψ q hq _ σ hσ h3 h4 hs => ?_⟩
  obtain ⟨hTmax, hTη, hTt⟩ := hT₀ T hT
  have hT3 : 3 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTmax
  have hTP : TP ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTmax
  have hT4 : T₄ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTmax
  have hT5 : T₅ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTmax
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ1 : 1 ≤ Real.log T := Polar.one_le_log_of_three_le hT3
  have hℓ0 : 0 ≤ Real.log T := by linarith
  have hq0 : 0 < q := by linarith
  have hs1 : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 hq
  have hs0 : 0 < Real.sqrt q := by linarith
  have hσ2 : σ ≤ 2 := by
    have hL : 0 ≤ L T q := div_nonneg (Real.log_nonneg hq) hℓ0
    unfold K3 at h3; linarith
  -- the powers of `T`, in terms of `t = T^{δ/6}`
  have hPs := Sec3.IrrAux.rpow_half_le hT1 hq0 h3
  rw [Sec3.IrrAux.rpow_e3 hT0] at hPs
  rw [Sec3.IrrAux.rpow_e5 hT0] at hTη
  have hηK0 := Sec3.IrrAux.rpow_e4 hT0 δ
  have hηt0 := Sec3.IrrAux.rpow_e2 hT0 δ
  have hQt0 := Sec3.IrrAux.rpow_e1 hT0 δ
  set t := T ^ (δ / 6)
  have ht1 : 1 ≤ t := Real.one_le_rpow hT1.le (by linarith)
  have ht0 : 0 < t := by linarith
  set P := T ^ (σ / 2) with hP_def
  have hP0 : 0 ≤ P := by positivity
  set Q := T ^ (1 - δ / 6) / Real.sqrt q with hQ_def
  have hQt : Q = T / t / Real.sqrt q := by rw [hQ_def, hQt0]
  have hQ0 : 0 ≤ Q := by positivity
  have hPQ : P ≤ Q := by
    rw [hQt]
    refine hPs.trans ?_
    gcongr
    exact le_self_pow₀ ht1 (by norm_num)
  set η := C₁ * T ^ (-1 + δ / 3) with hη_def
  have hηt : η = C₁ * t ^ 2 / T := by rw [hη_def, hηt0]; ring
  have hη0 : 0 < η := by rw [hηt]; positivity
  have hη2 : η ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hTη
    rw [hηt, div_le_iff₀ hT0]
    linarith
  have hηK : η < T ^ (-1 + δ / 2) := by
    rw [hηK0, hηt]
    refine div_lt_div_of_pos_right ?_ hT0
    calc C₁ * t ^ 2 < t * t ^ 2 := mul_lt_mul_of_pos_right hTt (by positivity)
      _ = t ^ 3 := by ring
  set X := C₂' * T ^ σ with hX_def
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hC₂'1 (Real.one_le_rpow hT1.le hσ.le)
  have hsqX : Real.sqrt X = Real.sqrt C₂' * P := by
    rw [hX_def, Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow (T ^ σ), ← Real.rpow_mul hT0.le,
      hP_def, show σ * (1 / 2) = σ / 2 by ring]
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hlogX : Real.log X ≤ a * Real.log T := by
    rw [hX_def, Real.log_mul (by linarith) (by positivity), Real.log_rpow hT0, ha_def]
    have := Real.log_nonneg hC₂'1
    linarith [mul_le_mul_of_nonneg_left hℓ1 this, mul_le_mul_of_nonneg_right hσ2 hℓ0]
  have hlogη0 : 0 ≤ Real.log (1 / η) :=
    Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hlogη : Real.log (1 / η) ≤ b * Real.log T := by
    rw [one_div, Real.log_inv, hη_def, Real.log_mul hC₁.ne' (by positivity), Real.log_rpow hT0,
      hb_def]
    linarith [neg_le_abs (Real.log C₁), mul_le_mul_of_nonneg_left hℓ1 (abs_nonneg (Real.log C₁)),
      mul_nonneg hδ.le hℓ0]
  have hsη : 1 / (Real.sqrt q * η) ≤ Q / C₁ := by
    have e : Q / C₁ = t * (1 / (Real.sqrt q * η)) := by
      rw [hηt, hQt]; field_simp
    rw [e]
    exact le_mul_of_one_le_left (by positivity) ht1
  have hTst : T * (1 / (Real.sqrt q * t)) = Q := by
    rw [hQt]; field_simp
  have hTηX : T * (η * Real.sqrt X) ≤ C₁ * Real.sqrt C₂' * Q := by
    have hP2 : t ^ 2 * P ≤ Q := by
      rw [hQt]
      calc t ^ 2 * P ≤ t ^ 2 * (T / t ^ 3 / Real.sqrt q) := by gcongr
        _ = T / t / Real.sqrt q := by field_simp
    rw [hsqX, hηt]
    calc T * (C₁ * t ^ 2 / T * (Real.sqrt C₂' * P)) = C₁ * Real.sqrt C₂' * (t ^ 2 * P) := by
          field_simp
      _ ≤ C₁ * Real.sqrt C₂' * Q := by gcongr
  -- the bound `B` on the `m_j`, and `(n log B)^{|𝒮±|} ≤ c₀^{|𝒮±|} (log T)^{|𝒮±|}`
  set B : ℕ := Expand2.bound T σ R + 2
  have hlogB : (n : ℝ) * Real.log B ≤ c₀ * Real.log T := by
    rw [hc₀_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Sec3.IrrAux.log_bound_le hT3 hσ2 hR0) (Nat.cast_nonneg _)
  have hlamK : ∀ k ≤ n, Real.log T ^ n / Real.log T ^ k * ((n : ℝ) * Real.log B) ^ k ≤
      c₀ ^ n * Real.log T ^ n := by
    intro k hk
    have hℓk : 0 < Real.log T ^ k := pow_pos (by linarith) k
    calc Real.log T ^ n / Real.log T ^ k * ((n : ℝ) * Real.log B) ^ k
        ≤ Real.log T ^ n / Real.log T ^ k * (c₀ * Real.log T) ^ k := by gcongr
      _ = c₀ ^ k * Real.log T ^ n := by rw [mul_pow]; field_simp
      _ ≤ c₀ ^ n * Real.log T ^ n := by gcongr
  -- (K4): no pair with `N ≤ T^{δ/6}` is near
  have hK4 : ∀ M N : ℕ, 0 < M → 0 < N → numPrimeFactors (M * N) ≤ n → (N : ℝ) ≤ t →
      η < |Real.log ((M : ℝ) / (q * N))| :=
    fun M N hM hN hω hNt => lt_of_lt_of_le hηK (h4 M N hM hN hω hNt)
  have hfarB := Sec3.IrrAux.far_alg (C₁ := C₁) hCF hℓ1 hP0 hPQ hs0 hη0 hsqX hlogX0 hlogX
    hlogη0 hlogη hsη
  have hnearB := Sec3.IrrAux.near_alg (CN := CN) (u := Real.log X) hCN hℓ1 hT0.le hlogX0
    hlogX (by positivity) hTst hTηX
  -- the sum over `m`, for each `𝒮`
  have hS : ∀ S : Fin n → Kind, ‖∑' m, wt S m * A T q ψ g S m‖ ≤
      c₀ ^ n * Real.log T ^ n * (C₄' * (DF * Q * Real.log T) + C₅' * (DN * Q * Real.log T)) := by
    intro S
    rw [tsum_eq_sum fun m hm => Expand2.wt_mul_A_eq_zero hR hT1 hs S hm]
    have hlam : 0 ≤ Real.log T ^ n / Real.log T ^ numS S := by positivity
    have hterm : ∀ m, ‖wt S m‖ * ‖A T q ψ g S m‖ ≤
        Real.log T ^ n / Real.log T ^ numS S * (C₄' * (‖wt S m‖ * Sec3.IrrAux.Ff q X η (Mp S m) (Nm S m)) +
          C₅' * T * (‖wt S m‖ * Sec3.IrrAux.Fn n q X η (Mp S m) (Nm S m))) := by
      intro m
      refine Sec3.IrrAux.term_le (a' := Atil T q δ ψ g S m) hlam hC₄'0 hC₅'0 hT0.le hη0.le
        (Sec3.IrrAux.numS_le S) (fun hw => (Sec3.numPrimeFactors_of_wt_ne_zero hw).2)
        (fun hw ha => ((h32 T hT1 q hq σ ψ hs S m (Sec3.IrrAux.pos_of_wt_ne_zero hw)
          ha).2).trans (mul_le_mul_of_nonneg_right hC₂' (by positivity))) ?_
        (fun hw ha' => hD2 T hT1 q hq δ hδ.le σ ψ hs S m (Sec3.IrrAux.pos_of_wt_ne_zero hw) ha')
        (fun hw => ((h34 T hT4 q hq σ hσ2 ψ hψ hs S m
          (Sec3.IrrAux.pos_of_wt_ne_zero hw)).2).trans ?_)
      · refine (hA5 T hT5 q hq ψ hψ S m).trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₅' hT0.le) hlam
      · rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hC₄' hlam
    have hK0 : 0 ≤ ((n : ℝ) * Real.log B) ^ numS S := by positivity
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => (norm_mul _ _).le).trans ?_)
    exact Sec3.IrrAux.sum_alg _ _ (fun m => ‖wt S m‖)
      (fun m => Sec3.IrrAux.Ff q X η (Mp S m) (Nm S m))
      (fun m => Sec3.IrrAux.Fn n q X η (Mp S m) (Nm S m)) hlam hK0 hC₄'0 hC₅'0 hT0.le
      (fun m _ => hterm m)
      ((Sec3.sum_wt_le S B _ (Sec3.IrrAux.Ff_nonneg q X η)).trans
        (mul_le_mul_of_nonneg_left (hF q hq X hX1 η hη0 hη2 (B ^ n)) hK0))
      ((Sec3.sum_wt_le S B _ (Sec3.IrrAux.Fn_nonneg n q X η)).trans
        (mul_le_mul_of_nonneg_left (hN n q hq X hX1 η hη0 hη2 t ht1 hK4 (B ^ n)) hK0))
      (hlamK _ (Sec3.IrrAux.numS_le S)) hfarB hnearB (by positivity) (by positivity)
  -- the sum over `𝒮`
  set E := c₀ ^ n * Real.log T ^ n * (C₄' * (DF * Q * Real.log T) + C₅' * (DN * Q * Real.log T))
    with hE_def
  have hsum : ‖Csum T q ψ g‖ ≤ card * E := by
    unfold Csum
    refine (norm_sum_le _ _).trans ?_
    calc ∑ S, ‖(-1 : ℂ) ^ numS S * ∑' m, wt S m * A T q ψ g S m‖
        ≤ Finset.univ.card • E := Finset.sum_le_card_nsmul _ _ _ fun S _ => by
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact hS S
      _ = card * E := by rw [nsmul_eq_mul, Finset.card_univ]
  -- the polar terms
  have hpol : ‖Cpsi T q ψ g - Cnopol T q ψ g‖ ≤ CP' * (Q * Real.log T ^ (n + 3)) := by
    refine (hP T hTP q hq σ hσ hσ2 ψ hψ hs).trans ?_
    have : Real.log T ^ n ≤ Real.log T ^ (n + 3) := pow_le_pow_right₀ hℓ1 (by omega)
    calc CP * (P * Real.log T ^ n) ≤ CP' * (P * Real.log T ^ n) := by gcongr
      _ ≤ CP' * (Q * Real.log T ^ (n + 3)) := by gcongr
  have hℓn : Real.log T ^ n * Real.log T ≤ Real.log T ^ (n + 3) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hℓ1 (by omega)
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  calc ‖Cpsi T q ψ g‖ = ‖(Cpsi T q ψ g - Cnopol T q ψ g) + Csum T q ψ g‖ := by
        rw [← Cnopol_eq_Csum hn hg hT1 hq hψ hs, sub_add_cancel]
    _ ≤ ‖Cpsi T q ψ g - Cnopol T q ψ g‖ + ‖Csum T q ψ g‖ := norm_add_le _ _
    _ ≤ CP' * (Q * Real.log T ^ (n + 3)) + card * E := add_le_add hpol hsum
    _ = CP' * (Q * Real.log T ^ (n + 3)) +
          card * c₀ ^ n * (C₄' * DF + C₅' * DN) * Q * (Real.log T ^ n * Real.log T) := by
        rw [hE_def]; ring
    _ ≤ CP' * (Q * Real.log T ^ (n + 3)) +
          card * c₀ ^ n * (C₄' * DF + C₅' * DN) * Q * Real.log T ^ (n + 3) := by gcongr
    _ = (CP' + card * c₀ ^ n * (C₄' * DF + C₅' * DN)) *
          (T ^ (1 - δ / 6) * Real.log T ^ (n + 3) / Real.sqrt q) := by
        rw [hQ_def]; ring

end TwistedCorrelations.Proof
