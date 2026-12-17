/-
  Section 3 of the paper: Lemma 3.5 [Lemma3.1] (analogue of [RS1, Proposition 3.1]),
  `C = C̃ + O(T^{1-δ/3}/√(ab) …)`, and the corollary [CorOmega>n].

  Proof of [Lemma3.1].  `C_n^{(q)} = Cnopol + O(T^{σ/2} (log T)^n)` (`polarTerms`), and
  `Cnopol = Csum` (`Cnopol_eq_Csum`), with `T^{σ/2} ≤ T^{1-δ/2}/√(ab)` by (K2).  The
  sums over `m` in `Csum` and `Ctil` are finite (`Expand2.wt_mul_A_eq_zero`,
  `Sec3.wt_mul_Atil_eq_zero`), so `Csum - Ctil = Σ_𝒮 ± Σ_m wt_𝒮(m) (A_𝒮(m) - Ã_𝒮(m))`.  Only `m`
  with `MN ≪ T^σ` contribute (`Sec3.Lemma3_2_sub`).  Group by `(M, N)`
  (`Sec3.sum_wt_le`, with `log B ≪ log T`) and split as in the paper:
  * `Σ_diag`, the pairs `bM = aN`: the first bound of `Lemma3_4` and `Sec3.diag_sum_le` give
    `T^{1-δ/3} (log T)^{n+1}/√(ab)`;
  * `Σ_off`, the pairs `bM ≠ aN`: the second bound of `Lemma3_4`, with
    `|log(M/qN)| = |log(bM/aN)|`, and `Sec3.offdiag_sum_le` give `T^{σ/2} (log T)^{n+1}`, using
    `ab ≪ T^σ`.
  (The paper splits by `|log(M/qN)| ≶ T^{-1+δ/3}` and notes that the first case forces
  `bM = aN`.  Splitting by `bM = aN` directly gives the same two sums.)

  Proof of [CorOmega>n], as in the paper: `C̃ = 0`, since a non-zero term has `aN = bM`
  (`Lemma3_3`), hence `a | M` and `b | N`, and `ω(a) + ω(b) ≤ ω(M) + ω(N) ≤ |𝒮±| ≤ n`
  (`Sec3.numPrimeFactors_of_wt_ne_zero`).
-/
import LeanAI.TwistedCorrelations.Proof.Sec3.Support
import LeanAI.TwistedCorrelations.Proof.Sec3.Lemma34
import LeanAI.TwistedCorrelations.Proof.Sec3.Group
import LeanAI.TwistedCorrelations.Proof.Sec3.SumsRat

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec3.Lemma31Aux

theorem pos_of_wt_ne_zero {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : wt S m ≠ 0) :
    ∀ j, S j ≠ Kind.zero → 0 < m j := by
  intro j hj
  rw [Nat.pos_iff_ne_zero]
  intro h0
  apply h
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [h0]
  cases hS : S j with
  | zero => exact absurd hS hj
  | plus => simp [wt1]
  | minus => simp [wt1]

theorem Mp_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (h : ∀ j, S j ≠ Kind.zero → 0 < m j) : 0 < Mp S m :=
  Finset.prod_pos fun j hj => h j (by rw [(Finset.mem_filter.1 hj).2]; decide)

theorem Nm_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ}
    (h : ∀ j, S j ≠ Kind.zero → 0 < m j) : 0 < Nm S m :=
  Finset.prod_pos fun j hj => h j (by rw [(Finset.mem_filter.1 hj).2]; decide)

theorem numS_le {n : ℕ} (S : Fin n → Kind) : numS S ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- The function of `(M, N)` bounding `‖A - Ã‖`: diagonal and off-diagonal parts. -/
def Fab (a b : ℕ) (X c₁ c₂ : ℝ) (M N : ℕ) : ℝ :=
  (if (M : ℝ) * N ≤ X ∧ b * M = a * N then c₁ else 0) +
    (if (M : ℝ) * N ≤ X ∧ b * M ≠ a * N then c₂ / |Real.log ((b * M : ℝ) / (a * N))| else 0)

theorem Fab_nonneg {a b : ℕ} {X c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (M N : ℕ) :
    0 ≤ Fab a b X c₁ c₂ M N := by
  unfold Fab
  apply add_nonneg
  · split_ifs <;> positivity
  · split_ifs <;> positivity

theorem sum_Fab (a b : ℕ) (X c₁ c₂ : ℝ) (K : ℕ) :
    ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        Fab a b X c₁ c₂ M N / Real.sqrt ((M : ℝ) * N) =
      c₁ * ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
          (if (M : ℝ) * N ≤ X ∧ b * M = a * N then 1 / Real.sqrt ((M : ℝ) * N) else 0) +
        c₂ * ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
          (if (M : ℝ) * N ≤ X ∧ b * M ≠ a * N then
            1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((b * M : ℝ) / (a * N))|) else 0) := by
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun N _ => ?_
  unfold Fab
  split_ifs <;> ring

/-- The pointwise bound `‖A - Ã‖ ≤ F(M, N)`. -/
theorem le_Fab {D : ℂ} {M N a b : ℕ} {X c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hM : 0 < M) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b)
    (hX : D ≠ 0 → (M : ℝ) * N ≤ X) (h1 : ‖D‖ ≤ c₁)
    (h2 : ‖D‖ * |Real.log ((b * M : ℝ) / (a * N))| ≤ c₂) :
    ‖D‖ ≤ Fab a b X c₁ c₂ M N := by
  by_cases hD : D = 0
  · rw [hD, norm_zero]; exact Fab_nonneg hc₁ hc₂ M N
  have hX' := hX hD
  unfold Fab
  by_cases hd : b * M = a * N
  · simp [hX', hd, h1]
  · have hne : (b * M : ℝ) / (a * N) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq (by positivity)]
      exact_mod_cast hd
    have hlog : 0 < |Real.log ((b * M : ℝ) / (a * N))| := by
      rw [abs_pos]
      exact Real.log_ne_zero_of_pos_of_ne_one (by positivity) hne
    simp only [hX', hd, and_false, ite_false, and_self, ne_eq, not_false_eq_true, ite_true,
      zero_add]
    rw [le_div_iff₀ hlog]
    exact h2

theorem log_div_eq (a b M N : ℕ) :
    Real.log ((M : ℝ) / ((a : ℝ) / b * N)) = Real.log ((b * M : ℝ) / (a * N)) := by
  congr 1
  rw [div_mul_eq_mul_div, div_div_eq_mul_div]
  ring
/-- `log B ≪ log T` for the cut-off `B = Expand2.bound T σ R + 2`. -/
theorem log_bound_le {T σ R : ℝ} (hT : 1 < T) (hlog : 1 ≤ Real.log T) (hσ2 : σ ≤ 2) :
    Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ (|R| + 4) * Real.log T := by
  have hT0 : 0 < T := by linarith
  set y := |R| + 2 * Real.log T with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : (R + σ * T * Real.log T) / T ≤ y := by
    rw [div_le_iff₀ hT0]
    have : R ≤ |R| * T := (le_abs_self R).trans (le_mul_of_one_le_right (abs_nonneg R) hT.le)
    have : σ * T * Real.log T ≤ 2 * Real.log T * T := by
      have := mul_le_mul_of_nonneg_right hσ2 (by positivity : 0 ≤ T * Real.log T)
      linarith
    nlinarith
  have hB : ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ Real.exp (y + 2) := by
    push_cast
    have hfl : (Expand2.bound T σ R : ℝ) ≤ Real.exp ((R + σ * T * Real.log T) / T) :=
      Nat.floor_le (Real.exp_pos _).le
    have hey : Real.exp ((R + σ * T * Real.log T) / T) ≤ Real.exp y := Real.exp_le_exp.2 h1
    have hy1 : 1 ≤ Real.exp y := Real.one_le_exp hy0
    have he2 : 3 ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  calc Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ y + 2 := by
        rw [← Real.log_exp (y + 2)]
        exact Real.log_le_log (by positivity) hB
    _ ≤ (|R| + 4) * Real.log T := by
        rw [hy]; nlinarith [abs_nonneg R]

/-- `T^{σ/2} √(ab) ≤ T^{1-δ/3}`, from (K2). -/
theorem rpow_mul_sqrt_le {T δ σ : ℝ} {a b : ℕ} (hT : 1 < T) (hδ : 0 < δ) (ha : 0 < a)
    (hb : 0 < b) (hk : K2 T a b δ σ) :
    T ^ (σ / 2) * Real.sqrt ((a : ℝ) * b) ≤ T ^ (1 - δ / 3) := by
  have hT0 : 0 < T := by linarith
  have hlT : 0 < Real.log T := Real.log_pos hT
  have hab : 0 < (a : ℝ) * b := by positivity
  have h1 : σ * Real.log T + Real.log ((a : ℝ) * b) ≤ (2 - δ) * Real.log T := by
    have := mul_le_mul_of_nonneg_right hk hlT.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hlT.ne'] at this
    linarith
  have h2 : T ^ σ * ((a : ℝ) * b) ≤ (T ^ (1 - δ / 3)) ^ 2 := by
    have e1 : T ^ σ * ((a : ℝ) * b) = Real.exp (σ * Real.log T + Real.log ((a : ℝ) * b)) := by
      rw [Real.exp_add, Real.exp_log hab, mul_comm σ, ← Real.rpow_def_of_pos hT0]
    have e2 : (T ^ (1 - δ / 3)) ^ 2 = Real.exp ((2 - 2 * δ / 3) * Real.log T) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, Real.rpow_def_of_pos hT0]
      congr 1; push_cast; ring
    rw [e1, e2]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h3 : (T ^ (σ / 2) * Real.sqrt ((a : ℝ) * b)) ^ 2 = T ^ σ * ((a : ℝ) * b) := by
    rw [mul_pow, Real.sq_sqrt hab.le, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    norm_num
  rw [← h3] at h2
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h2

/-- `√x ≤ √c T^{σ/2}` for `x ≤ c T^σ`. -/
theorem sqrt_le_of_le {x c T σ : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (h : x ≤ c * T ^ σ) :
    Real.sqrt x ≤ Real.sqrt c * T ^ (σ / 2) := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hc, ← Real.rpow_natCast,
    ← Real.rpow_mul hT.le]
  norm_num
  exact h

/-- `Σ_m |wt_𝒮(m)| ‖D(m)‖`, for `‖D(m)‖ ≤ F(M, N)`, bounded by the diagonal and off-diagonal
sums (`Sec3.sum_wt_le`, `Sec3.diag_sum_le`). -/
theorem sum_norm_le {n : ℕ} (S : Fin n → Kind) (B a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (D : (Fin n → ℕ) → ℂ) {X c₁ c₂ Co : ℝ} (hX1 : 1 ≤ X)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hD : ∀ m, wt S m ≠ 0 → ‖D m‖ ≤ Fab a b X c₁ c₂ (Mp S m) (Nm S m))
    (hO : ∑ M ∈ Finset.Icc 1 (B ^ n), ∑ N ∈ Finset.Icc 1 (B ^ n),
        (if (M : ℝ) * N ≤ X ∧ b * M ≠ a * N then
          1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((b * M : ℝ) / (a * N))|) else 0) ≤ Co) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range B), ‖wt S m‖ * ‖D m‖ ≤
      ((n : ℝ) * Real.log B) ^ numS S *
        (c₁ * ((1 + Real.log X) / Real.sqrt ((a : ℝ) * b)) + c₂ * Co) := by
  have hL : 0 ≤ ((n : ℝ) * Real.log B) ^ numS S :=
    pow_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_natCast_nonneg B)) _
  calc ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range B), ‖wt S m‖ * ‖D m‖
      ≤ ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range B),
          ‖wt S m‖ * Fab a b X c₁ c₂ (Mp S m) (Nm S m) := by
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hw : wt S m = 0
        · simp [hw]
        exact mul_le_mul_of_nonneg_left (hD m hw) (norm_nonneg _)
    _ ≤ ((n : ℝ) * Real.log B) ^ numS S * ∑ M ∈ Finset.Icc 1 (B ^ n),
          ∑ N ∈ Finset.Icc 1 (B ^ n), Fab a b X c₁ c₂ M N / Real.sqrt ((M : ℝ) * N) :=
        Sec3.sum_wt_le S B _ (Fab_nonneg hc₁ hc₂)
    _ ≤ _ := by
        rw [sum_Fab]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL
        · exact mul_le_mul_of_nonneg_left (Sec3.diag_sum_le a b ha hb hcop X hX1 _) hc₁
        · exact mul_le_mul_of_nonneg_left hO hc₂

end TwistedCorrelations.Proof.Sec3.Lemma31Aux

namespace TwistedCorrelations.Proof

open Sec3.Lemma31Aux in
/-- **Lemma 3.5** [Lemma3.1] (analogue of [RS1, Proposition 3.1]): `C = C̃ + O(…)`.

Deviation: `(log T)^{n+2}` in place of `log T`, from `Lemma3_4` and `polarTerms`. -/
theorem Lemma3_1 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ → SuppIn σ ψ →
        ‖Cpsi T ((a : ℝ) / b) ψ g - Ctil T ((a : ℝ) / b) δ ψ g‖
          ≤ C * (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (n + 2)) := by
  obtain ⟨CP, TP, hP⟩ := polarTerms hn hg M
  obtain ⟨C2, -, h2⟩ := Sec3.Lemma3_2_sub hn hg
  obtain ⟨C4, T4, h4⟩ := Lemma3_4 hn hg hδ M
  obtain ⟨Co, ho⟩ := Sec3.offdiag_sum_le
  obtain ⟨R, hR⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  obtain ⟨C2', hC2'1, hC2C2'⟩ : ∃ C2', 1 ≤ C2' ∧ C2 ≤ C2' :=
    ⟨max C2 1, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨C4', hC4'0, hC4C4'⟩ : ∃ C4', 0 ≤ C4' ∧ C4 ≤ C4' :=
    ⟨max C4 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨Co', hCo'0, hCoCo'⟩ : ∃ Co', 0 ≤ Co' ∧ Co ≤ Co' :=
    ⟨max Co 0, le_max_right _ _, le_max_left _ _⟩
  have hlC2' : 0 ≤ Real.log C2' := Real.log_nonneg hC2'1
  set c : ℝ := n * (|R| + 4) + 1 with hc
  set cX : ℝ := Real.log C2' + 3 with hcX
  set cY : ℝ := |Real.log κ| + Real.log C2' + 5 with hcY
  set K : ℝ := c ^ n * (C4' * cX + C4' * Co' * (Real.sqrt C2' + Real.sqrt κ) * cY) with hK
  have hc1 : 1 ≤ c := le_add_of_nonneg_left (by positivity)
  have hK0 : 0 ≤ K := by positivity
  refine ⟨|CP| + Fintype.card (Fin n → Kind) * K, max (max TP T4) 3, ?_⟩
  intro T hT ψ hψ a b σ hab hs
  have hTP : TP ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT4 : T4 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlT0 : 0 < Real.log T := by linarith
  obtain ⟨hb, hba, hcop, hσ, hk2, habκ⟩ := hab
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hab0 : 0 < (a : ℝ) * b := by positivity
  have hab1 : 1 ≤ (a : ℝ) * b := by
    have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha.ne' hb.ne')
    exact_mod_cast this
  have hq : 1 ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hba
  have hσ2 : σ ≤ 2 := by
    have : 0 ≤ Real.log ((a : ℝ) * b) / Real.log T :=
      div_nonneg (Real.log_nonneg hab1) hlT0.le
    unfold K2 at hk2
    linarith
  set U := T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) with hU
  have hsab : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2 hab0
  have hTU : T ^ (σ / 2) ≤ U := by
    rw [hU, le_div_iff₀ hsab]
    exact rpow_mul_sqrt_le hT1 hδ ha hb hk2
  have hU0 : 0 ≤ U := by positivity
  set X := C2' * T ^ σ with hX
  have hTσ1 : 1 ≤ T ^ σ := Real.one_le_rpow hT1.le hσ.le
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hC2'1 hTσ1
  have hlogX : Real.log X = Real.log C2' + σ * Real.log T := by
    rw [hX, Real.log_mul (by positivity) (by positivity), Real.log_rpow hT0]
  have hlX : 1 + Real.log X ≤ cX * Real.log T := by
    rw [hlogX]
    nlinarith
  have hlabX : 1 + Real.log ((a : ℝ) * b * X) ≤ cY * Real.log T := by
    rw [Real.log_mul hab0.ne' (by positivity)]
    have h1 : Real.log ((a : ℝ) * b) ≤ Real.log κ + σ * Real.log T := by
      rw [← Real.log_rpow hT0, ← Real.log_mul hκ.ne' (by positivity)]
      exact Real.log_le_log hab0 habκ
    rw [hlogX, hcY]
    nlinarith [le_abs_self (Real.log κ), mul_nonneg (abs_nonneg (Real.log κ)) (sub_nonneg.2 hlog),
      mul_nonneg hlC2' (sub_nonneg.2 hlog), mul_nonneg (sub_nonneg.2 hσ2) hlT0.le]
  have hsX : Real.sqrt X ≤ Real.sqrt C2' * U :=
    (sqrt_le_of_le (by linarith) hT0 le_rfl).trans (by gcongr)
  have hsab' : Real.sqrt ((a : ℝ) * b) ≤ Real.sqrt κ * U :=
    (sqrt_le_of_le hκ.le hT0 habκ).trans (by gcongr)
  set B := Expand2.bound T σ R + 2 with hB
  set P := Fintype.piFinset fun _ : Fin n => Finset.range B with hPdef
  have hlB : Real.log (B : ℝ) ≤ (|R| + 4) * Real.log T := log_bound_le hT1 hlog hσ2
  have hlB0 : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by rw [hB]; push_cast; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Expand2.bound T σ R)])
  have hdiff : Csum T ((a : ℝ) / b) ψ g - Ctil T ((a : ℝ) / b) δ ψ g =
      ∑ S, (-1 : ℂ) ^ numS S * ∑ m ∈ P,
        wt S m * (A T ((a : ℝ) / b) ψ g S m - Atil T ((a : ℝ) / b) δ ψ g S m) := by
    unfold Csum Ctil
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [tsum_eq_sum (s := P) fun m hm => Expand2.wt_mul_A_eq_zero hR hT1 hs S hm,
      tsum_eq_sum (s := P) fun m hm => Sec3.wt_mul_Atil_eq_zero hR hT1 hs S hm,
      ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  have hnorm : ‖Csum T ((a : ℝ) / b) ψ g - Ctil T ((a : ℝ) / b) δ ψ g‖ ≤
      ∑ S, ∑ m ∈ P,
        ‖wt S m‖ * ‖A T ((a : ℝ) / b) ψ g S m - Atil T ((a : ℝ) / b) δ ψ g S m‖ := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp_rw [norm_mul]
  have hS : ∀ S : Fin n → Kind, ∑ m ∈ P,
      ‖wt S m‖ * ‖A T ((a : ℝ) / b) ψ g S m - Atil T ((a : ℝ) / b) δ ψ g S m‖ ≤
        K * (U * Real.log T ^ (n + 1)) := by
    intro S
    set k := numS S with hkdef
    have hk : k ≤ n := numS_le S
    set c₁ := C4' * T ^ (1 - δ / 3) * Real.log T ^ n / Real.log T ^ k with hc₁def
    set c₂ := C4' * Real.log T ^ n / Real.log T ^ k with hc₂def
    have hc₁ : 0 ≤ c₁ := by positivity
    have hc₂ : 0 ≤ c₂ := by positivity
    have hpt : ∀ m, wt S m ≠ 0 →
        ‖A T ((a : ℝ) / b) ψ g S m - Atil T ((a : ℝ) / b) δ ψ g S m‖ ≤
          Fab a b X c₁ c₂ (Mp S m) (Nm S m) := by
      intro m hw
      have hpos := pos_of_wt_ne_zero hw
      obtain ⟨h4a, h4b⟩ := h4 T hT4 _ hq σ hσ2 ψ hψ hs S m hpos
      refine le_Fab hc₁ hc₂ (Mp_pos hpos) (Nm_pos hpos) ha hb (fun hD => ?_) ?_ ?_
      · exact (h2 T hT1 _ hq δ σ ψ hs S m hpos hD).2.trans
          (mul_le_mul_of_nonneg_right hC2C2' (by positivity))
      · refine h4a.trans ?_
        rw [hc₁def]
        gcongr
      · rw [← log_div_eq]
        refine h4b.trans ?_
        rw [hc₂def]
        gcongr
    have hmu : ((n : ℝ) * Real.log B) ^ k * (Real.log T ^ n / Real.log T ^ k) ≤
        c ^ n * Real.log T ^ n := by
      have h1 : (n : ℝ) * Real.log B ≤ c * Real.log T := by
        have h1a := mul_le_mul_of_nonneg_left hlB (Nat.cast_nonneg n)
        have h1b : (n : ℝ) * ((|R| + 4) * Real.log T) + Real.log T = c * Real.log T := by
          rw [hc]; ring
        linarith
      calc ((n : ℝ) * Real.log B) ^ k * (Real.log T ^ n / Real.log T ^ k)
          ≤ (c * Real.log T) ^ k * (Real.log T ^ n / Real.log T ^ k) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hlB0) h1 k) (by positivity)
        _ = c ^ k * Real.log T ^ n := by
          rw [mul_pow]; field_simp
        _ ≤ c ^ n * Real.log T ^ n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc1 hk) (by positivity)
    have hlabX0 : 0 ≤ 1 + Real.log ((a : ℝ) * b * X) := by
      have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hab1 hX1); linarith
    have hZ0 : 0 ≤ (Real.sqrt X + Real.sqrt ((a : ℝ) * b)) * (1 + Real.log ((a : ℝ) * b * X)) :=
      mul_nonneg (by positivity) hlabX0
    have hO : _ ≤ Co' * ((Real.sqrt X + Real.sqrt ((a : ℝ) * b)) *
        (1 + Real.log ((a : ℝ) * b * X))) := (ho a b ha hb hcop X hX1 (B ^ n)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCoCo' hZ0)
    have hZ : (Real.sqrt X + Real.sqrt ((a : ℝ) * b)) * (1 + Real.log ((a : ℝ) * b * X)) ≤
        ((Real.sqrt C2' + Real.sqrt κ) * U) * (cY * Real.log T) :=
      mul_le_mul (by linarith) hlabX hlabX0 (by positivity)
    have hmu0 : 0 ≤ ((n : ℝ) * Real.log B) ^ k * (Real.log T ^ n / Real.log T ^ k) :=
      mul_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) hlB0) _) (by positivity)
    calc ∑ m ∈ P, ‖wt S m‖ * ‖A T ((a : ℝ) / b) ψ g S m - Atil T ((a : ℝ) / b) δ ψ g S m‖
        ≤ ((n : ℝ) * Real.log B) ^ k * (c₁ * ((1 + Real.log X) / Real.sqrt ((a : ℝ) * b)) +
            c₂ * (Co' * ((Real.sqrt X + Real.sqrt ((a : ℝ) * b)) *
              (1 + Real.log ((a : ℝ) * b * X))))) :=
          sum_norm_le S B a b ha hb hcop _ hX1 hc₁ hc₂ hpt hO
      _ = (((n : ℝ) * Real.log B) ^ k * (Real.log T ^ n / Real.log T ^ k)) *
            (C4' * (U * (1 + Real.log X) + Co' * ((Real.sqrt X + Real.sqrt ((a : ℝ) * b)) *
              (1 + Real.log ((a : ℝ) * b * X))))) := by
          rw [hc₁def, hc₂def, hU]; ring
      _ ≤ (c ^ n * Real.log T ^ n) * (C4' * (U * (cX * Real.log T) +
            Co' * (((Real.sqrt C2' + Real.sqrt κ) * U) * (cY * Real.log T)))) := by
          refine mul_le_mul hmu (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC4'0) ?_
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hlT0.le _))
          · exact mul_le_mul_of_nonneg_left hlX hU0
          · exact mul_le_mul_of_nonneg_left hZ hCo'0
          · exact mul_nonneg hC4'0 (add_nonneg
              (mul_nonneg hU0 (by linarith [Real.log_nonneg hX1])) (mul_nonneg hCo'0 hZ0))
      _ = K * (U * Real.log T ^ (n + 1)) := by
          rw [hK]; ring
  have hpol := hP T hTP ((a : ℝ) / b) hq σ hσ hσ2 ψ hψ hs
  have hCE := Cnopol_eq_Csum hn hg hT1 hq hψ hs
  have hlTn : Real.log T ^ n ≤ Real.log T ^ (n + 2) :=
    pow_le_pow_right₀ hlog (by omega)
  have hlTn1 : Real.log T ^ (n + 1) ≤ Real.log T ^ (n + 2) :=
    pow_le_pow_right₀ hlog (by omega)
  calc ‖Cpsi T ((a : ℝ) / b) ψ g - Ctil T ((a : ℝ) / b) δ ψ g‖
      = ‖(Cpsi T ((a : ℝ) / b) ψ g - Cnopol T ((a : ℝ) / b) ψ g) +
          (Csum T ((a : ℝ) / b) ψ g - Ctil T ((a : ℝ) / b) δ ψ g)‖ := by
        rw [← hCE]; congr 1; ring
    _ ≤ ‖Cpsi T ((a : ℝ) / b) ψ g - Cnopol T ((a : ℝ) / b) ψ g‖ +
          ‖Csum T ((a : ℝ) / b) ψ g - Ctil T ((a : ℝ) / b) δ ψ g‖ := norm_add_le _ _
    _ ≤ |CP| * (U * Real.log T ^ (n + 2)) +
          Fintype.card (Fin n → Kind) * K * (U * Real.log T ^ (n + 2)) := by
        gcongr
        · refine hpol.trans ?_
          calc CP * (T ^ (σ / 2) * Real.log T ^ n) ≤ |CP| * (T ^ (σ / 2) * Real.log T ^ n) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            _ ≤ |CP| * (U * Real.log T ^ (n + 2)) := by gcongr
        · refine hnorm.trans ?_
          refine (Finset.sum_le_card_nsmul _ _ _ fun S _ => hS S).trans ?_
          rw [nsmul_eq_mul, Finset.card_univ]
          calc (Fintype.card (Fin n → Kind) : ℝ) * (K * (U * Real.log T ^ (n + 1)))
              ≤ (Fintype.card (Fin n → Kind) : ℝ) * (K * (U * Real.log T ^ (n + 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hlTn1 hU0) hK0) (Nat.cast_nonneg _)
            _ = (Fintype.card (Fin n → Kind) : ℝ) * K * (U * Real.log T ^ (n + 2)) := by ring
    _ = (|CP| + Fintype.card (Fin n → Kind) * K) *
          (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (n + 2)) := by
        rw [hU]; ring

open Sec3.Lemma31Aux in
/-- **Corollary** [CorOmega>n]: if `ω(a) + ω(b) > n` there is no main term.

Deviation: `(log T)^{n+2}` in place of `log T`, from `Lemma3_1`. -/
theorem CorOmega_gt_n {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ → SuppIn σ ψ →
        n < numPrimeFactors a + numPrimeFactors b →
        ‖Cpsi T ((a : ℝ) / b) ψ g‖
          ≤ C * (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (n + 2)) := by
  obtain ⟨C, T₁, h1⟩ := Lemma3_1 hn hg hδ hκ M
  obtain ⟨T₃, h3⟩ := Lemma3_3 hn hg hδ
  refine ⟨C, max T₁ T₃, ?_⟩
  intro T hT ψ hψ a b σ hab hs hω
  have hzero : Ctil T ((a : ℝ) / b) δ ψ g = 0 := by
    refine Finset.sum_eq_zero fun S _ => ?_
    have hterm : ∀ m, wt S m * Atil T ((a : ℝ) / b) δ ψ g S m = 0 := by
      intro m
      by_contra hne
      obtain ⟨hw, hA⟩ := mul_ne_zero_iff.1 hne
      have hpos := pos_of_wt_ne_zero hw
      have heq := h3 T (le_trans (le_max_right _ _) hT) a b σ ψ hab.b_pos hab.b_le_a
        hab.coprime hab.k2 hs S m hpos hA
      have haM : a ∣ Mp S m := hab.coprime.dvd_of_dvd_mul_left ⟨Nm S m, heq.symm⟩
      have hbN : b ∣ Nm S m := hab.coprime.symm.dvd_of_dvd_mul_left ⟨Mp S m, heq⟩
      have hωa : numPrimeFactors a ≤ numPrimeFactors (Mp S m) :=
        Finset.card_le_card (Nat.primeFactors_mono haM (Mp_pos hpos).ne')
      have hωb : numPrimeFactors b ≤ numPrimeFactors (Nm S m) :=
        Finset.card_le_card (Nat.primeFactors_mono hbN (Nm_pos hpos).ne')
      have hωS := (Sec3.numPrimeFactors_of_wt_ne_zero hw).1
      have := numS_le S
      omega
    simp [hterm]
  have := h1 T (le_trans (le_max_left _ _) hT) ψ hψ a b σ hab hs
  rwa [hzero, sub_zero] at this

end TwistedCorrelations.Proof
