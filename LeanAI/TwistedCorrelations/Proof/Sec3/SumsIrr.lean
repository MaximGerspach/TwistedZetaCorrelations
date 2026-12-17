/-
  Section 3 of the paper: the two sums over `(M, N)` in the proof of [Prop3.1++Irr], for a
  real `q ≥ 1`.

  * `Σ_far`: the pairs with `|log(M/qN)| ≥ η`, as `S₁ + S₂` in the paper.  On `S₂`
    (`|log| ≥ log 2`), `Σ_{MN ≤ X} 1/√(MN) ≤ 2√X (1 + log X)`.  On `S₁`, split dyadically,
    `H ≤ |log(M/qN)| < 2H` with `η ≤ H < log 2`.  For each `N` there are `≪ qNH + 1` such
    `M`, with `√(MN) ≫ √q N` and `N ≪ √(X/q)`.  So each block is
    `≪ (1/H)(H √X + (1 + log X)/√q)`, and summing over the `≪ 1 + log(1/η)` blocks gives
    the bound.
  * `Σ_near`: the pairs with `|log(M/qN)| ≤ η` and `ω(MN) ≤ n`, under the hypothesis (from
    (K4)) that no such pair has `N ≤ H₀`.  Write `M/N = M'/N'` in lowest terms; the multiple
    `k` contributes `Σ_k 1/k ≤ 1 + log X`, and `ω(M'N') ≤ n` forces `N' > H₀`.  Split `N'`
    dyadically into `[H, 2H)`.  Distinct fractions `M'/N'` there are `> 1/(4H²)` apart, and
    lie in an interval of length `≤ 3qη` around `q`, so there are `≤ 1 + 12qηH²` of them.
    Each has `√(M'N') ≥ H √(q/2)`, and `H ≤ √(2X/q)`.  Summing over `H` gives
    `≪ 1/(√q H₀) + η √X`.  (The paper treats small and large `H` separately; the spacing
    argument `|uN' - vM'| ≥ 1` is the same.)
  The sums run over `M, N ≤ K` for an arbitrary `K`; the bounds do not depend on `K`.
-/
import LeanAI.TwistedCorrelations.Statement

open scoped BigOperators

noncomputable section

namespace TwistedCorrelations.Proof.Sec3.SumsIrrAux

/-! Helper lemmas for `far_sum_le` and `near_sum_le`. -/

lemma abs_sub_one_le_of_abs_log_le {t δ : ℝ} (ht : 0 < t) (hδ : δ ≤ 1 / 2)
    (h : |Real.log t| ≤ δ) : |t - 1| ≤ 2 * δ ∧ 1 / 2 ≤ t := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h
  rcases le_or_gt 1 t with ht1 | ht1
  · have hl : Real.log t ≤ δ := (le_abs_self _).trans h
    have h1 := (Real.one_sub_inv_le_log_of_pos ht).trans hl
    have h2 : t - 1 ≤ δ * t := by
      have h3 : 1 ≤ δ + t⁻¹ := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 ht.le
      rw [mul_add, mul_inv_cancel₀ ht.ne', mul_one] at h4
      linarith
    have ht2 : t ≤ 2 := by nlinarith
    refine ⟨?_, by linarith⟩
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  · have hl : -Real.log t ≤ δ := (neg_le_abs _).trans h
    have := Real.log_le_sub_one_of_pos ht
    refine ⟨?_, by linarith⟩
    rw [abs_of_neg (by linarith)]
    linarith

lemma card_filter_abs_sub_le (K : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    (((Finset.Icc 1 K).filter (fun M : ℕ => |(M : ℝ) - a| ≤ r)).card : ℝ) ≤ 2 * r + 1 := by
  have hsub : (Finset.Icc 1 K).filter (fun M : ℕ => |(M : ℝ) - a| ≤ r) ⊆
      Finset.Icc ⌈a - r⌉₊ ⌊a + r⌋₊ := by
    intro M hM
    simp only [Finset.mem_filter] at hM
    rw [abs_le] at hM
    rw [Finset.mem_Icc]
    exact ⟨Nat.ceil_le.mpr (by linarith [hM.2.1]), Nat.le_floor (by linarith [hM.2.2])⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have h1 := Nat.floor_le (show 0 ≤ a + r by linarith)
  have h2 := Nat.le_ceil (a - r)
  calc _ ≤ ((⌊a + r⌋₊ + 1 - ⌈a - r⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 2 * r + 1 := by
      rcases le_or_gt ⌈a - r⌉₊ (⌊a + r⌋₊ + 1) with h | h
      · rw [Nat.cast_sub h]; push_cast; linarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp; linarith

lemma filter_le_subset (K : ℕ) (Y : ℝ) :
    (Finset.Icc 1 K).filter (fun N : ℕ => (N : ℝ) ≤ Y) ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
  intro N hN
  simp only [Finset.mem_filter, Finset.mem_Icc] at hN ⊢
  exact ⟨hN.1.1, Nat.le_floor hN.2⟩

lemma card_filter_le (K : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    (((Finset.Icc 1 K).filter (fun N : ℕ => (N : ℝ) ≤ Y)).card : ℝ) ≤ Y := by
  have hc := Finset.card_le_card (filter_le_subset K Y)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  calc _ ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hc
    _ ≤ Y := Nat.floor_le hY

lemma sum_Icc_floor_inv_le {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ N ∈ Finset.Icc 1 ⌊Y⌋₊, 1 / (N : ℝ) ≤ 1 + Real.log Y := by
  calc _ = (harmonic ⌊Y⌋₊ : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ 1 + Real.log ⌊Y⌋₊ := harmonic_le_one_add_log _
    _ ≤ 1 + Real.log Y := by
        have h1 : (0:ℝ) < ⌊Y⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hY
        gcongr
        exact Nat.floor_le (by linarith)

lemma sum_inv_le (K : ℕ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ N ∈ Finset.Icc 1 K, (if (N : ℝ) ≤ Y then 1 / (N : ℝ) else 0) ≤ 1 + Real.log Y := by
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ N ∈ Finset.Icc 1 ⌊Y⌋₊, 1 / (N : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_le_subset K Y)
          (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log Y := sum_Icc_floor_inv_le hY

lemma sum_Icc_inv_sqrt_le (n : ℕ) :
    ∑ M ∈ Finset.Icc 1 n, 1 / Real.sqrt M ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hs : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have hr : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
    have hspos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ hspos]
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]
    push_cast
    linarith

lemma sum_inv_sqrt_le (K : ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ M ∈ Finset.Icc 1 K, (if (M : ℝ) ≤ Y then 1 / Real.sqrt M else 0) ≤ 2 * Real.sqrt Y := by
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ M ∈ Finset.Icc 1 ⌊Y⌋₊, 1 / Real.sqrt M :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_le_subset K Y)
          (fun _ _ _ => by positivity)
    _ ≤ 2 * Real.sqrt ⌊Y⌋₊ := sum_Icc_inv_sqrt_le _
    _ ≤ 2 * Real.sqrt Y := by
        gcongr
        exact Nat.floor_le hY

/-- `Σ_{MN ≤ X} 1/√(MN) ≤ 2√X (1 + log X)`. -/
lemma sum_inv_sqrt_mul_le (K : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
      (if (M : ℝ) * N ≤ X then 1 / Real.sqrt ((M : ℝ) * N) else 0) ≤
      2 * Real.sqrt X * (1 + Real.log X) := by
  rw [Finset.sum_comm]
  calc _ ≤ ∑ N ∈ Finset.Icc 1 K, (2 * Real.sqrt X) *
        (if (N : ℝ) ≤ X then 1 / (N : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hN).1
        have hNpos : (0 : ℝ) < N := by linarith
        by_cases hNX : (N : ℝ) ≤ X
        · rw [ite_eq_left hNX]
          have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
          calc _ = ∑ M ∈ Finset.Icc 1 K, (1 / Real.sqrt N) *
                (if (M : ℝ) ≤ X / N then 1 / Real.sqrt M else 0) := by
                apply Finset.sum_congr rfl
                intro M _
                have hiff : (M : ℝ) * N ≤ X ↔ (M : ℝ) ≤ X / N := (le_div_iff₀ hNpos).symm
                by_cases hM : (M : ℝ) * N ≤ X
                · rw [ite_eq_left hM, ite_eq_left (hiff.mp hM), Real.sqrt_mul (by positivity)]
                  field_simp
                · rw [ite_eq_right hM, ite_eq_right (fun h => hM (hiff.mpr h)), mul_zero]
            _ = (1 / Real.sqrt N) * ∑ M ∈ Finset.Icc 1 K,
                (if (M : ℝ) ≤ X / N then 1 / Real.sqrt M else 0) := by rw [Finset.mul_sum]
            _ ≤ (1 / Real.sqrt N) * (2 * Real.sqrt (X / N)) := by
                gcongr
                exact sum_inv_sqrt_le K (by positivity)
            _ = 2 * Real.sqrt X * (1 / N) := by
                rw [Real.sqrt_div' _ hNpos.le]
                have := Real.sq_sqrt hNpos.le
                field_simp
                rw [this]
        · rw [ite_eq_right hNX, mul_zero]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro M hM
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hM).1
          rw [ite_eq_right]
          intro h
          apply hNX
          nlinarith
    _ = 2 * Real.sqrt X * ∑ N ∈ Finset.Icc 1 K, (if (N : ℝ) ≤ X then 1 / (N : ℝ) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * Real.sqrt X * (1 + Real.log X) := by
        gcongr
        exact sum_inv_le K hX


/-- Facts about one pair `(M, N)` with `MN ≤ X` and `|log(M/(qN))| ≤ δ ≤ 1/2`. -/
lemma pair_facts {q X δ : ℝ} {M N : ℕ} (hq : 0 < q) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hδ : δ ≤ 1 / 2) (hMN : (M : ℝ) * N ≤ X) (hlog : |Real.log ((M : ℝ) / (q * N))| ≤ δ) :
    |(M : ℝ) - q * N| ≤ 2 * δ * (q * N) ∧ q * (N : ℝ) ^ 2 ≤ 2 * X ∧
      1 / Real.sqrt ((M : ℝ) * N) ≤ 2 / (N * Real.sqrt q) := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hqN : 0 < q * N := by positivity
  obtain ⟨h1, h2⟩ := abs_sub_one_le_of_abs_log_le (by positivity) hδ hlog
  have hMeq : (M : ℝ) = (M / (q * N)) * (q * N) := by field_simp
  have hMge : q * N / 2 ≤ M := by
    rw [hMeq]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hMeq, show (M : ℝ) / (q * N) * (q * N) - q * N = (M / (q * N) - 1) * (q * N) by ring,
      abs_mul, abs_of_pos hqN]
    nlinarith
  · nlinarith
  · have hMN0 : 0 < (M : ℝ) * N := by positivity
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hMN0) (by positivity)]
    have : (N : ℝ) * Real.sqrt q = Real.sqrt (q * N ^ 2) := by
      rw [Real.sqrt_mul hq.le, Real.sqrt_sq hNpos.le]; ring
    rw [one_mul, this]
    calc Real.sqrt (q * N ^ 2) ≤ Real.sqrt (4 * ((M : ℝ) * N)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * Real.sqrt ((M : ℝ) * N) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]

lemma sqrt_mul_sqrt_div_le {q X : ℝ} (hq : 0 < q) (hX : 0 ≤ X) :
    Real.sqrt q * Real.sqrt (2 * X / q) ≤ 2 * Real.sqrt X := by
  rw [← Real.sqrt_mul hq.le, show q * (2 * X / q) = 2 * X by field_simp]
  calc Real.sqrt (2 * X) ≤ Real.sqrt (2 ^ 2 * X) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 2 * Real.sqrt X := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- One dyadic block of `S₁`: `Σ_{MN ≤ X, |log(M/qN)| ≤ 2H} 1/√(MN) ≤ 32 H √X + 4(1 + log X)/√q`. -/
lemma far_block (K : ℕ) {q X H : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hH0 : 0 < H) (hH : H ≤ 1 / 4) :
    ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
      (if (M : ℝ) * N ≤ X ∧ |Real.log ((M : ℝ) / (q * N))| ≤ 2 * H then
        1 / Real.sqrt ((M : ℝ) * N) else 0) ≤
      32 * H * Real.sqrt X + 4 * (1 + Real.log X) / Real.sqrt q := by
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  rw [Finset.sum_comm]
  calc _ ≤ ∑ N ∈ Finset.Icc 1 K,
        ((if (N : ℝ) ≤ Real.sqrt (2 * X / q) then 16 * H * Real.sqrt q else 0)
          + (2 / Real.sqrt q) * (if (N : ℝ) ≤ 2 * X then 1 / (N : ℝ) else 0)) := by
        apply Finset.sum_le_sum
        intro N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hN).1
        have hNpos : (0 : ℝ) < N := by linarith
        have key : ∀ M ∈ Finset.Icc 1 K,
            (M : ℝ) * N ≤ X ∧ |Real.log ((M : ℝ) / (q * N))| ≤ 2 * H →
            |(M : ℝ) - q * N| ≤ 2 * (2 * H) * (q * N) ∧ q * (N : ℝ) ^ 2 ≤ 2 * X ∧
              1 / Real.sqrt ((M : ℝ) * N) ≤ 2 / (N * Real.sqrt q) := fun M hM hc =>
          pair_facts hq0 (Finset.mem_Icc.mp hM).1 (Finset.mem_Icc.mp hN).1 (by linarith) hc.1 hc.2
        by_cases hNX : q * (N : ℝ) ^ 2 ≤ 2 * X
        · have hN2 : (N : ℝ) ≤ Real.sqrt (2 * X / q) := by
            rw [Real.le_sqrt hNpos.le (by positivity), le_div_iff₀ hq0]; linarith
          have hN3 : (N : ℝ) ≤ 2 * X := by nlinarith
          rw [ite_eq_left hN2, ite_eq_left hN3, ← Finset.sum_filter]
          calc _ ≤ (((Finset.Icc 1 K).filter (fun M : ℕ => (M : ℝ) * N ≤ X ∧
                  |Real.log ((M : ℝ) / (q * N))| ≤ 2 * H)).card : ℝ) *
                  (2 / (N * Real.sqrt q)) := by
                rw [← nsmul_eq_mul]
                apply Finset.sum_le_card_nsmul
                intro M hM
                rw [Finset.mem_filter] at hM
                exact (key M hM.1 hM.2).2.2
            _ ≤ (8 * H * (q * N) + 1) * (2 / (N * Real.sqrt q)) := by
                gcongr
                calc _ ≤ (((Finset.Icc 1 K).filter
                        (fun M : ℕ => |(M : ℝ) - q * N| ≤ 4 * H * (q * N))).card : ℝ) := by
                      refine Nat.cast_le.mpr (Finset.card_le_card ?_)
                      intro M hM
                      rw [Finset.mem_filter] at hM ⊢
                      exact ⟨hM.1, by linarith [(key M hM.1 hM.2).1]⟩
                  _ ≤ 2 * (4 * H * (q * N)) + 1 :=
                      card_filter_abs_sub_le K (by positivity) (by positivity)
                  _ = 8 * H * (q * N) + 1 := by ring
            _ = 16 * H * Real.sqrt q + 2 / Real.sqrt q * (1 / N) := by
                field_simp
                rw [Real.sq_sqrt hq0.le]; ring
        · have h0 : ∑ M ∈ Finset.Icc 1 K, (if (M : ℝ) * N ≤ X ∧
              |Real.log ((M : ℝ) / (q * N))| ≤ 2 * H then 1 / Real.sqrt ((M : ℝ) * N) else 0) =
              0 := by
            apply Finset.sum_eq_zero
            intro M hM
            rw [ite_eq_right]
            intro hc
            exact hNX (key M hM hc).2.1
          rw [h0]
          positivity
    _ = 16 * H * Real.sqrt q * (((Finset.Icc 1 K).filter
          (fun N : ℕ => (N : ℝ) ≤ Real.sqrt (2 * X / q))).card : ℝ) +
        (2 / Real.sqrt q) *
          ∑ N ∈ Finset.Icc 1 K, (if (N : ℝ) ≤ 2 * X then 1 / (N : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
        ring
    _ ≤ 16 * H * Real.sqrt q * Real.sqrt (2 * X / q) +
        (2 / Real.sqrt q) * (1 + Real.log (2 * X)) := by
        gcongr
        · exact card_filter_le K (Real.sqrt_nonneg _)
        · exact sum_inv_le K (by linarith)
    _ = 16 * H * (Real.sqrt q * Real.sqrt (2 * X / q)) +
        2 * (1 + Real.log (2 * X)) / Real.sqrt q := by ring
    _ ≤ 16 * H * (2 * Real.sqrt X) + 2 * (2 * (1 + Real.log X)) / Real.sqrt q := by
        have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
        have h2 : Real.log (2 * X) ≤ 1 + Real.log X := by
          rw [Real.log_mul (by norm_num) (by linarith)]
          have := Real.log_two_lt_d9; linarith
        have h3 := sqrt_mul_sqrt_div_le hq0 (show 0 ≤ X by linarith)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h3 (by positivity)
        · exact div_le_div_of_nonneg_right (by linarith) hsq.le
    _ = 32 * H * Real.sqrt X + 4 * (1 + Real.log X) / Real.sqrt q := by ring



/-- `Σ_{i < I, c 2^i ≤ B} c 2^i ≤ max 0 (2B - c)`. -/
lemma sum_geom_ite_le (B : ℝ) : ∀ (I : ℕ) (c : ℝ), 0 < c →
    ∑ i ∈ Finset.range I, (if c * 2 ^ i ≤ B then c * 2 ^ i else 0) ≤ max 0 (2 * B - c) := by
  intro I
  induction I with
  | zero => intro c _; simp
  | succ I ih =>
    intro c hc
    rw [Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range I, (if c * 2 ^ (i + 1) ≤ B then c * 2 ^ (i + 1) else 0) =
        (if (2 * c) * 2 ^ i ≤ B then (2 * c) * 2 ^ i else 0) := by
      intro i _
      rw [show c * 2 ^ (i + 1) = (2 * c) * 2 ^ i by ring]
    rw [Finset.sum_congr rfl e, pow_zero, mul_one]
    have h := ih (2 * c) (by linarith)
    by_cases hcB : c ≤ B
    · rw [ite_eq_left hcB]
      rw [max_eq_right (show (0:ℝ) ≤ 2 * B - 2 * c by linarith)] at h
      have := le_max_right 0 (2 * B - c)
      linarith
    · rw [ite_eq_right hcB]
      rw [max_eq_left (show 2 * B - 2 * c ≤ (0:ℝ) by linarith)] at h
      have := le_max_left 0 (2 * B - c)
      linarith

/-- Coprime pairs `(a, b)` with `b < 2H` and `|a/b - q| ≤ 2qη`: at most `16 q η H² + 1`, since
the fractions `a/b` are distinct and pairwise more than `1/(4H²)` apart. -/
lemma card_fractions_le {q η H : ℝ} (hq : 0 < q) (hη : 0 ≤ η) (hH : 0 < H)
    (P : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, Nat.Coprime p.1 p.2 ∧ 0 < p.2 ∧ (p.2 : ℝ) < 2 * H ∧
      |(p.1 : ℝ) / p.2 - q| ≤ 2 * q * η) :
    (P.card : ℝ) ≤ 16 * q * η * H ^ 2 + 1 := by
  set lo := q - 2 * q * η with hlo
  let φ : ℕ × ℕ → ℕ := fun p => ⌊4 * H ^ 2 * ((p.1 : ℝ) / p.2 - lo)⌋₊
  have hmaps : Set.MapsTo φ P (Finset.range (⌊16 * q * η * H ^ 2⌋₊ + 1)) := by
    intro p hp
    obtain ⟨_, _, _, h⟩ := hP p hp
    rw [abs_le] at h
    simp only [Finset.coe_range, Set.mem_Iio, φ]
    rw [Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have : (p.1 : ℝ) / p.2 - lo ≤ 4 * q * η := by rw [hlo]; linarith
    nlinarith [sq_nonneg H]
  have hinj : Set.InjOn φ P := by
    intro p hp p' hp' hφ
    obtain ⟨hc, hb, hb2, h⟩ := hP p hp
    obtain ⟨hc', hb', hb2', h'⟩ := hP p' hp'
    by_contra hne
    have hcross : p.1 * p'.2 ≠ p'.1 * p.2 := by
      intro heq
      apply hne
      have h1 : p.2 ∣ p'.2 :=
        hc.symm.dvd_of_dvd_mul_left (Dvd.intro_left p'.1 heq.symm)
      have h2 : p'.2 ∣ p.2 :=
        hc'.symm.dvd_of_dvd_mul_left (Dvd.intro_left p.1 heq)
      have h3 : p.2 = p'.2 := Nat.dvd_antisymm h1 h2
      have h4 : p.1 = p'.1 := by
        rw [h3] at heq
        exact Nat.eq_of_mul_eq_mul_right hb' heq
      exact Prod.ext h4 h3
    have hbr : (0 : ℝ) < p.2 := by exact_mod_cast hb
    have hbr' : (0 : ℝ) < p'.2 := by exact_mod_cast hb'
    have hd : 1 ≤ |(p.1 : ℝ) * p'.2 - p'.1 * p.2| := by
      rcases lt_or_gt_of_ne hcross with hlt | hlt
      · have : ((p.1 * p'.2 : ℕ) : ℝ) + 1 ≤ ((p'.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      · have : ((p'.1 * p.2 : ℕ) : ℝ) + 1 ≤ ((p.1 * p'.2 : ℕ) : ℝ) := by exact_mod_cast hlt
        push_cast at this
        rw [abs_of_pos (by linarith)]
        linarith
    -- the floors agree, so the arguments differ by less than `1`
    have hu0 : 0 ≤ 4 * H ^ 2 * ((p.1 : ℝ) / p.2 - lo) := by
      rw [abs_le] at h; rw [hlo]; nlinarith [sq_nonneg H]
    have hu0' : 0 ≤ 4 * H ^ 2 * ((p'.1 : ℝ) / p'.2 - lo) := by
      rw [abs_le] at h'; rw [hlo]; nlinarith [sq_nonneg H]
    have hφ' : ⌊4 * H ^ 2 * ((p.1 : ℝ) / p.2 - lo)⌋₊ =
        ⌊4 * H ^ 2 * ((p'.1 : ℝ) / p'.2 - lo)⌋₊ := hφ
    have f1 := Nat.floor_le hu0
    have f2 := Nat.lt_floor_add_one (4 * H ^ 2 * ((p.1 : ℝ) / p.2 - lo))
    have f3 := Nat.floor_le hu0'
    have f4 := Nat.lt_floor_add_one (4 * H ^ 2 * ((p'.1 : ℝ) / p'.2 - lo))
    rw [hφ'] at f1 f2
    have hdiff : |4 * H ^ 2 * ((p.1 : ℝ) / p.2 - p'.1 / p'.2)| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    have hx : (p.1 : ℝ) / p.2 - p'.1 / p'.2 = ((p.1 : ℝ) * p'.2 - p'.1 * p.2) / (p.2 * p'.2) := by
      field_simp
    rw [hx, abs_mul, abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * H ^ 2),
      abs_of_pos (by positivity : (0:ℝ) < p.2 * p'.2), mul_div_assoc', div_lt_one (by positivity)]
      at hdiff
    have hprod : (p.2 : ℝ) * p'.2 < 4 * H ^ 2 := by nlinarith
    nlinarith
  have hc := Finset.card_le_card_of_injOn φ hmaps hinj
  rw [Finset.card_range] at hc
  calc (P.card : ℝ) ≤ ((⌊16 * q * η * H ^ 2⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ 16 * q * η * H ^ 2 + 1 := by
        push_cast
        have := Nat.floor_le (show 0 ≤ 16 * q * η * H ^ 2 by positivity)
        linarith

/-- The sum over coprime pairs with `N > H₀`: `≤ 4/(√q H₀) + 128 η √X`. -/
lemma near_coprime_le (K : ℕ) {q X η H₀ : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hη0 : 0 < η)
    (hη : η ≤ 1 / 2) (hH₀ : 1 ≤ H₀) :
    ∑ p ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2 ∧
        (p.1 : ℝ) * p.2 ≤ X ∧ |Real.log ((p.1 : ℝ) / (q * p.2))| ≤ η ∧ H₀ < p.2),
      1 / Real.sqrt ((p.1 : ℝ) * p.2) ≤ 4 / (Real.sqrt q * H₀) + 128 * η * Real.sqrt X := by
  classical
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hH₀0 : 0 < H₀ := by linarith
  set T := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2 ∧
        (p.1 : ℝ) * p.2 ≤ X ∧ |Real.log ((p.1 : ℝ) / (q * p.2))| ≤ η ∧ H₀ < p.2) with hT
  have key : ∀ p ∈ T, Nat.Coprime p.1 p.2 ∧ 0 < p.2 ∧ p.2 ≤ K ∧ H₀ < p.2 ∧
      (p.2 : ℝ) ≤ Real.sqrt (2 * X / q) ∧ |(p.1 : ℝ) / p.2 - q| ≤ 2 * q * η ∧
      1 / Real.sqrt ((p.1 : ℝ) * p.2) ≤ 2 / (p.2 * Real.sqrt q) := by
    intro p hp
    rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hM1, hMK⟩, ⟨hN1, hNK⟩⟩, hcop, hMN, hlog, hH⟩ := hp
    obtain ⟨f1, f2, f3⟩ := pair_facts hq0 hM1 hN1 hη hMN hlog
    have hNpos : (0 : ℝ) < p.2 := by exact_mod_cast hN1
    refine ⟨hcop, by omega, hNK, hH, ?_, ?_, f3⟩
    · rw [Real.le_sqrt hNpos.le (by positivity), le_div_iff₀ hq0]; linarith
    · rw [show (p.1 : ℝ) / p.2 - q = ((p.1 : ℝ) - q * p.2) / p.2 by field_simp, abs_div,
        abs_of_pos hNpos, div_le_iff₀ hNpos]
      linarith
  have hdecomp : ∑ p ∈ T, 1 / Real.sqrt ((p.1 : ℝ) * p.2) ≤
      ∑ i ∈ Finset.range K, ∑ p ∈ T.filter
        (fun p : ℕ × ℕ => H₀ * 2 ^ i ≤ p.2 ∧ (p.2 : ℝ) < 2 * (H₀ * 2 ^ i)),
        1 / Real.sqrt ((p.1 : ℝ) * p.2) := by
    calc ∑ p ∈ T, 1 / Real.sqrt ((p.1 : ℝ) * p.2)
        ≤ ∑ p ∈ T, ∑ i ∈ Finset.range K,
          (if H₀ * 2 ^ i ≤ p.2 ∧ (p.2 : ℝ) < 2 * (H₀ * 2 ^ i) then
            1 / Real.sqrt ((p.1 : ℝ) * p.2) else 0) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨_, _, hNK, hH, _⟩ := key p hp
          have hx : (1 : ℝ) ≤ p.2 / H₀ := by rw [le_div_iff₀ hH₀0]; linarith
          obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
          have hi1' : H₀ * 2 ^ i ≤ p.2 := by rw [le_div_iff₀ hH₀0] at hi1; linarith
          have hi2' : (p.2 : ℝ) < 2 * (H₀ * 2 ^ i) := by
            rw [div_lt_iff₀ hH₀0, pow_succ] at hi2; linarith
          have hiK : i < K := by
            have h1 : (2 : ℝ) ^ i ≤ K := by
              calc (2 : ℝ) ^ i ≤ H₀ * 2 ^ i := by nlinarith [pow_pos (two_pos : (0:ℝ) < 2) i]
                _ ≤ p.2 := hi1'
                _ ≤ K := by exact_mod_cast hNK
            have h2 : (K : ℝ) < 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
            exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (h1.trans_lt h2)
          have := Finset.single_le_sum (f := fun i => (if H₀ * 2 ^ i ≤ p.2 ∧
            (p.2 : ℝ) < 2 * (H₀ * 2 ^ i) then 1 / Real.sqrt ((p.1 : ℝ) * p.2) else 0))
            (fun j _ => by positivity) (Finset.mem_range.mpr hiK)
          rw [ite_eq_left ⟨hi1', hi2'⟩] at this
          exact this
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => (Finset.sum_filter _ _).symm)
  have hblock : ∀ i : ℕ, ∑ p ∈ T.filter
      (fun p : ℕ × ℕ => H₀ * 2 ^ i ≤ p.2 ∧ (p.2 : ℝ) < 2 * (H₀ * 2 ^ i)),
      1 / Real.sqrt ((p.1 : ℝ) * p.2) ≤
      32 * η * Real.sqrt q * (if H₀ * 2 ^ i ≤ Real.sqrt (2 * X / q) then H₀ * 2 ^ i else 0) +
        2 / (Real.sqrt q * H₀) * (1 / 2) ^ i := by
    intro i
    have hH : 0 < H₀ * 2 ^ i := by positivity
    by_cases hHB : H₀ * 2 ^ i ≤ Real.sqrt (2 * X / q)
    · rw [ite_eq_left hHB]
      calc _ ≤ ((T.filter (fun p : ℕ × ℕ => H₀ * 2 ^ i ≤ p.2 ∧
              (p.2 : ℝ) < 2 * (H₀ * 2 ^ i))).card : ℝ) *
              (2 / (H₀ * 2 ^ i * Real.sqrt q)) := by
            rw [← nsmul_eq_mul]
            apply Finset.sum_le_card_nsmul
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨_, _, _, _, _, _, f⟩ := key p hp.1
            calc _ ≤ 2 / (p.2 * Real.sqrt q) := f
              _ ≤ 2 / (H₀ * 2 ^ i * Real.sqrt q) := by
                  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  exact mul_le_mul_of_nonneg_right hp.2.1 hsq.le
        _ ≤ (16 * q * η * (H₀ * 2 ^ i) ^ 2 + 1) * (2 / (H₀ * 2 ^ i * Real.sqrt q)) := by
            gcongr
            apply card_fractions_le hq0 hη0.le hH
            intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hc, hb, _, _, _, hf, _⟩ := key p hp.1
            exact ⟨hc, hb, hp.2.2, hf⟩
        _ = 32 * η * Real.sqrt q * (H₀ * 2 ^ i) + 2 / (Real.sqrt q * H₀) * (1 / 2) ^ i := by
            rw [one_div_pow]
            field_simp
            rw [Real.sq_sqrt hq0.le]
            ring
    · rw [ite_eq_right hHB, mul_zero, zero_add]
      have hempty : T.filter (fun p : ℕ × ℕ => H₀ * 2 ^ i ≤ p.2 ∧
          (p.2 : ℝ) < 2 * (H₀ * 2 ^ i)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨_, _, _, _, hb, _, _⟩ := key p hp.1
        exact hHB (hp.2.1.trans hb)
      rw [hempty, Finset.sum_empty]
      positivity
  have hB0 : 0 ≤ Real.sqrt (2 * X / q) := Real.sqrt_nonneg _
  calc ∑ p ∈ T, 1 / Real.sqrt ((p.1 : ℝ) * p.2)
      ≤ ∑ i ∈ Finset.range K, ∑ p ∈ T.filter
        (fun p : ℕ × ℕ => H₀ * 2 ^ i ≤ p.2 ∧ (p.2 : ℝ) < 2 * (H₀ * 2 ^ i)),
        1 / Real.sqrt ((p.1 : ℝ) * p.2) := hdecomp
    _ ≤ ∑ i ∈ Finset.range K, (32 * η * Real.sqrt q *
          (if H₀ * 2 ^ i ≤ Real.sqrt (2 * X / q) then H₀ * 2 ^ i else 0) +
        2 / (Real.sqrt q * H₀) * (1 / 2) ^ i) := Finset.sum_le_sum (fun i _ => hblock i)
    _ = 32 * η * Real.sqrt q * ∑ i ∈ Finset.range K,
          (if H₀ * 2 ^ i ≤ Real.sqrt (2 * X / q) then H₀ * 2 ^ i else 0) +
        2 / (Real.sqrt q * H₀) * ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 32 * η * Real.sqrt q * (2 * Real.sqrt (2 * X / q)) + 2 / (Real.sqrt q * H₀) * 2 := by
        gcongr
        · exact (sum_geom_ite_le _ K H₀ hH₀0).trans (max_le (by linarith) (by linarith))
        · exact sum_geometric_two_le K
    _ ≤ 4 / (Real.sqrt q * H₀) + 128 * η * Real.sqrt X := by
        have h0 := sqrt_mul_sqrt_div_le hq0 (show 0 ≤ X by linarith)
        have h1 : 32 * η * Real.sqrt q * (2 * Real.sqrt (2 * X / q)) =
            64 * η * (Real.sqrt q * Real.sqrt (2 * X / q)) := by ring
        have h2 : 64 * η * (Real.sqrt q * Real.sqrt (2 * X / q)) ≤ 64 * η * (2 * Real.sqrt X) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
        have h3 : 2 / (Real.sqrt q * H₀) * 2 = 4 / (Real.sqrt q * H₀) := by ring
        linarith

end TwistedCorrelations.Proof.Sec3.SumsIrrAux

namespace TwistedCorrelations.Proof.Sec3

open SumsIrrAux in
/-- `Σ_{MN ≤ X, |log(M/qN)| ≥ η} 1/(√(MN) |log(M/qN)|) ≪ √X log(X/η) + log X/(√q η)`. -/
theorem far_sum_le : ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q → ∀ X : ℝ, 1 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 →
    ∀ K : ℕ,
      ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        (if (M : ℝ) * N ≤ X ∧ η ≤ |Real.log ((M : ℝ) / (q * N))| then
          1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((M : ℝ) / (q * N))|) else 0) ≤
        C * (Real.sqrt X * (1 + Real.log X + Real.log (1 / η)) +
          (1 + Real.log X) / (Real.sqrt q * η)) := by
  refine ⟨64, fun q hq X hX η hη0 hη K => ?_⟩
  classical
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  -- the dyadic blocks `H_i = η 2^i`, `i < I`, cover `[η, 1/4)`
  have hex : ∃ i : ℕ, (1 / 4 : ℝ) ≤ η * 2 ^ i := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (4 * η)) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  set I := Nat.find hex with hIdef
  have hI : (1 / 4 : ℝ) ≤ η * 2 ^ I := Nat.find_spec hex
  have hIlt : ∀ i < I, η * 2 ^ i < 1 / 4 := fun i hi => not_le.mp (Nat.find_min hex hi)
  have hlogη : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
  have hIbound : (I : ℝ) ≤ 1 + 2 * Real.log (1 / η) := by
    rcases Nat.eq_zero_or_pos I with h | h
    · rw [h]; push_cast; linarith
    · have hJ := hIlt (I - 1) (by omega)
      have h2 : (2 : ℝ) ^ (I - 1) < 1 / η := by
        rw [lt_div_iff₀ hη0]; linarith
      have h3 := Real.log_lt_log (by positivity) h2
      rw [Real.log_pow] at h3
      have h4 := Real.log_two_gt_d9
      have h5 : ((I - 1 : ℕ) : ℝ) = (I : ℝ) - 1 := Nat.cast_pred h
      rw [h5] at h3
      have h6 : (1 : ℝ) ≤ I := by exact_mod_cast h
      nlinarith
  -- pointwise bound for `1/|log|`
  have hpt : ∀ M ∈ Finset.Icc 1 K, ∀ N ∈ Finset.Icc 1 K,
      (if (M : ℝ) * N ≤ X ∧ η ≤ |Real.log ((M : ℝ) / (q * N))| then
          1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((M : ℝ) / (q * N))|) else 0) ≤
        4 * (if (M : ℝ) * N ≤ X then 1 / Real.sqrt ((M : ℝ) * N) else 0) +
        ∑ i ∈ Finset.range I, 1 / (η * 2 ^ i) *
          (if (M : ℝ) * N ≤ X ∧ |Real.log ((M : ℝ) / (q * N))| ≤ 2 * (η * 2 ^ i) then
            1 / Real.sqrt ((M : ℝ) * N) else 0) := by
    intro M hM N hN
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hM).1
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hN).1
    have hs : 0 < Real.sqrt ((M : ℝ) * N) := Real.sqrt_pos.mpr (by positivity)
    have hsum : 0 ≤ ∑ i ∈ Finset.range I, 1 / (η * 2 ^ i) *
          (if (M : ℝ) * N ≤ X ∧ |Real.log ((M : ℝ) / (q * N))| ≤ 2 * (η * 2 ^ i) then
            1 / Real.sqrt ((M : ℝ) * N) else 0) :=
      Finset.sum_nonneg (fun i _ => by positivity)
    by_cases hc : (M : ℝ) * N ≤ X ∧ η ≤ |Real.log ((M : ℝ) / (q * N))|
    · rw [ite_eq_left hc, ite_eq_left hc.1]
      set L := |Real.log ((M : ℝ) / (q * N))| with hL
      have hLpos : 0 < L := lt_of_lt_of_le hη0 hc.2
      by_cases hL4 : 1 / 4 ≤ L
      · have : 1 / (Real.sqrt ((M : ℝ) * N) * L) ≤ 4 * (1 / Real.sqrt ((M : ℝ) * N)) := by
          calc 1 / (Real.sqrt ((M : ℝ) * N) * L)
              = (1 / Real.sqrt ((M : ℝ) * N)) * (1 / L) := by rw [one_div_mul_one_div]
            _ ≤ (1 / Real.sqrt ((M : ℝ) * N)) * 4 :=
                mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hLpos]; linarith) (by positivity)
            _ = 4 * (1 / Real.sqrt ((M : ℝ) * N)) := mul_comm _ _
        linarith
      · replace hL4 := not_le.mp hL4
        obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near (x := L / η) (y := (2 : ℝ))
          (by rw [le_div_iff₀ hη0]; linarith [hc.2]) (by norm_num)
        have hi1' : η * 2 ^ i ≤ L := by rw [le_div_iff₀ hη0] at hi1; linarith
        have hi2' : L ≤ 2 * (η * 2 ^ i) := by
          rw [div_lt_iff₀ hη0, pow_succ] at hi2; linarith
        have hiI : i < I := by
          have h1 : η * 2 ^ i < η * 2 ^ I := hi1'.trans_lt (hL4.trans_le hI)
          have h2 : (2 : ℝ) ^ i < 2 ^ I := lt_of_mul_lt_mul_left h1 hη0.le
          exact (pow_lt_pow_iff_right₀ (by norm_num)).mp h2
        have hterm := Finset.single_le_sum (f := fun i => 1 / (η * 2 ^ i) *
          (if (M : ℝ) * N ≤ X ∧ L ≤ 2 * (η * 2 ^ i) then 1 / Real.sqrt ((M : ℝ) * N) else 0))
          (fun j _ => by positivity) (Finset.mem_range.mpr hiI)
        rw [ite_eq_left ⟨hc.1, hi2'⟩] at hterm
        have : 1 / (Real.sqrt ((M : ℝ) * N) * L) ≤
            1 / (η * 2 ^ i) * (1 / Real.sqrt ((M : ℝ) * N)) := by
          rw [one_div_mul_one_div, mul_comm (η * 2 ^ i)]
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_left hi1' hs.le
        have h4 : 0 ≤ 4 * (1 / Real.sqrt ((M : ℝ) * N)) := by positivity
        linarith
    · rw [ite_eq_right hc]
      positivity
  calc _ ≤ ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        (4 * (if (M : ℝ) * N ≤ X then 1 / Real.sqrt ((M : ℝ) * N) else 0) +
        ∑ i ∈ Finset.range I, 1 / (η * 2 ^ i) *
          (if (M : ℝ) * N ≤ X ∧ |Real.log ((M : ℝ) / (q * N))| ≤ 2 * (η * 2 ^ i) then
            1 / Real.sqrt ((M : ℝ) * N) else 0)) :=
        Finset.sum_le_sum (fun M hM => Finset.sum_le_sum (fun N hN => hpt M hM N hN))
    _ = 4 * ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
          (if (M : ℝ) * N ≤ X then 1 / Real.sqrt ((M : ℝ) * N) else 0) +
        ∑ i ∈ Finset.range I, 1 / (η * 2 ^ i) * ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
          (if (M : ℝ) * N ≤ X ∧ |Real.log ((M : ℝ) / (q * N))| ≤ 2 * (η * 2 ^ i) then
            1 / Real.sqrt ((M : ℝ) * N) else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact (Finset.sum_congr rfl fun M _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ 4 * (2 * Real.sqrt X * (1 + Real.log X)) +
        ∑ i ∈ Finset.range I, 1 / (η * 2 ^ i) *
          (32 * (η * 2 ^ i) * Real.sqrt X + 4 * (1 + Real.log X) / Real.sqrt q) := by
        gcongr with i hi
        · exact sum_inv_sqrt_mul_le K hX
        · exact far_block K hq hX (by positivity) (hIlt i (Finset.mem_range.mp hi)).le
    _ = 4 * (2 * Real.sqrt X * (1 + Real.log X)) + (I : ℝ) * (32 * Real.sqrt X) +
        4 * ((1 + Real.log X) / (Real.sqrt q * η)) * ∑ i ∈ Finset.range I, (1 / 2 : ℝ) ^ i := by
        have e : ∀ i ∈ Finset.range I, 1 / (η * 2 ^ i) *
            (32 * (η * 2 ^ i) * Real.sqrt X + 4 * (1 + Real.log X) / Real.sqrt q) =
            32 * Real.sqrt X + 4 * ((1 + Real.log X) / (Real.sqrt q * η)) * (1 / 2 : ℝ) ^ i := by
          intro i _
          rw [one_div_pow]
          field_simp
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ ≤ 4 * (2 * Real.sqrt X * (1 + Real.log X)) + (1 + 2 * Real.log (1 / η)) * (32 * Real.sqrt X) +
        4 * ((1 + Real.log X) / (Real.sqrt q * η)) * 2 := by
        have hr : 0 ≤ (1 + Real.log X) / (Real.sqrt q * η) := by
          have := Real.log_nonneg hX; positivity
        gcongr
        exact sum_geometric_two_le I
    _ ≤ 64 * (Real.sqrt X * (1 + Real.log X + Real.log (1 / η)) +
          (1 + Real.log X) / (Real.sqrt q * η)) := by
        have hr : 0 ≤ (1 + Real.log X) / (Real.sqrt q * η) := by
          have := Real.log_nonneg hX; positivity
        have h1 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
        have h2 : 0 ≤ Real.sqrt X * Real.log X := mul_nonneg h1 (Real.log_nonneg hX)
        have h3 : 0 ≤ Real.sqrt X * Real.log (1 / η) := mul_nonneg h1 hlogη
        nlinarith


open SumsIrrAux in
/-- `Σ_{MN ≤ X, ω(MN) ≤ n, |log(M/qN)| ≤ η} 1/√(MN) ≪ log X (1/(√q H₀) + η √X)` when no such
pair has `N ≤ H₀`. -/
theorem near_sum_le : ∃ C : ℝ, ∀ (n : ℕ) (q : ℝ), 1 ≤ q → ∀ X : ℝ, 1 ≤ X →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ H₀ : ℝ, 1 ≤ H₀ →
    (∀ M N : ℕ, 0 < M → 0 < N → numPrimeFactors (M * N) ≤ n → (N : ℝ) ≤ H₀ →
      η < |Real.log ((M : ℝ) / (q * N))|) → ∀ K : ℕ,
      ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        (if (M : ℝ) * N ≤ X ∧ numPrimeFactors (M * N) ≤ n ∧
            |Real.log ((M : ℝ) / (q * N))| ≤ η then 1 / Real.sqrt ((M : ℝ) * N) else 0) ≤
        C * (1 + Real.log X) * (1 / (Real.sqrt q * H₀) + η * Real.sqrt X) := by
  refine ⟨128, fun n q hq X hX η hη0 hη H₀ hH₀ hyp K => ?_⟩
  classical
  have hq0 : 0 < q := by linarith
  set S := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => (p.1 : ℝ) * p.2 ≤ X ∧
      numPrimeFactors (p.1 * p.2) ≤ n ∧ |Real.log ((p.1 : ℝ) / (q * p.2))| ≤ η) with hS
  set T := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2 ∧
        (p.1 : ℝ) * p.2 ≤ X ∧ |Real.log ((p.1 : ℝ) / (q * p.2))| ≤ η ∧ H₀ < p.2) with hT
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p =>
    (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))
  let g : ℕ × (ℕ × ℕ) → ℝ := fun y => 1 / (y.1 : ℝ) * (1 / Real.sqrt ((y.2.1 : ℝ) * y.2.2))
  have e1 : (∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        (if (M : ℝ) * N ≤ X ∧ numPrimeFactors (M * N) ≤ n ∧
            |Real.log ((M : ℝ) / (q * N))| ≤ η then 1 / Real.sqrt ((M : ℝ) * N) else 0)) =
      ∑ p ∈ S, 1 / Real.sqrt ((p.1 : ℝ) * p.2) := by
    rw [hS, Finset.sum_filter, Finset.sum_product]
  have hinj : Set.InjOn φ S := by
    intro p _ p' _ h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    apply Prod.ext
    · calc p.1 = p.1 / Nat.gcd p.1 p.2 * Nat.gcd p.1 p.2 :=
            (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        _ = p'.1 / Nat.gcd p'.1 p'.2 * Nat.gcd p'.1 p'.2 := by rw [h2, h1]
        _ = p'.1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    · calc p.2 = p.2 / Nat.gcd p.1 p.2 * Nat.gcd p.1 p.2 :=
            (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        _ = p'.2 / Nat.gcd p'.1 p'.2 * Nat.gcd p'.1 p'.2 := by rw [h3, h1]
        _ = p'.2 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hmem : ∀ p ∈ S, φ p ∈ Finset.Icc 1 ⌊X⌋₊ ×ˢ T ∧
      1 / Real.sqrt ((p.1 : ℝ) * p.2) = g (φ p) := by
    rintro ⟨M, N⟩ hp
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hM1, hMK⟩, ⟨hN1, hNK⟩⟩, hMN, hω, hlog⟩ := hp
    simp only at hMN hω hlog hM1 hMK hN1 hNK
    have hdpos : 0 < Nat.gcd M N := Nat.gcd_pos_of_pos_left _ (by omega)
    have hdM : Nat.gcd M N ∣ M := Nat.gcd_dvd_left M N
    have hdN : Nat.gcd M N ∣ N := Nat.gcd_dvd_right M N
    have hMeq : M = Nat.gcd M N * (M / Nat.gcd M N) := (Nat.mul_div_cancel' hdM).symm
    have hNeq : N = Nat.gcd M N * (N / Nat.gcd M N) := (Nat.mul_div_cancel' hdN).symm
    have hM'pos : 0 < M / Nat.gcd M N := Nat.div_pos (Nat.gcd_le_left N (by omega)) hdpos
    have hN'pos : 0 < N / Nat.gcd M N := Nat.div_pos (Nat.gcd_le_right M (by omega)) hdpos
    have hM'le : M / Nat.gcd M N ≤ M := Nat.div_le_self M _
    have hN'le : N / Nat.gcd M N ≤ N := Nat.div_le_self N _
    have hcop : Nat.Coprime (M / Nat.gcd M N) (N / Nat.gcd M N) :=
      Nat.coprime_div_gcd_div_gcd hdpos
    have hMr : (M : ℝ) = (Nat.gcd M N : ℝ) * ((M / Nat.gcd M N : ℕ) : ℝ) := by
      exact_mod_cast hMeq
    have hNr : (N : ℝ) = (Nat.gcd M N : ℝ) * ((N / Nat.gcd M N : ℕ) : ℝ) := by
      exact_mod_cast hNeq
    have hdr : (0 : ℝ) < (Nat.gcd M N : ℝ) := by exact_mod_cast hdpos
    have hM'r : (0 : ℝ) < ((M / Nat.gcd M N : ℕ) : ℝ) := by exact_mod_cast hM'pos
    have hN'r : (0 : ℝ) < ((N / Nat.gcd M N : ℕ) : ℝ) := by exact_mod_cast hN'pos
    have hratio : (M : ℝ) / (q * N) =
        ((M / Nat.gcd M N : ℕ) : ℝ) / (q * ((N / Nat.gcd M N : ℕ) : ℝ)) := by
      rw [hMr, hNr]; field_simp
    have hM'N' : ((M / Nat.gcd M N : ℕ) : ℝ) * ((N / Nat.gcd M N : ℕ) : ℝ) ≤ X := by
      have h1 : ((M / Nat.gcd M N : ℕ) : ℝ) ≤ M := by exact_mod_cast hM'le
      have h2 : ((N / Nat.gcd M N : ℕ) : ℝ) ≤ N := by exact_mod_cast hN'le
      have := mul_le_mul h1 h2 hN'r.le (by positivity)
      linarith
    have hω' : numPrimeFactors ((M / Nat.gcd M N) * (N / Nat.gcd M N)) ≤ n := by
      refine le_trans ?_ hω
      unfold numPrimeFactors
      apply Finset.card_le_card
      apply Nat.primeFactors_mono
      · exact mul_dvd_mul (Nat.div_dvd_of_dvd hdM) (Nat.div_dvd_of_dvd hdN)
      · exact (Nat.mul_pos (by omega) (by omega)).ne'
    have hH : H₀ < ((N / Nat.gcd M N : ℕ) : ℝ) := by
      by_contra hcon
      have := hyp _ _ hM'pos hN'pos hω' (not_lt.mp hcon)
      rw [← hratio] at this
      linarith
    refine ⟨?_, ?_⟩
    · show (Nat.gcd M N, (M / Nat.gcd M N, N / Nat.gcd M N)) ∈ Finset.Icc 1 ⌊X⌋₊ ×ˢ T
      rw [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨hdpos, Nat.le_floor ?_⟩, ?_⟩
      · have h1 : Nat.gcd M N ≤ M := Nat.gcd_le_left N (by omega)
        have h1r : ((Nat.gcd M N : ℕ) : ℝ) ≤ M := by exact_mod_cast h1
        have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        nlinarith
      · rw [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨⟨hM'pos, hM'le.trans hMK⟩, ⟨hN'pos, hN'le.trans hNK⟩⟩, hcop, hM'N',
          by rw [← hratio]; exact hlog, hH⟩
    · show 1 / Real.sqrt ((M : ℝ) * N) = 1 / (Nat.gcd M N : ℝ) *
        (1 / Real.sqrt (((M / Nat.gcd M N : ℕ) : ℝ) * ((N / Nat.gcd M N : ℕ) : ℝ)))
      rw [hMr, hNr, show (Nat.gcd M N : ℝ) * ((M / Nat.gcd M N : ℕ) : ℝ) *
          ((Nat.gcd M N : ℝ) * ((N / Nat.gcd M N : ℕ) : ℝ)) =
          (Nat.gcd M N : ℝ) ^ 2 * (((M / Nat.gcd M N : ℕ) : ℝ) * ((N / Nat.gcd M N : ℕ) : ℝ))
          by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hdr.le]
      field_simp
  have hsub : S.image φ ⊆ Finset.Icc 1 ⌊X⌋₊ ×ˢ T := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact (hmem p hp).1
  have hlX := Real.log_nonneg hX
  rw [e1]
  calc ∑ p ∈ S, 1 / Real.sqrt ((p.1 : ℝ) * p.2) = ∑ p ∈ S, g (φ p) :=
        Finset.sum_congr rfl (fun p hp => (hmem p hp).2)
    _ = ∑ y ∈ S.image φ, g y := (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ Finset.Icc 1 ⌊X⌋₊ ×ˢ T, g y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => by simp only [g]; positivity)
    _ = (∑ d ∈ Finset.Icc 1 ⌊X⌋₊, 1 / (d : ℝ)) *
          ∑ r ∈ T, 1 / Real.sqrt ((r.1 : ℝ) * r.2) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (1 + Real.log X) * (4 / (Real.sqrt q * H₀) + 128 * η * Real.sqrt X) :=
        mul_le_mul (sum_Icc_floor_inv_le hX) (near_coprime_le K hq hX hη0 hη hH₀)
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by linarith)
    _ ≤ 128 * (1 + Real.log X) * (1 / (Real.sqrt q * H₀) + η * Real.sqrt X) := by
        have h1 : 0 ≤ 1 / (Real.sqrt q * H₀) := by positivity
        have h2 : 0 ≤ η * Real.sqrt X := by positivity
        have h3 : 4 / (Real.sqrt q * H₀) + 128 * η * Real.sqrt X ≤
            128 * (1 / (Real.sqrt q * H₀) + η * Real.sqrt X) := by
          have : 4 / (Real.sqrt q * H₀) = 4 * (1 / (Real.sqrt q * H₀)) := by ring
          linarith
        calc _ ≤ (1 + Real.log X) * (128 * (1 / (Real.sqrt q * H₀) + η * Real.sqrt X)) :=
              mul_le_mul_of_nonneg_left h3 (by linarith)
          _ = _ := by ring

end TwistedCorrelations.Proof.Sec3
