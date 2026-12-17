/-
  Section 6 of the paper: Proposition 6.1 [PropC_F], from Proposition 5.2 and
  Corollary 3.6 [CorOmega>n] applied to `f_F` with `ν` variables.
-/
import LeanAI.TwistedCorrelations.Proof.MainTerm
import LeanAI.TwistedCorrelations.Proof.Sec6.CF

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace PropCF

/-- A product of `|s|` prime powers has at most `|s|` distinct prime factors. -/
theorem card_primeFactors_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, IsPrimePow (f i)) : (∏ i ∈ s, f i).primeFactors.card ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, IsPrimePow (f i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hfj : IsPrimePow (f j) := h j (Finset.mem_insert_self j s)
    have h0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i hi => (hs i hi).ne_zero
    rw [Finset.prod_insert hj, Nat.primeFactors_mul hfj.ne_zero h0, Finset.card_insert_of_notMem hj]
    calc ((f j).primeFactors ∪ (∏ i ∈ s, f i).primeFactors).card
        ≤ (f j).primeFactors.card + (∏ i ∈ s, f i).primeFactors.card := Finset.card_union_le _ _
      _ ≤ 1 + s.card := by
          rw [isPrimePow_iff_card_primeFactors_eq_one.1 hfj]
          exact Nat.add_le_add_left (ih hs) 1
      _ = s.card + 1 := Nat.add_comm _ _

/-- If `ν < ω(a) + ω(b)` the main term `MP` of Proposition 5.2 in `ν` variables vanishes:
`a = ∏_{i ∈ 𝒜} m_i` with all `Λ(m_i) ≠ 0` forces `|𝒜| ≥ ω(a)`, and likewise `|ℬ| ≥ ω(b)`. -/
theorem MP_eq_zero {ν : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin ν → ℝ) → ℂ)
    (h : ν < numPrimeFactors a + numPrimeFactors b) : MP T a b ψ = 0 := by
  unfold MP
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with hAB
  · refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨_, hmA, hmB⟩ := Finset.mem_filter.1 hm
    obtain ⟨i, hi, hΛ⟩ : ∃ i ∈ A ∪ B, vonMangoldt (m i) = 0 := by
      by_contra hcon
      push Not at hcon
      have hA := card_primeFactors_prod_le A m fun i hi =>
        vonMangoldt_ne_zero_iff.1 (hcon i (Finset.mem_union_left _ hi))
      have hB := card_primeFactors_prod_le B m fun i hi =>
        vonMangoldt_ne_zero_iff.1 (hcon i (Finset.mem_union_right _ hi))
      rw [hmA] at hA
      rw [hmB] at hB
      have hcard := Finset.card_union_of_disjoint hAB
      have hle := Finset.card_le_univ (A ∪ B)
      rw [Fintype.card_fin] at hle
      unfold numPrimeFactors at h
      omega
    rw [Finset.prod_eq_zero hi (by simp [hΛ]), zero_mul]
  · rfl

theorem errI_nonneg {T : ℝ} (hT : 1 ≤ T) (a b : ℕ) : 0 ≤ errI T a b := by
  unfold errI
  refine mul_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
    (Finset.prod_nonneg fun p hp => div_nonneg (Real.log_nonneg ?_) (Real.log_nonneg hT))
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- `∏_{p | ab} log p / log T ≥ (log 2 / log T)^n` when `ω(a) + ω(b) ≤ n` and `T ≥ 2`. -/
theorem errI_lower {T : ℝ} (hT : 2 ≤ T) {a b n : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hω : numPrimeFactors a + numPrimeFactors b ≤ n) :
    T / Real.sqrt ((a : ℝ) * b) * (Real.log 2 / Real.log T) ^ n ≤ errI T a b := by
  unfold errI
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hx0 : 0 ≤ Real.log 2 / Real.log T := div_nonneg (Real.log_nonneg (by norm_num)) hL.le
  have hx1 : Real.log 2 / Real.log T ≤ 1 :=
    (div_le_one hL).2 (Real.log_le_log (by norm_num) hT)
  have hcard : (a * b).primeFactors.card ≤ n := by
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    exact (Finset.card_union_le _ _).trans hω
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (Real.sqrt_nonneg _))
  calc (Real.log 2 / Real.log T) ^ n ≤ (Real.log 2 / Real.log T) ^ (a * b).primeFactors.card :=
        pow_le_pow_of_le_one hx0 hx1 hcard
    _ = ∏ _p ∈ (a * b).primeFactors, Real.log 2 / Real.log T := (Finset.prod_const _).symm
    _ ≤ ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
        refine Finset.prod_le_prod (fun _ _ => hx0) fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) hp2) hL.le

/-- The bound `T^{1-δ/3}/√(ab) (log T)^{ν+2}` of Corollary 3.6 [CorOmega>n] is `≪ errI`. -/
theorem absorb_errI {n ν : ℕ} {C T δ : ℝ} {a b : ℕ} (hT : 2 ≤ T) (ha : 0 < a) (hb : 0 < b)
    (hω : numPrimeFactors a + numPrimeFactors b ≤ n)
    (hlog : Real.log T ^ (ν + 2 + n) ≤ T ^ (δ / 3)) :
    C * (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (ν + 2))
      ≤ |C| / Real.log 2 ^ n * errI T a b := by
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hab : (0 : ℝ) < (a : ℝ) * b := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    have : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  have hs : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2 hab
  have key : T ^ (1 - δ / 3) * (Real.log T ^ (ν + 2) * Real.log T ^ n) ≤ T := by
    rw [← pow_add]
    calc T ^ (1 - δ / 3) * Real.log T ^ (ν + 2 + n) ≤ T ^ (1 - δ / 3) * T ^ (δ / 3) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hT0.le _)
      _ = T := by rw [← Real.rpow_add hT0]; norm_num
  calc C * (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (ν + 2))
      ≤ |C| * (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (ν + 2)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (T / Real.sqrt ((a : ℝ) * b) / Real.log T ^ n) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
        rw [div_div, le_div_iff₀ (by positivity)]
        calc T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (ν + 2) *
              (Real.sqrt ((a : ℝ) * b) * Real.log T ^ n)
            = T ^ (1 - δ / 3) * (Real.log T ^ (ν + 2) * Real.log T ^ n) := by
              field_simp
          _ ≤ T := key
    _ = |C| / Real.log 2 ^ n * (T / Real.sqrt ((a : ℝ) * b) * (Real.log 2 / Real.log T) ^ n) := by
        rw [div_pow]
        field_simp
    _ ≤ |C| / Real.log 2 ^ n * errI T a b :=
        mul_le_mul_of_nonneg_left (errI_lower hT ha hb hω) (by positivity)

/-- Proposition 6.1 for one set partition `F`. -/
theorem bound_F {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsTest φ) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {κ : ℝ} (hκ : 0 < κ)
    (F : Partn n) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ →
      K1 T ((a : ℝ) / b) φ σ → numPrimeFactors a + numPrimeFactors b ≤ n →
        ‖CF T ((a : ℝ) / b) φ g F - (N T : ℂ) * kOf g / Real.sqrt ((a : ℝ) * b) *
            MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ))‖ ≤ C * errI T a b := by
  have hν : 0 < F.parts.card := card_parts_pos hn F
  have hgF := areWeights_gF hg F
  obtain ⟨M, hM⟩ := tame_pushF hφ F
  obtain ⟨C₁, T₁, h₁⟩ := Prop4_2 hν hgF hδ hκ M
  obtain ⟨C₂, T₂, h₂⟩ := CorOmega_gt_n hν hgF hδ hκ M
  obtain ⟨T₃, h₃⟩ := log_pow_le_rpow (F.parts.card + 2 + n) (by positivity : 0 < δ / 3)
  refine ⟨|C₁| + |C₂| / Real.log 2 ^ n, max (max T₁ T₂) (max T₃ 2),
    fun T hT a b σ hR hK hω => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) (le_of_max_le_left hT)
  have hT2 : T₂ ≤ T := le_trans (le_max_right _ _) (le_of_max_le_left hT)
  have hT3 : T₃ ≤ T := le_trans (le_max_left _ _) (le_of_max_le_right hT)
  have hT4 : 2 ≤ T := le_trans (le_max_right _ _) (le_of_max_le_right hT)
  have ha : 0 < a := lt_of_lt_of_le hR.b_pos hR.b_le_a
  have hq : 0 < (a : ℝ) / b := div_pos_of_le hR.b_pos hR.b_le_a
  have herr := errI_nonneg (by linarith : 1 ≤ T) a b
  have hC₁ : 0 ≤ |C₁| := abs_nonneg _
  have hC₂ : 0 ≤ |C₂| / Real.log 2 ^ n := by positivity
  have hS : SuppIn σ (pushF F (phiShift T ((a : ℝ) / b) φ)) :=
    suppIn_pushF (suppIn_of_K1 hK) F
  rw [CF_eq_Cpsi hn hφ hg (by linarith) hq F]
  by_cases hων : numPrimeFactors a + numPrimeFactors b ≤ F.parts.card
  · have h := h₁ T hT1 _ (hM T _) a b σ hR hS hων
    rw [kOf_gF hg F] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ herr)
    linarith [le_abs_self C₁]
  · push Not at hων
    rw [MP_eq_zero T a b _ hων, mul_zero, sub_zero]
    calc _ ≤ C₂ * (T ^ (1 - δ / 3) / Real.sqrt ((a : ℝ) * b) *
          Real.log T ^ (F.parts.card + 2)) := h₂ T hT2 _ (hM T _) a b σ hR hS hων
      _ ≤ |C₂| / Real.log 2 ^ n * errI T a b := absorb_errI hT4 ha hR.b_pos hω (h₃ T hT3)
      _ ≤ (|C₁| + |C₂| / Real.log 2 ^ n) * errI T a b :=
          mul_le_mul_of_nonneg_right (by linarith) herr

end PropCF

open PropCF in
/-- **Proposition 6.1** [PropC_F]: the asymptotic formula for `C_F^{(q)}(f,T)`. -/
theorem PropC_F {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {φ : (Fin n → ℝ) → ℂ}
    (hφ : IsTest φ) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ →
      K1 T ((a : ℝ) / b) φ σ → numPrimeFactors a + numPrimeFactors b ≤ n → ∀ F : Partn n,
        ‖CF T ((a : ℝ) / b) φ g F - (N T : ℂ) * kOf g / Real.sqrt ((a : ℝ) * b) *
            MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ))‖ ≤ C * errI T a b := by
  choose C T₀ hC using fun F => bound_F hn hδ hφ hg hκ F
  refine ⟨∑ F, |C F|, max 1 (∑ F, |T₀ F|), fun T hT a b σ hR hK hω F => ?_⟩
  have herr := errI_nonneg (le_of_max_le_left hT) a b
  have hTF : T₀ F ≤ T := (le_abs_self _).trans
    ((Finset.single_le_sum (fun F _ => abs_nonneg (T₀ F)) (Finset.mem_univ F)).trans
      (le_of_max_le_right hT))
  calc _ ≤ C F * errI T a b := hC F T hTF a b σ hR hK hω
    _ ≤ |C F| * errI T a b := mul_le_mul_of_nonneg_right (le_abs_self _) herr
    _ ≤ (∑ F, |C F|) * errI T a b := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun F _ => abs_nonneg (C F)) (Finset.mem_univ F)) herr

end TwistedCorrelations.Proof
