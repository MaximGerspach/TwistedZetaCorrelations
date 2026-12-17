/-
  Corollary 1.3: the main term up to a relative error `≪ log(ab)/log T`, as in the proof of the
  corollary: the phases are removed (`Cor.fiberInt_shift_le` with `Cor.phi_bound`, `Cor.phi_sub`;
  `|t_P| = log m_P/log T ≤ log(ab)/log T` and `|L| ≤ log(ab)/log T`), and only the partitions with
  `ω(a)` blocks in `𝒜` and `ω(b)` blocks in `ℬ` remain (`Cor.sum_coef_eq_zero`, `Cor.sum_coef_eq`,
  `Cor.sum_norm_coef_le`).  By (K2) with `σ > 0`, `log(ab)/log T < 2`, so the support condition
  `σ + |L| < 2` of `Cor.phi_bound` holds and powers of `log a/log T` are bounded.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.PhiLin
import LeanAI.TwistedCorrelations.Proof.Cor.PhiBound
import LeanAI.TwistedCorrelations.Proof.Cor.Conv
import LeanAI.TwistedCorrelations.Proof.Cor.Shift

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor

namespace ApproxAux

open P52

/-- `0 ≤ log a/log T, log b/log T ≤ log(ab)/log T` and `|L| ≤ log(ab)/log T` for `1 ≤ b ≤ a`. -/
lemma log_bounds {T : ℝ} (hT : 1 < T) {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    0 ≤ Real.log a / Real.log T ∧
      Real.log a / Real.log T ≤ Real.log ((a : ℝ) * b) / Real.log T ∧
      0 ≤ Real.log b / Real.log T ∧
      Real.log b / Real.log T ≤ Real.log ((a : ℝ) * b) / Real.log T ∧
      |L T ((a : ℝ) / b)| ≤ Real.log ((a : ℝ) * b) / Real.log T := by
  have hlT : 0 < Real.log T := Real.log_pos hT
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hb.trans_le hba
  have ha0 : (a : ℝ) ≠ 0 := (zero_lt_one.trans_le ha1).ne'
  have hb0 : (b : ℝ) ≠ 0 := (zero_lt_one.trans_le hb1).ne'
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hab : Real.log ((a : ℝ) * b) = Real.log a + Real.log b := Real.log_mul ha0 hb0
  have hba' : Real.log b ≤ Real.log a :=
    Real.log_le_log (zero_lt_one.trans_le hb1) (by exact_mod_cast hba)
  have hL : L T ((a : ℝ) / b) = (Real.log a - Real.log b) / Real.log T := by
    rw [L, Real.log_div ha0 hb0]
  refine ⟨div_nonneg hla hlT.le, ?_, div_nonneg hlb hlT.le, ?_, ?_⟩
  · rw [hab]
    exact div_le_div_of_nonneg_right (by linarith) hlT.le
  · rw [hab]
    exact div_le_div_of_nonneg_right (by linarith) hlT.le
  · rw [hL, abs_of_nonneg (div_nonneg (by linarith) hlT.le), hab]
    exact div_le_div_of_nonneg_right (by linarith) hlT.le

/-- `0 ≤ log m/log T ≤ log k/log T` for a divisor `m` of `k ≥ 1`. -/
lemma log_divisor_bounds {T : ℝ} (hT : 1 < T) {k m : ℕ} (hk : 0 < k) (hm : m ∈ k.divisors) :
    0 ≤ Real.log m / Real.log T ∧ Real.log m / Real.log T ≤ Real.log k / Real.log T := by
  have hlT : 0 < Real.log T := Real.log_pos hT
  have hm0 : 0 < m := Nat.pos_of_mem_divisors hm
  have hmk : m ≤ k := Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hm)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  refine ⟨div_nonneg (Real.log_nonneg hm1) hlT.le, ?_⟩
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le hm1) (by exact_mod_cast hmk)) hlT.le

/-- The block sums are at most `log(ab)/log T` in absolute value. -/
lemma abs_tBlk_le {n : ℕ} {T : ℝ} (hT : 1 < T) {a b : ℕ} (hb : 0 < b) (hba : b ≤ a)
    {SA SB : Finset (Finset (Fin n))} {mA : SA → ℕ} {mB : SB → ℕ} (hmA : mA ∈ mSet a SA)
    (hmB : mB ∈ mSet b SB) (P : Finset (Fin n)) :
    |tBlk T SA SB mA mB P| ≤ Real.log ((a : ℝ) * b) / Real.log T := by
  obtain ⟨h1, h2, h3, h4, -⟩ := log_bounds hT hb hba
  simp only [mSet, Finset.mem_filter, Fintype.mem_piFinset] at hmA hmB
  unfold tBlk
  split_ifs with hA hB
  · obtain ⟨e1, e2⟩ := log_divisor_bounds hT (hb.trans_le hba) (hmA.1 ⟨P, hA⟩)
    rw [abs_neg, abs_of_nonneg e1]
    linarith
  · obtain ⟨e1, e2⟩ := log_divisor_bounds hT hb (hmB.1 ⟨P, hB⟩)
    rw [abs_of_nonneg e1]
    linarith
  · rw [abs_zero]
    linarith

lemma prod_log_div (T : ℝ) (a : ℕ) :
    ∏ p ∈ a.primeFactors, Real.log p / Real.log T =
      (∏ p ∈ a.primeFactors, Real.log p) / Real.log T ^ numPrimeFactors a := by
  rw [Finset.prod_div_distrib, Finset.prod_const]
  rfl

lemma prod_log_nonneg {T : ℝ} (hT : 1 < T) (a : ℕ) :
    0 ≤ ∏ p ∈ a.primeFactors, Real.log p / Real.log T :=
  Finset.prod_nonneg fun p hp => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
    (Real.log_pos hT).le

lemma primeWeight_eq (T : ℝ) {a b : ℕ} (hab : Nat.Coprime a b) :
    primeWeight T a b = (∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
      ∏ p ∈ b.primeFactors, Real.log p / Real.log T := by
  rw [primeWeight, Nat.Coprime.primeFactors_mul hab,
    Finset.prod_union hab.disjoint_primeFactors]

/-- `Cor.sum_coef_eq` with the weight `∏_{p | a} log p/log T`. -/
lemma sum_coef_eq' {n : ℕ} (T : ℝ) {a : ℕ} (ha : 0 < a) (S : Finset (Finset (Fin n)))
    (hS : S.card = numPrimeFactors a) :
    ∑ m ∈ mSet a S, coef T S m = (-1 : ℂ) ^ numPrimeFactors a *
      ((∏ p ∈ a.primeFactors, Real.log p / Real.log T : ℝ) : ℂ) *
      ((numPrimeFactors a).factorial : ℂ) := by
  rw [sum_coef_eq T ha S hS, prod_log_div]
  push_cast
  rw [div_pow]
  ring

/-- `Cor.sum_norm_coef_le` with `(|S|+1)! ≤ (n+1)!`. -/
lemma sum_norm_coef_le' {n : ℕ} {T : ℝ} (hT : 1 < T) {a : ℕ} (ha : 0 < a)
    (S : Finset (Finset (Fin n))) (hS : S.card ≤ n) :
    ∑ m ∈ mSet a S, ‖coef T S m‖ ≤
      ((n + 1).factorial : ℝ) * (∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
        (Real.log a / Real.log T) ^ (S.card - numPrimeFactors a) := by
  refine (sum_norm_coef_le hT ha S).trans ?_
  have hx : 0 ≤ Real.log a / Real.log T :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) (Real.log_pos hT).le
  have hfac : ((S.card + 1).factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (prod_log_nonneg hT a))
    (pow_nonneg hx _)

lemma pow_le_two_pow {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) {k n : ℕ} (hk : k ≤ n) :
    x ^ k ≤ 2 ^ n :=
  (pow_le_pow_left₀ hx0 hx2 k).trans (pow_le_pow_right₀ (by norm_num) hk)

lemma pow_le_mul_two_pow {x E : ℝ} (hx0 : 0 ≤ x) (hxE : x ≤ E) (hE : E < 2) {k n : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) : x ^ k ≤ E * 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ']
  exact mul_le_mul hxE (pow_le_two_pow hx0 (by linarith) (by omega)) (pow_nonneg hx0 _)
    (hx0.trans hxE)

/-- `x^i y^j ≤ 4^n E` if `0 ≤ x, y ≤ E < 2`, `i, j ≤ n` and `i + j ≥ 1`. -/
lemma pow_mul_pow_le {x y E : ℝ} (hx0 : 0 ≤ x) (hxE : x ≤ E) (hy0 : 0 ≤ y) (hyE : y ≤ E)
    (hE : E < 2) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : 1 ≤ i ∨ 1 ≤ j) :
    x ^ i * y ^ j ≤ 4 ^ n * E := by
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hE0 : 0 ≤ E := hx0.trans hxE
  rw [h4]
  rcases hij with h | h
  · calc x ^ i * y ^ j ≤ (E * 2 ^ n) * 2 ^ n :=
          mul_le_mul (pow_le_mul_two_pow hx0 hxE hE h hi)
            (pow_le_two_pow hy0 (by linarith) hj) (pow_nonneg hy0 _) (by positivity)
      _ = 2 ^ n * 2 ^ n * E := by ring
  · calc x ^ i * y ^ j ≤ 2 ^ n * (E * 2 ^ n) :=
          mul_le_mul (pow_le_two_pow hx0 (by linarith) hi)
            (pow_le_mul_two_pow hy0 hyE hE h hj) (pow_nonneg hy0 _) (by positivity)
      _ = 2 ^ n * 2 ^ n * E := by ring

/-- Removing the phases in a double sum `Σ_{m_A} Σ_{m_B} c_A c_B Φ₁(m_A, m_B)`. -/
lemma split_bound {α β : Type*} (MA : Finset α) (MB : Finset β) (cA : α → ℂ) (cB : β → ℂ)
    (Φ1 : α → β → ℂ) (Φ0 Y : ℂ) {D : ℝ}
    (hΔ : ∀ mA ∈ MA, ∀ mB ∈ MB, ‖Φ1 mA mB - Φ0‖ ≤ D) :
    ‖(∑ mA ∈ MA, ∑ mB ∈ MB, cA mA * cB mB * Φ1 mA mB) - Y‖ ≤
      (∑ mA ∈ MA, ‖cA mA‖) * (∑ mB ∈ MB, ‖cB mB‖) * D +
        ‖(∑ mA ∈ MA, cA mA) * (∑ mB ∈ MB, cB mB) * Φ0 - Y‖ := by
  have hexp : (∑ mA ∈ MA, cA mA) * (∑ mB ∈ MB, cB mB) * Φ0 =
      ∑ mA ∈ MA, ∑ mB ∈ MB, cA mA * cB mB * Φ0 := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun mA _ => ?_
    rw [Finset.sum_mul]
  have hX : (∑ mA ∈ MA, ∑ mB ∈ MB, cA mA * cB mB * Φ1 mA mB) =
      (∑ mA ∈ MA, ∑ mB ∈ MB, cA mA * cB mB * (Φ1 mA mB - Φ0)) +
        (∑ mA ∈ MA, cA mA) * (∑ mB ∈ MB, cB mB) * Φ0 := by
    rw [hexp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mA _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun mB _ => ?_
    ring
  rw [hX, add_sub_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun mA _ => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun mB hmB => ?_
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hΔ mA ‹_› mB hmB) (by positivity)

/-- `κ D₀` as a sum over all pairs of partitions, with the condition on the numbers of blocks
inside. -/
lemma D0_mul {n : ℕ} (s t : ℕ) (φ : (Fin n → ℝ) → ℂ) (κ : ℂ) :
    κ * D0 s t φ = ∑ c ∈ Finset.range (n + 1), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
        ∑ FA : Finpartition A, ∑ FB : Finpartition B, (muPart FA : ℂ) * (muPart FB : ℂ) *
          (if FA.parts.card = s ∧ FB.parts.card = t then
            κ * Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) h.2) else 0)
      else 0 := by
  unfold D0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c
  · rw [dite_eq_left h, dite_eq_left h, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun FA _ => ?_
    by_cases hA : FA.parts.card = s
    · rw [ite_eq_left hA, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun FB _ => ?_
      by_cases hB : FB.parts.card = t
      · rw [ite_eq_left hB, ite_eq_left ⟨hA, hB⟩]
        ring
      · rw [ite_eq_right hB, ite_eq_right fun h' => hB h'.2]
        ring
    · rw [ite_eq_right hA, mul_zero]
      symm
      refine Finset.sum_eq_zero fun FB _ => ?_
      rw [ite_eq_right fun h' => hA h'.1, mul_zero]
  · rw [dite_eq_right h, dite_eq_right h, mul_zero]

/-- The estimate for one pair of partitions `(F_𝒜, F_ℬ)`. -/
lemma core {n c : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) {Ks Kb Kp : ℝ} (hKs0 : 0 ≤ Ks)
    (hKs : ∀ (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (T q : ℝ),
      |L T q| ≤ 2 → ∀ w : Fin n → ℝ,
        ‖fiberInt S t (phiShift T q φ) w - fiberInt S (fun _ => 0) φ w‖ ≤
          Ks * (∑ P ∈ S, |t P| + |L T q|))
    (hKb0 : 0 ≤ Kb)
    (hKb : ∀ (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ),
      ‖fiberInt S t φ w‖ ≤ Kb)
    (hKp0 : 0 ≤ Kp)
    (hKp : ∀ χ : (Fin c → ℝ) → ℂ, IsTest χ → ∀ σ : ℝ, σ < 2 → SuppIn σ χ →
      ∀ M : ℝ, (∀ v, ‖χ v‖ ≤ M) → ‖Phi c χ‖ ≤ Kp * M)
    {T : ℝ} {a b : ℕ} {σ E x y Pa Pb : ℝ}
    (hE2 : E < 2) (hx0 : 0 ≤ x) (hxE : x ≤ E) (hy0 : 0 ≤ y) (hyE : y ≤ E)
    (hPa : 0 ≤ Pa) (hPb : 0 ≤ Pb) (hLE : |L T ((a : ℝ) / b)| ≤ E) (hσE : σ + E < 2)
    (hs1 : SuppIn σ (phiShift T ((a : ℝ) / b) φ)) (hs0 : SuppIn (σ + |L T ((a : ℝ) / b)|) φ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (hc : ((A ∪ B)ᶜ).card = c)
    (FA : Finpartition A) (FB : Finpartition B)
    (htE : ∀ mA ∈ mSet a FA.parts, ∀ mB ∈ mSet b FB.parts, ∀ P,
      |tBlk T FA.parts FB.parts mA mB P| ≤ E)
    (hzA : FA.parts.card < numPrimeFactors a → ∑ m ∈ mSet a FA.parts, coef T FA.parts m = 0)
    (hzB : FB.parts.card < numPrimeFactors b → ∑ m ∈ mSet b FB.parts, coef T FB.parts m = 0)
    (heA : FA.parts.card = numPrimeFactors a → ∑ m ∈ mSet a FA.parts, coef T FA.parts m =
      (-1 : ℂ) ^ numPrimeFactors a * (Pa : ℂ) * ((numPrimeFactors a).factorial : ℂ))
    (heB : FB.parts.card = numPrimeFactors b → ∑ m ∈ mSet b FB.parts, coef T FB.parts m =
      (-1 : ℂ) ^ numPrimeFactors b * (Pb : ℂ) * ((numPrimeFactors b).factorial : ℂ))
    (hnA : ∑ m ∈ mSet a FA.parts, ‖coef T FA.parts m‖ ≤
      ((n + 1).factorial : ℝ) * Pa * x ^ (FA.parts.card - numPrimeFactors a))
    (hnB : ∑ m ∈ mSet b FB.parts, ‖coef T FB.parts m‖ ≤
      ((n + 1).factorial : ℝ) * Pb * y ^ (FB.parts.card - numPrimeFactors b)) :
    ‖(∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
        coef T FA.parts mA * coef T FB.parts mB *
          Phi c (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
            (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) hc)) -
      (if FA.parts.card = numPrimeFactors a ∧ FB.parts.card = numPrimeFactors b then
        (-1 : ℂ) ^ (numPrimeFactors a + numPrimeFactors b) * ((Pa * Pb : ℝ) : ℂ) *
          (((numPrimeFactors a).factorial : ℂ) * ((numPrimeFactors b).factorial : ℂ)) *
          Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc)
      else 0)‖ ≤
    ((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * Kp * (Ks * (2 * n + 1) + Kb) * (Pa * Pb * E) := by
  have hE0 : 0 ≤ E := hx0.trans hxE
  have hL2 : |L T ((a : ℝ) / b)| ≤ 2 := by linarith
  have hσL : σ + |L T ((a : ℝ) / b)| < 2 := by linarith
  have hkA : FA.parts.card ≤ n :=
    FA.card_parts_le_card.trans (by simpa using A.card_le_univ)
  have hkB : FB.parts.card ≤ n :=
    FB.card_parts_le_card.trans (by simpa using B.card_le_univ)
  have hF0 : (0 : ℝ) ≤ ((n + 1).factorial : ℝ) := by positivity
  -- the function without phases
  have hχ0 : IsTest (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc) :=
    isTest_fiberInt hAB FA FB _ hφ hc
  have hsχ0 : SuppIn (σ + |L T ((a : ℝ) / b)|)
      (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc) :=
    suppIn_fiberInt hAB FA FB _ hs0 hc
  have hΦ0 : ‖Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc)‖ ≤ Kp * Kb :=
    hKp _ hχ0 _ hσL hsχ0 Kb fun v => hKb _ _ _
  -- removing the phases
  have hcardS : ((FA.parts ∪ FB.parts).card : ℝ) ≤ 2 * n := by
    have := Finset.card_union_le FA.parts FB.parts
    have h' : (FA.parts ∪ FB.parts).card ≤ 2 * n := by omega
    exact_mod_cast h'
  have hΔ : ∀ mA ∈ mSet a FA.parts, ∀ mB ∈ mSet b FB.parts,
      ‖Phi c (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
          (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) hc) -
        Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc)‖ ≤
      Kp * (Ks * ((2 * n + 1) * E)) := by
    intro mA hmA mB hmB
    have hχ1 : IsTest (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
        (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) hc) :=
      isTest_fiberInt hAB FA FB _ (isTest_phiShift hφ T _) hc
    have hsχ1 : SuppIn σ (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
        (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) hc) :=
      suppIn_fiberInt hAB FA FB _ hs1 hc
    rw [← phi_sub hχ1 hχ0]
    refine hKp _ ⟨hχ1.1.sub hχ0.1, hχ1.2.sub hχ0.2⟩ _ hσL ?_ _ ?_
    · intro v hv
      by_cases h1 : chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
          (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) hc v = 0
      · refine hsχ0 v fun h0 => hv ?_
        simp only [h1, h0, sub_zero]
      · exact (hsχ1 v h1).trans (by linarith [abs_nonneg (L T ((a : ℝ) / b))])
    · intro v
      refine (hKs (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) T ((a : ℝ) / b) hL2
        (embedC ((A ∪ B)ᶜ) hc v)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hKs0
      have hsum : ∑ P ∈ FA.parts ∪ FB.parts, |tBlk T FA.parts FB.parts mA mB P| ≤
          (FA.parts ∪ FB.parts).card * E := by
        have := Finset.sum_le_card_nsmul (FA.parts ∪ FB.parts) _ E
          fun P _ => htE mA hmA mB hmB P
        rwa [nsmul_eq_mul] at this
      have := mul_le_mul_of_nonneg_right hcardS hE0
      linarith
  refine (split_bound (mSet a FA.parts) (mSet b FB.parts) (coef T FA.parts) (coef T FB.parts)
    (fun mA mB => Phi c (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
      (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) hc))
    (Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc)) _ hΔ).trans ?_
  -- the bounds for the sums of coefficients
  have hnA' : ∑ m ∈ mSet a FA.parts, ‖coef T FA.parts m‖ ≤ ((n + 1).factorial : ℝ) * Pa * 2 ^ n :=
    hnA.trans (mul_le_mul_of_nonneg_left (pow_le_two_pow hx0 (by linarith) (by omega))
      (mul_nonneg hF0 hPa))
  have hnB' : ∑ m ∈ mSet b FB.parts, ‖coef T FB.parts m‖ ≤ ((n + 1).factorial : ℝ) * Pb * 2 ^ n :=
    hnB.trans (mul_le_mul_of_nonneg_left (pow_le_two_pow hy0 (by linarith) (by omega))
      (mul_nonneg hF0 hPb))
  have h1 : (∑ m ∈ mSet a FA.parts, ‖coef T FA.parts m‖) *
      (∑ m ∈ mSet b FB.parts, ‖coef T FB.parts m‖) * (Kp * (Ks * ((2 * n + 1) * E))) ≤
      (((n + 1).factorial : ℝ) * Pa * 2 ^ n) * (((n + 1).factorial : ℝ) * Pb * 2 ^ n) *
        (Kp * (Ks * ((2 * n + 1) * E))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul hnA' hnB'
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (by positivity)
  have hR : 0 ≤ ((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * (Pa * Pb * E) * (Kp * Kb) :=
    mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hPa hPb) hE0))
      (mul_nonneg hKp0 hKb0)
  have h2 : ‖(∑ m ∈ mSet a FA.parts, coef T FA.parts m) *
        (∑ m ∈ mSet b FB.parts, coef T FB.parts m) *
        Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc) -
      (if FA.parts.card = numPrimeFactors a ∧ FB.parts.card = numPrimeFactors b then
        (-1 : ℂ) ^ (numPrimeFactors a + numPrimeFactors b) * ((Pa * Pb : ℝ) : ℂ) *
          (((numPrimeFactors a).factorial : ℂ) * ((numPrimeFactors b).factorial : ℂ)) *
          Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) hc)
      else 0)‖ ≤ ((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * (Pa * Pb * E) * (Kp * Kb) := by
    by_cases hA : FA.parts.card < numPrimeFactors a
    · rw [hzA hA, ite_eq_right (fun h => by omega), zero_mul, zero_mul, sub_zero, norm_zero]
      exact hR
    by_cases hB : FB.parts.card < numPrimeFactors b
    · rw [hzB hB, ite_eq_right (fun h => by omega), mul_zero, zero_mul, sub_zero, norm_zero]
      exact hR
    by_cases hAB' : FA.parts.card = numPrimeFactors a ∧ FB.parts.card = numPrimeFactors b
    · rw [ite_eq_left hAB', heA hAB'.1, heB hAB'.2]
      have hz : ∀ z : ℂ, z = 0 → ‖z‖ ≤ ((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * (Pa * Pb * E) *
          (Kp * Kb) := fun z hz => by rw [hz, norm_zero]; exact hR
      refine hz _ ?_
      push_cast
      ring
    · rw [ite_eq_right hAB', sub_zero, norm_mul, norm_mul]
      have hi : 1 ≤ FA.parts.card - numPrimeFactors a ∨ 1 ≤ FB.parts.card - numPrimeFactors b := by
        omega
      have hpow := pow_mul_pow_le hx0 hxE hy0 hyE hE2
        (show FA.parts.card - numPrimeFactors a ≤ n by omega)
        (show FB.parts.card - numPrimeFactors b ≤ n by omega) hi
      have hsA := (norm_sum_le _ _).trans hnA
      have hsB := (norm_sum_le _ _).trans hnB
      have hA0 : 0 ≤ ((n + 1).factorial : ℝ) * Pa * x ^ (FA.parts.card - numPrimeFactors a) :=
        mul_nonneg (mul_nonneg hF0 hPa) (pow_nonneg hx0 _)
      have hB0 : 0 ≤ ((n + 1).factorial : ℝ) * Pb * y ^ (FB.parts.card - numPrimeFactors b) :=
        mul_nonneg (mul_nonneg hF0 hPb) (pow_nonneg hy0 _)
      calc _ ≤ (((n + 1).factorial : ℝ) * Pa * x ^ (FA.parts.card - numPrimeFactors a)) *
            (((n + 1).factorial : ℝ) * Pb * y ^ (FB.parts.card - numPrimeFactors b)) *
            (Kp * Kb) :=
          mul_le_mul (mul_le_mul hsA hsB (norm_nonneg _) hA0) hΦ0 (norm_nonneg _)
            (mul_nonneg hA0 hB0)
        _ = (((n + 1).factorial : ℝ) ^ 2 * Pa * Pb * (Kp * Kb)) *
            (x ^ (FA.parts.card - numPrimeFactors a) *
              y ^ (FB.parts.card - numPrimeFactors b)) := by ring
        _ ≤ (((n + 1).factorial : ℝ) ^ 2 * Pa * Pb * (Kp * Kb)) * (4 ^ n * E) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hPa) hPb)
              (mul_nonneg hKp0 hKb0))
        _ = _ := by ring
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  calc _ ≤ (((n + 1).factorial : ℝ) * Pa * 2 ^ n) * (((n + 1).factorial : ℝ) * Pb * 2 ^ n) *
        (Kp * (Ks * ((2 * n + 1) * E))) +
        ((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * (Pa * Pb * E) * (Kp * Kb) := add_le_add h1 h2
    _ = _ := by rw [h4]; ring

end ApproxAux

open P52 ApproxAux

theorem approx13 {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ K : ℝ, ∀ T : ℝ, 1 < T → ∀ a b : ℕ, 0 < b → b ≤ a → Nat.Coprime a b →
      ∀ σ : ℝ, 0 < σ → K1 T ((a : ℝ) / b) φ σ → K2 T a b δ σ →
        ‖Dsum T a b φ - (-1 : ℂ) ^ (numPrimeFactors a + numPrimeFactors b) *
            (primeWeight T a b : ℂ) *
            (((numPrimeFactors a).factorial : ℂ) * ((numPrimeFactors b).factorial : ℂ)) *
            D0 (numPrimeFactors a) (numPrimeFactors b) φ‖ ≤
          K * (primeWeight T a b * (Real.log ((a : ℝ) * b) / Real.log T)) := by
  obtain ⟨Ks, hKs0, hKs⟩ := fiberInt_shift_le hφ
  obtain ⟨Kb, hKb0, hKb⟩ := fiberInt_bound hφ
  choose Kp hKp0 hKp using phi_bound
  refine ⟨∑ c ∈ Finset.range (n + 1), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      ∑ FA : Finpartition A, ∑ FB : Finpartition B,
        ‖(muPart FA : ℂ)‖ * ‖(muPart FB : ℂ)‖ *
          (((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * Kp c * (Ks * (2 * n + 1) + Kb)), ?_⟩
  intro T hT a b hb hba hab σ hσ hK1 hK2
  have ha : 0 < a := hb.trans_le hba
  obtain ⟨hx0, hxE, hy0, hyE, hLE⟩ := log_bounds hT hb hba
  have hσE : σ + Real.log ((a : ℝ) * b) / Real.log T < 2 := by
    unfold K2 at hK2
    linarith
  have hE2 : Real.log ((a : ℝ) * b) / Real.log T < 2 := by linarith
  have hs1 := suppIn_of_K1 hK1
  have hs0 := suppIn_of_phiShift hn hs1
  rw [primeWeight_eq T hab, D0_mul]
  unfold Dsum
  calc _ ≤ ∑ c ∈ Finset.range (n + 1), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        ∑ FA : Finpartition A, ∑ FB : Finpartition B,
          ‖(muPart FA : ℂ)‖ * ‖(muPart FB : ℂ)‖ *
            (((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * Kp c * (Ks * (2 * n + 1) + Kb) *
              ((∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
                (∏ p ∈ b.primeFactors, Real.log p / Real.log T) *
                (Real.log ((a : ℝ) * b) / Real.log T))) := by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun B _ => ?_)
        by_cases h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c
        · rw [dite_eq_left h, dite_eq_left h, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun FA _ => ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun FB _ => ?_)
          rw [← mul_sub, norm_mul, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact core hφ hKs0 hKs hKb0 hKb (hKp0 c) (hKp c) hE2 hx0 hxE hy0 hyE
            (prod_log_nonneg hT a) (prod_log_nonneg hT b) hLE hσE hs1 hs0 h.1 h.2 FA FB
            (fun mA hmA mB hmB P => abs_tBlk_le hT hb hba hmA hmB P)
            (fun hk => sum_coef_eq_zero T ha FA.parts hk)
            (fun hk => sum_coef_eq_zero T hb FB.parts hk)
            (fun hk => sum_coef_eq' T ha FA.parts hk)
            (fun hk => sum_coef_eq' T hb FB.parts hk)
            (sum_norm_coef_le' hT ha FA.parts
              (FA.card_parts_le_card.trans (by simpa using A.card_le_univ)))
            (sum_norm_coef_le' hT hb FB.parts
              (FB.card_parts_le_card.trans (by simpa using B.card_le_univ)))
        · rw [dite_eq_right h, dite_eq_right h, sub_zero, norm_zero]
          have hW : 0 ≤ ((n + 1).factorial : ℝ) ^ 2 * 4 ^ n * Kp c * (Ks * (2 * n + 1) + Kb) *
              ((∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
                (∏ p ∈ b.primeFactors, Real.log p / Real.log T) *
                (Real.log ((a : ℝ) * b) / Real.log T)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hKp0 c)) (by positivity))
              (mul_nonneg (mul_nonneg (prod_log_nonneg hT a) (prod_log_nonneg hT b))
                (hx0.trans hxE))
          exact Finset.sum_nonneg fun FA _ => Finset.sum_nonneg fun FB _ =>
            mul_nonneg (by positivity) hW
    _ = _ := by simp only [Finset.sum_mul, mul_assoc]

end TwistedCorrelations.Proof.Cor
