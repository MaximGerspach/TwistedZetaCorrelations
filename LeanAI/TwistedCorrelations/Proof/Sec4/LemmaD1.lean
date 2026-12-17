/-
  Section 4 of the paper: Proposition 4.2 [LemmaD1].

  Proof, following the paper.  By [Prop3.1++],
  `C = N(T) Σ_𝒮 D(T; 𝒮, φ)(k(𝐡) + ε_𝒮) + O(T^{1-δ/4}/√(ab))`; keep the same `ε_𝒮`.  By
  `Sec4.Dterm_split`, `D = M/√(ab) + (log T)^{-|𝒮±|} · (±) Σ_{non-main} wt ψ(X)`.  The non-main
  sum, with `|ψ| ≤ M` and `MN ≤ T^σ ≤ T³` where `ψ(X_𝒮(m)) ≠ 0`, is bounded by
  `Sec4.nonmain_reindex` and `Sec4.nonmain_le` (with `ι = 𝒮₊`, `κ = 𝒮₋`, `K = 3`; `ab ≤ κT^σ ≤ T³`
  for large `T`) by `≪ (log T)^{|𝒮±| - 1}/√(ab) · ∏_{p | ab} log p/log T`.  So
  `N(T) |D - M/√(ab)| |k + ε| ≪ T/√(ab) · ∏_{p | ab} log p/log T = errI`.  Finally, since
  `ω(ab) = ω(a) + ω(b) ≤ n`, `∏_{p | ab} log p/log T ≥ (log 2/log T)^n`, so
  `T^{1-δ/4}/√(ab) ≪ errI` for large `T`.
-/
import LeanAI.TwistedCorrelations.Proof.Diagonal
import LeanAI.TwistedCorrelations.Proof.Sec4.DSplit
import LeanAI.TwistedCorrelations.Proof.Sec4.NonMain

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec4.LemmaD1Aux

open Sec3.Prop37Aux

/-- `ψ(X_𝒮(m)) ≠ 0` and `wt_𝒮(m) ≠ 0` give `MN ≤ T^σ`. -/
theorem MN_le_rpow {n : ℕ} {T σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ)
    {S : Fin n → Kind} {m : Fin n → ℕ} (hw : wt S m ≠ 0) (hψ : ψ (X T S m) ≠ 0) :
    ((Mp S m * Nm S m : ℕ) : ℝ) ≤ T ^ σ := by
  have hT0 : 0 < T := by linarith
  have hl : 0 < Real.log T := Real.log_pos hT
  have hpos : ∀ j, S j ≠ Kind.zero → (0 : ℝ) < m j := fun j hj => by
    exact_mod_cast wt_ne_zero_pos hw j hj
  have hP : ∀ k : Kind, k ≠ Kind.zero →
      (0 : ℝ) < ∏ j ∈ Finset.univ.filter (fun j => S j = k), (m j : ℝ) := by
    intro k hk
    refine Finset.prod_pos fun j hj => hpos j ?_
    rw [(Finset.mem_filter.1 hj).2]; exact hk
  have hMN : (0 : ℝ) < ((Mp S m * Nm S m : ℕ) : ℝ) := by
    simp only [Mp, Nm, Nat.cast_mul, Nat.cast_prod]
    exact mul_pos (hP _ (by decide)) (hP _ (by decide))
  have hsum : Real.log ((Mp S m * Nm S m : ℕ) : ℝ) = Real.log T * ∑ j, |X T S m j| := by
    simp only [Mp, Nm, Nat.cast_mul, Nat.cast_prod]
    rw [Real.log_mul (hP _ (by decide)).ne' (hP _ (by decide)).ne',
      Real.log_prod (fun j hj => (hpos j (by rw [(Finset.mem_filter.1 hj).2]; decide)).ne'),
      Real.log_prod (fun j hj => (hpos j (by rw [(Finset.mem_filter.1 hj).2]; decide)).ne'),
      Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : S j = Kind.zero
    · simp [X, X1, hz]
    have hm := Real.log_nonneg (by exact_mod_cast (wt_ne_zero_pos hw j hz : 0 < m j) :
      (1 : ℝ) ≤ m j)
    cases hS : S j with
    | plus => simp [X, X1, hS, abs_div, abs_of_nonneg hm, abs_of_pos hl]; field_simp
    | minus => simp [X, X1, hS, abs_div, abs_of_nonneg hm, abs_of_pos hl]; field_simp
    | zero => exact absurd hS hz
  rw [Real.le_rpow_iff_log_le hMN hT0, hsum, mul_comm]
  exact mul_le_mul_of_nonneg_right (hs _ hψ) hl.le

/-- `|𝒮±| = |𝒮₊| + |𝒮₋|`. -/
theorem numS_eq {n : ℕ} (S : Fin n → Kind) :
    numS S = Fintype.card {j // S j = Kind.plus} + Fintype.card {j // S j = Kind.minus} := by
  rw [Fintype.card_subtype, Fintype.card_subtype, numS, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases S j <;> simp

/-- With `𝒮± = ∅` every configuration is main. -/
theorem mainS_of_numS_zero {n : ℕ} {S : Fin n → Kind} (h : numS S = 0) (a b : ℕ)
    (m : Fin n → ℕ) : MainS a b S m := by
  have hall : ∀ j, S j = Kind.zero := by
    intro j
    by_contra hj
    have : j ∈ Finset.univ.filter fun j => S j ≠ Kind.zero := by simp [hj]
    rw [numS, Finset.card_eq_zero] at h
    rw [h] at this
    simp at this
  have e1 : IsEmpty {j // S j = Kind.plus} := ⟨fun ⟨j, hj⟩ => by rw [hall j] at hj; cases hj⟩
  have e2 : IsEmpty {j // S j = Kind.minus} := ⟨fun ⟨j, hj⟩ => by rw [hall j] at hj; cases hj⟩
  refine ⟨?_, fun i => (e1.false i).elim, fun j => (e2.false j).elim⟩
  simp [Finset.univ_eq_empty]

/-- `(log 2/log T)^n ≤ ∏_{p | ab} log p/log T` when `ω(a) + ω(b) ≤ n`. -/
theorem prod_ge {n : ℕ} {T : ℝ} (hT : 2 ≤ T) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hω : numPrimeFactors a + numPrimeFactors b ≤ n) :
    (Real.log 2 / Real.log T) ^ n ≤
      ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hlT : 0 < Real.log T := hl2.trans_le hl
  have hc0 : 0 ≤ Real.log 2 / Real.log T := by positivity
  have hc1 : Real.log 2 / Real.log T ≤ 1 := (div_le_one hlT).2 hl
  have hcard : (a * b).primeFactors.card ≤ n := by
    rw [Nat.primeFactors_mul ha.ne' hb.ne']
    exact (Finset.card_union_le _ _).trans hω
  calc (Real.log 2 / Real.log T) ^ n
      ≤ (Real.log 2 / Real.log T) ^ (a * b).primeFactors.card :=
        pow_le_pow_of_le_one hc0 hc1 hcard
    _ = ∏ p ∈ (a * b).primeFactors, Real.log 2 / Real.log T := by
        rw [Finset.prod_const]
    _ ≤ ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
        refine Finset.prod_le_prod (fun _ _ => hc0) fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        gcongr


/-- The non-main part of `D`, bounded by `M` times the sum of `Sec4.nonmain_reindex`. -/
theorem nonmain_tsum_le {n : ℕ} {T σ M : ℝ} (hT : 1 < T) (hσ : σ ≤ 3)
    {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ) (hM : ∀ ξ, ‖ψ ξ‖ ≤ M) (a b : ℕ)
    (S : Fin n → Kind) : ∃ B : ℕ,
    ‖∑' m : Fin n → ℕ, if b * Mp S m = a * Nm S m ∧ ¬ MainS a b S m then
        wt S m * ψ (X T S m) else 0‖ ≤
      M * ∑ x ∈ Fintype.piFinset (fun _ : {j // S j = Kind.plus} => Finset.Icc 1 B),
        ∑ y ∈ Fintype.piFinset (fun _ : {j // S j = Kind.minus} => Finset.Icc 1 B),
          (if b * ∏ i, x i = a * ∏ j, y j ∧ (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ T ^ (3 : ℝ) ∧
              ¬ MainCfg a b x y then
            (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
              Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
          else 0) := by
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  refine ⟨Expand2.bound T σ 0 + 1, ?_⟩
  have hts : (∑' m : Fin n → ℕ, if b * Mp S m = a * Nm S m ∧ ¬ MainS a b S m then
        wt S m * ψ (X T S m) else 0) =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin n => Finset.range (Expand2.bound T σ 0 + 1 + 1)),
        if b * Mp S m = a * Nm S m ∧ ¬ MainS a b S m then wt S m * ψ (X T S m) else 0 :=
    tsum_eq_sum fun m hm => by
      split_ifs
      · exact wt_mul_psi_eq_zero le_rfl hT hs S hm
      · rfl
  rw [hts]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Sec4.nonmain_reindex a b S (T ^ (3 : ℝ)) _) hM0)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  by_cases hc : b * Mp S m = a * Nm S m ∧ ¬ MainS a b S m
  · by_cases h0 : wt S m * ψ (X T S m) = 0
    · simp only [hc, not_false_eq_true, and_self, ↓reduceIte, h0, norm_zero]
      refine mul_nonneg hM0 ?_
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl
    · have hw := left_ne_zero_of_mul h0
      have hψ := right_ne_zero_of_mul h0
      have hMN := (MN_le_rpow hT hs hw hψ).trans (Real.rpow_le_rpow_of_exponent_le hT.le hσ)
      have hc' : b * Mp S m = a * Nm S m ∧ ((Mp S m * Nm S m : ℕ) : ℝ) ≤ T ^ (3 : ℝ) ∧
          ¬ MainS a b S m := ⟨hc.1, hMN, hc.2⟩
      simp only [hc, hc', not_false_eq_true, and_self, ↓reduceIte]
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg (wt S m))
  · have hc' : ¬ (b * Mp S m = a * Nm S m ∧ ((Mp S m * Nm S m : ℕ) : ℝ) ≤ T ^ (3 : ℝ) ∧
          ¬ MainS a b S m) := fun h => hc ⟨h.1, h.2.2⟩
    simp only [hc, hc', ↓reduceIte, norm_zero, mul_zero, le_refl]


/-- `|D(T; 𝒮, φ) - M(T; 𝒮, φ)/√(ab)| ≤ M K₀/(log T √(ab)) ∏_{p | ab} log p/log T`, given the
bound `K₀ (log T)^{|𝒮±| - 1}/√(ab) ∏_{p | ab} log p/log T` for the non-main sum. -/
theorem D_sub_M_le {n : ℕ} {T σ M K₀ : ℝ} (hT : 1 < T) (hσ : σ ≤ 3) (hK₀ : 0 ≤ K₀)
    {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ) (hM : ∀ ξ, ‖ψ ξ‖ ≤ M) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : Nat.Coprime a b) (S : Fin n → Kind)
    (hNM : ∀ B : ℕ,
      ∑ x ∈ Fintype.piFinset (fun _ : {j // S j = Kind.plus} => Finset.Icc 1 B),
        ∑ y ∈ Fintype.piFinset (fun _ : {j // S j = Kind.minus} => Finset.Icc 1 B),
          (if b * ∏ i, x i = a * ∏ j, y j ∧ (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ T ^ (3 : ℝ) ∧
              ¬ MainCfg a b x y then
            (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
              Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
          else 0) ≤
        K₀ * Real.log T ^ (numS S - 1) / Real.sqrt ((a : ℝ) * b) *
          ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T) :
    ‖Dterm T a b ψ S - Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ)‖ ≤
      M * K₀ / Real.log T / Real.sqrt ((a : ℝ) * b) *
        ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0)
  have hl : 0 < Real.log T := Real.log_pos hT
  have hsq : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2 (by positivity)
  have hpr : 0 ≤ ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T :=
    Finset.prod_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) hl.le
  have hR : 0 ≤ M * K₀ / Real.log T / Real.sqrt ((a : ℝ) * b) *
      ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
    have := mul_nonneg hM0 hK₀
    positivity
  rw [Sec4.Dterm_split hT hs ha hb hab S, add_sub_cancel_left, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos hl]
  rcases Nat.eq_zero_or_pos (numS S) with h0 | h0
  · have hz : (∑' m : Fin n → ℕ, if b * Mp S m = a * Nm S m ∧ ¬ MainS a b S m then
        wt S m * ψ (X T S m) else 0) = 0 := by
      simp [mainS_of_numS_zero h0]
    rw [hz, norm_zero, mul_zero]
    exact hR
  · obtain ⟨k, hk⟩ : ∃ k, numS S = k + 1 := ⟨numS S - 1, by omega⟩
    obtain ⟨B, hB⟩ := nonmain_tsum_le hT hσ hs hM a b S
    have h2 := hB.trans (mul_le_mul_of_nonneg_left (hNM B) hM0)
    rw [hk, Nat.add_sub_cancel] at h2
    rw [hk]
    calc (1 / Real.log T) ^ (k + 1) * ‖_‖
        ≤ (1 / Real.log T) ^ (k + 1) * (M * (K₀ * Real.log T ^ k / Real.sqrt ((a : ℝ) * b) *
            ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
          generalize (∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T) = P
          have hl' : Real.log T ≠ 0 := hl.ne'
          rw [div_pow, one_pow, pow_succ]
          field_simp

end TwistedCorrelations.Proof.Sec4.LemmaD1Aux

namespace TwistedCorrelations.Proof

open Sec4.LemmaD1Aux

/-- **Proposition 4.2** [LemmaD1]: only the configurations with as many prime powers coprime
to `ab` on both sides, and no prime factor of `a` (resp. `b`) on the wrong side, contribute. -/
theorem LemmaD1 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ → SuppIn σ ψ →
        numPrimeFactors a + numPrimeFactors b ≤ n →
        ∃ ε : (Fin n → Kind) → ℂ, (∀ S, ‖ε S‖ ≤ C / Real.log T) ∧
          ‖Cpsi T ((a : ℝ) / b) ψ g -
              (N T : ℂ) / Real.sqrt ((a : ℝ) * b) * ∑ S, Mterm T a b ψ S * (kOf g + ε S)‖
            ≤ C * errI T a b := by
  obtain ⟨C₁, T₁, h1pp⟩ := Prop3_1pp hn hg hδ hκ M
  choose Cn Tn hCT using fun p : ℕ × ℕ => Sec4.nonmain_le p.1 p.2 3
  obtain ⟨T₃, h3⟩ := Sec3.Prop37Aux.log_pow_le_rpow (by positivity : (0 : ℝ) < δ / 4) n
  set Q := Finset.range (n + 1) ×ˢ Finset.range (n + 1) with hQ
  set K₀ := ∑ p ∈ Q, |Cn p| with hK₀
  set T₂ := ∑ p ∈ Q, |Tn p| with hT₂
  have hK₀0 : 0 ≤ K₀ := Finset.sum_nonneg fun p _ => abs_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D := (Fintype.card (Fin n → Kind) : ℝ) * (|M| * K₀ * (‖kOf g‖ + |C₁|)) / (2 * Real.pi)
    with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨|C₁| + |C₁| / Real.log 2 ^ n + D, max (max T₁ T₂) (max T₃ (max κ 3)), ?_⟩
  intro T hT ψ hψ a b σ hr hs hω
  simp only [max_le_iff] at hT
  obtain ⟨⟨hT1, hT2⟩, hT3, hTκ, hT3'⟩ := hT
  have hT0 : 0 < T := by linarith
  have hT1' : 1 < T := by linarith
  have hlT1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hT3'
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hl : 0 < Real.log T := by linarith
  have hb : 0 < b := hr.b_pos
  have ha : 0 < a := hb.trans_le hr.b_le_a
  have hsq : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2 (by positivity)
  have hσ2 : σ ≤ 2 := by
    have h1 := hr.k2
    unfold K2 at h1
    have h2 := Sec3.Prop37Aux.log_ab_div_nonneg hT1' hr.b_pos hr.b_le_a
    linarith
  have hσ3 : σ ≤ 3 := by linarith
  have hab3 : (a : ℝ) * b ≤ T ^ (3 : ℝ) := by
    calc (a : ℝ) * b ≤ κ * T ^ σ := hr.ab_le
      _ ≤ T * T ^ (2 : ℝ) :=
          mul_le_mul hTκ (Real.rpow_le_rpow_of_exponent_le hT1'.le hσ2) (by positivity) hT0.le
      _ = T ^ (3 : ℝ) := by
          rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.rpow_add_one hT0.ne', mul_comm]
  set Pr := ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T with hPr
  have hPr0 : 0 ≤ Pr :=
    Finset.prod_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) hl.le
  have hE0 : 0 ≤ errI T a b := by
    rw [errI, ← hPr]; exact mul_nonneg (div_nonneg hT0.le hsq.le) hPr0
  -- `|D(T; 𝒮, φ) - M(T; 𝒮, φ)/√(ab)| ≪ 1/(log T √(ab)) ∏_{p | ab} log p/log T`
  have hDM : ∀ S : Fin n → Kind,
      ‖Dterm T a b ψ S - Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ)‖ ≤
        M * K₀ / Real.log T / Real.sqrt ((a : ℝ) * b) * Pr := by
    intro S
    refine D_sub_M_le hT1' hσ3 hK₀0 hs hψ.1 ha hb hr.coprime S fun B => ?_
    set r := Fintype.card {j // S j = Kind.plus} with hr'
    set s := Fintype.card {j // S j = Kind.minus} with hs'
    have hrn : r ≤ n := (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
    have hsn : s ≤ n := (Fintype.card_subtype_le _).trans (Fintype.card_fin n).le
    have hmem : (r, s) ∈ Q := Finset.mem_product.2
      ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
    have hTn : Tn (r, s) ≤ T := (le_abs_self _).trans
      ((Finset.single_le_sum (f := fun p => |Tn p|) (fun p _ => abs_nonneg _) hmem).trans hT2)
    have hCn : Cn (r, s) ≤ K₀ := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun p => |Cn p|) (fun p _ => abs_nonneg _) hmem)
    have h := hCT (r, s) T hTn {j // S j = Kind.plus} {j // S j = Kind.minus} rfl rfl a b ha hb
      hr.coprime hab3 B
    rw [numS_eq S]
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCn (pow_nonneg hl.le _)) hsq.le) hPr0
  obtain ⟨ε, hε1, hε2⟩ := h1pp T hT1 ψ hψ a b σ hr hs
  have hCge : C₁ ≤ |C₁| + |C₁| / Real.log 2 ^ n + D := by
    have h1 : 0 ≤ |C₁| / Real.log 2 ^ n := by positivity
    linarith [le_abs_self C₁]
  refine ⟨ε, fun S => (hε1 S).trans (div_le_div_of_nonneg_right hCge hl.le), ?_⟩
  have hkε : ∀ S, ‖kOf g + ε S‖ ≤ ‖kOf g‖ + |C₁| := fun S => by
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (hε1 S).trans ?_
    rw [div_le_iff₀ hl]
    calc C₁ ≤ |C₁| := le_abs_self _
      _ ≤ |C₁| * Real.log T := le_mul_of_one_le_right (abs_nonneg _) hlT1
  have hid : Cpsi T ((a : ℝ) / b) ψ g - (N T : ℂ) / (Real.sqrt ((a : ℝ) * b) : ℂ) *
        ∑ S, Mterm T a b ψ S * (kOf g + ε S) =
      (Cpsi T ((a : ℝ) / b) ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S)) +
        (N T : ℂ) * ∑ S, (Dterm T a b ψ S -
          Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ)) * (kOf g + ε S) := by
    have e1 : (N T : ℂ) / (Real.sqrt ((a : ℝ) * b) : ℂ) * ∑ S, Mterm T a b ψ S * (kOf g + ε S) =
        (N T : ℂ) * ∑ S, Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ) * (kOf g + ε S) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [e1]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hN0 : 0 ≤ N T := by
    unfold N; exact mul_nonneg (div_nonneg hT0.le (by positivity)) hl.le
  -- the non-main configurations
  have hsecond : ‖(N T : ℂ) * ∑ S, (Dterm T a b ψ S -
          Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ)) * (kOf g + ε S)‖ ≤
      D * errI T a b := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hN0]
    have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hψ.1 0)
    have hX0 : 0 ≤ M * K₀ / Real.log T / Real.sqrt ((a : ℝ) * b) * Pr := by
      have := mul_nonneg hM0 hK₀0
      have := div_nonneg (div_nonneg this hl.le) hsq.le
      exact mul_nonneg this hPr0
    calc N T * ‖∑ S, (Dterm T a b ψ S -
          Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ)) * (kOf g + ε S)‖
        ≤ N T * ∑ _S : Fin n → Kind,
            M * K₀ / Real.log T / Real.sqrt ((a : ℝ) * b) * Pr * (‖kOf g‖ + |C₁|) := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun S _ => ?_)) hN0
          rw [norm_mul]
          exact mul_le_mul (hDM S) (hkε S) (norm_nonneg _) hX0
      _ = (Fintype.card (Fin n → Kind) : ℝ) * (M * K₀ * (‖kOf g‖ + |C₁|)) / (2 * Real.pi) *
            errI T a b := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, errI, ← hPr]
          unfold N
          field_simp
      _ ≤ D * errI T a b := by
          refine mul_le_mul_of_nonneg_right ?_ hE0
          rw [hD]
          gcongr
          exact le_abs_self M
  -- the error of Proposition 3.7: `T^{1-δ/4}/√(ab) ≪ errI`
  have hfirst : T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b) ≤ errI T a b / Real.log 2 ^ n := by
    have hpow : T ^ (1 - δ / 4) * Real.log T ^ n ≤ T := by
      calc T ^ (1 - δ / 4) * Real.log T ^ n ≤ T ^ (1 - δ / 4) * T ^ (δ / 4) :=
            mul_le_mul_of_nonneg_left (h3 T hT3) (by positivity)
        _ = T := by rw [← Real.rpow_add hT0]; norm_num
    have hpg := prod_ge (by linarith : (2 : ℝ) ≤ T) ha hb hω
    rw [le_div_iff₀ (pow_pos hl2 n), errI, ← hPr]
    calc T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b) * Real.log 2 ^ n
        = T ^ (1 - δ / 4) * Real.log T ^ n / Real.sqrt ((a : ℝ) * b) *
            (Real.log 2 / Real.log T) ^ n := by
          rw [div_pow]; field_simp
      _ ≤ T / Real.sqrt ((a : ℝ) * b) * (Real.log 2 / Real.log T) ^ n :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hsq.le)
            (pow_nonneg (div_nonneg hl2.le hl.le) n)
      _ ≤ T / Real.sqrt ((a : ℝ) * b) * Pr :=
          mul_le_mul_of_nonneg_left hpg (div_nonneg hT0.le hsq.le)
  rw [hid]
  calc _ ≤ ‖Cpsi T ((a : ℝ) / b) ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S)‖ +
        ‖(N T : ℂ) * ∑ S, (Dterm T a b ψ S -
          Mterm T a b ψ S / (Real.sqrt ((a : ℝ) * b) : ℂ)) * (kOf g + ε S)‖ := norm_add_le _ _
    _ ≤ |C₁| * (errI T a b / Real.log 2 ^ n) + D * errI T a b := by
        refine add_le_add ?_ hsecond
        calc _ ≤ C₁ * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := hε2
          _ ≤ |C₁| * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |C₁| * (errI T a b / Real.log 2 ^ n) :=
              mul_le_mul_of_nonneg_left hfirst (abs_nonneg _)
    _ ≤ |C₁| * errI T a b + |C₁| / Real.log 2 ^ n * errI T a b + D * errI T a b := by
        have := mul_nonneg (abs_nonneg C₁) hE0
        have e : |C₁| * (errI T a b / Real.log 2 ^ n) = |C₁| / Real.log 2 ^ n * errI T a b := by
          ring
        linarith
    _ = (|C₁| + |C₁| / Real.log 2 ^ n + D) * errI T a b := by ring

end TwistedCorrelations.Proof
