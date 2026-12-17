/-
  Section 3 of the paper: Proposition 3.7 [Prop3.1++], the reduction to the diagonal in the
  rational case.

  Proof, following the paper.  Fix the cut-off exponent `δ' = min(δ, 3/2)`; (K2) for `δ`
  implies (K2) for `δ'`.
  * `C = C̃_{δ'} + O(T^{1-δ'/3} (log T)^{n+2}/√(ab))` (`Lemma3_1` for `δ'`).
  * In `C̃_{δ'}` only the diagonal `bM = aN` remains (`Lemma3_3` for `δ'`).  For those `m`,
    `Ã_𝒮(m) = T (log T)^{1-n} ψ(X_𝒮(m)) I_𝒮 + O(T^{δ'/3} (log T)^n)`, with the error zero
    unless `MN ≪ T^σ` (`Sec3.Atil_diag`).
  * `ε_𝒮 := 2π (log T)^{|𝒮±|-n} I_𝒮 - k(𝐡)`, so that
    `T (log T)^{1-n} I_𝒮 = N(T) (log T)^{-|𝒮±|} (k(𝐡) + ε_𝒮)`, and `|ε_𝒮| ≪ 1/log T`
    (`RS_Lemma3_6` for `δ'`).  Summing over `m` with the signs `(-1)^{|𝒮±|}` gives
    `N(T) Σ_𝒮 D(T; 𝒮, φ) (k(𝐡) + ε_𝒮)`.  The sums over `m` are finite: `ψ(X_𝒮(m)) ≠ 0` implies
    `MN ≤ T^σ`.
  * The Taylor errors, summed over the diagonal as for `Σ_diag` (`Sec3.sum_wt_le`,
    `Sec3.diag_sum_le`), give `O(T^{δ'/3} (log T)^{2n+1}/√(ab))`.
  Since `δ < 2` (from (K2) and `σ > 0`), `δ'/3 > δ/4` and `δ'/3 < 1 - δ/4`, so both errors
  are `O(T^{1-δ/4}/√(ab))`.  The paper takes the cut-off `T^{δ/3}`; the Taylor error
  `T^{δ/3}/√(ab)` is then `O(T^{1-δ/4}/√(ab))` only for `δ < 12/7`, hence `δ'`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec3.Lemma31
import LeanAI.TwistedCorrelations.Proof.Sec3.Taylor
import LeanAI.TwistedCorrelations.Proof.RS36.Main

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec3.Prop37Aux

/-- `(log T)^k ≤ T^η` for large `T`. -/
theorem log_pow_le_rpow {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∃ T₀ : ℝ, ∀ T, T₀ ≤ T → Real.log T ^ k ≤ T ^ η := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hη).bound one_pos
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 (h.and (Filter.eventually_ge_atTop 1))
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨h1, h2⟩ := hT₀ T hT
  have hl : 0 ≤ Real.log T := Real.log_nonneg h2
  rw [Real.rpow_natCast, one_mul, Real.norm_of_nonneg (pow_nonneg hl _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact h1

/-- If `wt_𝒮(m) ≠ 0` then `m_j > 0` on `𝒮±` (since `Λ(0) = 0`). -/
theorem wt_ne_zero_pos {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : wt S m ≠ 0) :
    ∀ j, S j ≠ Kind.zero → 0 < m j := by
  intro j hj
  have hj' : wt1 (S j) (m j) ≠ 0 := Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)
  rcases Nat.eq_zero_or_pos (m j) with h0 | h0
  · exfalso; apply hj'
    cases hS : S j with
    | plus => simp [wt1, h0]
    | minus => simp [wt1, h0]
    | zero => exact absurd hS hj
  · exact h0

/-- If `wt_𝒮(m) ≠ 0` then `m_ℓ = 1` on `𝒮₀`. -/
theorem wt_ne_zero_one {n : ℕ} {S : Fin n → Kind} {m : Fin n → ℕ} (h : wt S m ≠ 0) :
    ∀ j, S j = Kind.zero → m j = 1 := by
  intro j hj
  have hj' : wt1 (S j) (m j) ≠ 0 := Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ j)
  rw [hj] at hj'
  by_contra h1
  exact hj' (by simp [wt1, h1])

/-- The terms of `D(T; 𝒮, φ)` vanish outside `{m : m_j ≤ B + 1}`: `ψ(X_𝒮(m)) ≠ 0` gives
`log m_j ≤ σ log T` on `𝒮±`. -/
theorem wt_mul_psi_eq_zero {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {T σ : ℝ} (hT : 1 < T)
    {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ) (S : Fin n → Kind) {m : Fin n → ℕ}
    (hm : m ∉ Fintype.piFinset fun _ => Finset.range (Expand2.bound T σ R + 2)) :
    wt S m * ψ (X T S m) = 0 := by
  by_contra hne
  have hw : wt S m ≠ 0 := left_ne_zero_of_mul hne
  have hψ : ψ (X T S m) ≠ 0 := right_ne_zero_of_mul hne
  rw [Fintype.mem_piFinset, not_forall] at hm
  obtain ⟨j, hj⟩ := hm
  by_cases hSj : S j = Kind.zero
  · exact hj (wt_ne_zero_one hw j hSj ▸ Expand2.one_mem_range _)
  · have hpos := wt_ne_zero_pos hw j hSj
    have hξ : |X T S m j| ≤ σ := (Finset.single_le_sum (f := fun i => |X T S m i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (hs _ hψ)
    have hT0 : 0 < T := by linarith
    have hlogT : 0 < Real.log T := Real.log_pos hT
    have hm1 : (1:ℝ) ≤ m j := by exact_mod_cast hpos
    have hlm : 0 ≤ Real.log (m j) := Real.log_nonneg hm1
    have habs : |X T S m j| = Real.log (m j) / Real.log T := by
      cases hS : S j with
      | plus => simp [X, X1, hS, abs_div, abs_of_nonneg hlm, abs_of_pos hlogT]
      | minus => simp [X, X1, hS, abs_div, abs_of_nonneg hlm, abs_of_pos hlogT]
      | zero => exact absurd hS hSj
    rw [habs, div_le_iff₀ hlogT] at hξ
    have hlt := (Real.lt_log_iff_exp_lt (by linarith)).2 (Expand2.exp_lt_of_notMem_range hj)
    have h2 : (R + σ * T * Real.log T) / T = R / T + σ * Real.log T := by
      field_simp
    have h3 : 0 ≤ R / T := div_nonneg hR hT0.le
    rw [h2] at hlt
    nlinarith

/-- `log B ≪ log T` for the bound `B` of `Expand2.bound`, when `σ ≤ 2`. -/
theorem log_bound_le {T σ R : ℝ} (hT : 1 < T) (hl : 1 ≤ Real.log T) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 2) (hR : 0 ≤ R) :
    0 ≤ Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ∧
      Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ (Real.log 3 + R + 2) * Real.log T := by
  have hT0 : 0 < T := by linarith
  set e := (R + σ * T * Real.log T) / T with he
  have he0 : 0 ≤ e := div_nonneg (by have := Real.log_pos hT; positivity) hT0.le
  have he1 : 1 ≤ Real.exp e := Real.one_le_exp he0
  have hfl : (Expand2.bound T σ R : ℝ) ≤ Real.exp e :=
    Nat.floor_le (Real.exp_pos _).le
  have hB2 : (2 : ℝ) ≤ ((Expand2.bound T σ R + 2 : ℕ) : ℝ) := by push_cast; linarith [
    (Nat.cast_nonneg (Expand2.bound T σ R) : (0:ℝ) ≤ _)]
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have hB : ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ 3 * Real.exp e := by push_cast; linarith
  have h1 : Real.log ((Expand2.bound T σ R + 2 : ℕ) : ℝ) ≤ Real.log 3 + e := by
    calc _ ≤ Real.log (3 * Real.exp e) := Real.log_le_log (by linarith) hB
      _ = Real.log 3 + e := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have h2 : e = R / T + σ * Real.log T := by rw [he]; field_simp
  have h3 : R / T ≤ R := div_le_self hR hT.le
  have h4 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith

/-- `log(ab)/log T ≥ 0`. -/
theorem log_ab_div_nonneg {T : ℝ} (hT : 1 < T) {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) :
    0 ≤ Real.log ((a : ℝ) * b) / Real.log T := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hb.trans_le hba
  exact div_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_pos hT).le

/-- `N(T) (-1/log T)^{|𝒮±|} · 2π I/(log T)^{n-|𝒮±|} = (-1)^{|𝒮±|} T/(log T)^{n-1} · I`. -/
theorem scalar_id {T : ℝ} (hl : Real.log T ≠ 0) {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ n)
    (I D : ℂ) :
    ((N T : ℝ) : ℂ) * ((((-1 / Real.log T : ℝ) : ℂ) ^ k * D) *
        (2 * Real.pi * I / (Real.log T : ℂ) ^ (n - k))) =
      (-1) ^ k * ((T : ℂ) / (Real.log T : ℂ) ^ (n - 1) * I * D) := by
  set l := Real.log T with hldef
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (l : ℂ) ^ (n - k) * (l : ℂ) ^ k = (l : ℂ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have h2 : (l : ℂ) ^ (n - 1) * l = (l : ℂ) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  unfold N
  rw [← hldef]
  push_cast
  rw [div_pow, div_eq_mul_inv, div_eq_mul_inv (2 * (Real.pi : ℂ) * I), div_eq_mul_inv (T : ℂ)]
  have e1 : ((l : ℂ) ^ (n - 1))⁻¹ = l * ((l : ℂ) ^ n)⁻¹ := by
    rw [← h2]; field_simp
  have e2 : ((l : ℂ) ^ (n - k))⁻¹ = (l : ℂ) ^ k * ((l : ℂ) ^ n)⁻¹ := by
    rw [← h1]; field_simp
  rw [e1, e2]
  field_simp

end TwistedCorrelations.Proof.Sec3.Prop37Aux

namespace TwistedCorrelations.Proof

open Sec3.Prop37Aux

/-- **Proposition 3.7** [Prop3.1++]: the reduction to the diagonal in the rational case.
`ε 𝒮` is the term `O(1/log T)`, which does not depend on `m`. -/
theorem Prop3_1pp {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ → SuppIn σ ψ →
        ∃ ε : (Fin n → Kind) → ℂ, (∀ S, ‖ε S‖ ≤ C / Real.log T) ∧
          ‖Cpsi T ((a : ℝ) / b) ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S)‖
            ≤ C * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := by
  -- (K2) with `σ > 0` forces `δ < 2`.
  by_cases hδ2 : 2 ≤ δ
  · refine ⟨0, 2, fun T hT ψ _ a b σ hr _ => ?_⟩
    exfalso
    have h := log_ab_div_nonneg (by linarith : (1 : ℝ) < T) hr.b_pos hr.b_le_a
    have h2 := hr.k2
    unfold K2 at h2
    linarith [hr.σ_pos]
  replace hδ2 : δ < 2 := not_le.mp hδ2
  -- the cut-off exponent `δ' = min(δ, 3/2)`
  set δ' := min δ (3 / 2) with hδ'def
  have hδ'pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hδ'32 : δ' ≤ 3 / 2 := min_le_right _ _
  have hδ'2 : δ' ≤ 2 := hδ'32.trans (by norm_num)
  have hη₁ : 0 < δ' / 3 - δ / 4 := by
    rcases min_choice δ (3 / 2) with h | h <;> rw [← hδ'def] at h <;> rw [h] <;> linarith
  have hη₂ : 0 < 1 - δ / 4 - δ' / 3 := by linarith
  obtain ⟨C₁, T₁, h31⟩ := Lemma3_1 hn hg hδ'pos hκ M
  obtain ⟨T₃, h33⟩ := Lemma3_3 hn hg hδ'pos
  obtain ⟨C₃, T₄, hdiag⟩ := Sec3.Atil_diag hn hg hδ'pos hδ'2 M
  obtain ⟨C₆, T₆, h36⟩ := RS_Lemma3_6 hn hg hδ'pos
  obtain ⟨R₀, hR₀⟩ := Expand2.exists_supp_bound fun j => (hg j).2
  obtain ⟨T₇, h7⟩ := log_pow_le_rpow hη₁ (n + 2)
  obtain ⟨T₈, h8⟩ := log_pow_le_rpow hη₂ (2 * n + 1)
  set R := |R₀| with hRdef
  have hR0 : 0 ≤ R := abs_nonneg _
  have hR : ∀ j x, g j x ≠ 0 → |x| ≤ R := fun j x h => (hR₀ j x h).trans (le_abs_self _)
  set C₃' := max C₃ 1 with hC₃'
  have hC₃'1 : 1 ≤ C₃' := le_max_right _ _
  set c := (n : ℝ) * (Real.log 3 + R + 2) with hc
  set c' := 3 + Real.log C₃' with hc'
  set K := (Fintype.card (Fin n → Kind) : ℝ) * (c ^ n * (C₃' * c')) with hK
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : 1 ≤ c := by nlinarith
  have hlogC : 0 ≤ Real.log C₃' := Real.log_nonneg hC₃'1
  have hc'0 : 0 ≤ c' := by linarith
  have hK0 : 0 ≤ K := by positivity
  have he1 : (1 : ℝ) < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  refine ⟨max (2 * Real.pi * C₆) (|C₁| + K),
    max (max (max T₁ T₃) (max T₄ T₆)) (max (max T₇ T₈) (Real.exp 1)), ?_⟩
  intro T hT ψ hψ a b σ hr hs
  simp only [max_le_iff] at hT
  obtain ⟨⟨⟨hT1, hT3⟩, hT4, hT6⟩, ⟨hT7, hT8⟩, hTe⟩ := hT
  have hT1' : 1 < T := he1.trans_le hTe
  have hT0 : 0 < T := by linarith
  have hlT1 : 1 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 1) hTe
    rwa [Real.log_exp] at this
  have hlogT : 0 < Real.log T := by linarith
  have hσ0 := hr.σ_pos
  have hab0 := log_ab_div_nonneg hT1' hr.b_pos hr.b_le_a
  have hσ2 : σ ≤ 2 := by have := hr.k2; unfold K2 at this; linarith
  have hr' : RatHyp δ' κ T a b σ :=
    ⟨hr.b_pos, hr.b_le_a, hr.coprime, hr.σ_pos,
      by have := hr.k2; unfold K2 at this ⊢; linarith, hr.ab_le⟩
  set ε : (Fin n → Kind) → ℂ := fun S =>
    2 * (Real.pi : ℂ) * Sec3.Ival T δ' g S / (Real.log T : ℂ) ^ (n - numS S) - kOf g
    with hεdef
  refine ⟨ε, fun S => ?_, ?_⟩
  · -- `|ε_𝒮| ≪ 1/log T` (`RS_Lemma3_6`)
    have h : ‖Sec3.Ival T δ' g S - (Real.log T : ℂ) ^ (n - numS S) * kOf g / (2 * Real.pi)‖ ≤
        C₆ * Real.log T ^ (n - numS S) / Real.log T := h36 T hT6 S
    have hl : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hlogT.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have heq : ε S = (2 * Real.pi / (Real.log T : ℂ) ^ (n - numS S)) *
        (Sec3.Ival T δ' g S - (Real.log T : ℂ) ^ (n - numS S) * kOf g / (2 * Real.pi)) := by
      simp only [hεdef]; field_simp
    have hnorm : ‖(2 * Real.pi / (Real.log T : ℂ) ^ (n - numS S) : ℂ)‖ =
        2 * Real.pi / Real.log T ^ (n - numS S) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_two,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hlogT.le]
    rw [heq, norm_mul, hnorm]
    calc 2 * Real.pi / Real.log T ^ (n - numS S) * ‖_‖
        ≤ 2 * Real.pi / Real.log T ^ (n - numS S) *
            (C₆ * Real.log T ^ (n - numS S) / Real.log T) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 2 * Real.pi * C₆ / Real.log T := by field_simp
      _ ≤ max (2 * Real.pi * C₆) (|C₁| + K) / Real.log T := by
          gcongr; exact le_max_left _ _
  · -- the main estimate
    have hC1 := h31 T hT1 ψ hψ a b σ hr' hs
    obtain ⟨hlB0, hlB⟩ := log_bound_le hT1' hlT1 hσ0.le hσ2 hR0
    have hk : ∀ S : Fin n → Kind, numS S ≤ n := fun S => by
      unfold numS; exact (Finset.card_filter_le _ _).trans (by simp)
    set q := (a : ℝ) / b with hq
    set B := Expand2.bound T σ R + 2 with hB
    set P := Fintype.piFinset fun _ : Fin n => Finset.range B with hP
    set E : (Fin n → Kind) → (Fin n → ℕ) → ℂ := fun S m => Atil T q δ' ψ g S m -
      (T : ℂ) / (Real.log T : ℂ) ^ (n - 1) * ψ (X T S m) * Sec3.Ival T δ' g S with hE
    -- `Ctil_{δ'} - N Σ_𝒮 D (k + ε_𝒮)` is the sum of the Taylor errors over the diagonal
    have hid : ∀ S, (-1 : ℂ) ^ numS S * ∑' m, wt S m * Atil T q δ' ψ g S m -
        (N T : ℂ) * (Dterm T a b ψ S * (kOf g + ε S)) =
        (-1 : ℂ) ^ numS S * ∑ m ∈ P, if b * Mp S m = a * Nm S m then wt S m * E S m else 0 := by
      intro S
      have hsA : ∑' m, wt S m * Atil T q δ' ψ g S m = ∑ m ∈ P, wt S m * Atil T q δ' ψ g S m :=
        tsum_eq_sum fun m hm => Sec3.wt_mul_Atil_eq_zero hR hT1' hs S hm
      have hsD : (∑' m : Fin n → ℕ,
            if b * Mp S m = a * Nm S m then wt S m * ψ (X T S m) else 0) =
          ∑ m ∈ P, if b * Mp S m = a * Nm S m then wt S m * ψ (X T S m) else 0 :=
        tsum_eq_sum fun m hm => by
          split_ifs
          · exact wt_mul_psi_eq_zero hR0 hT1' hs S hm
          · rfl
      have h1 : ∑ m ∈ P, wt S m * Atil T q δ' ψ g S m =
          ∑ m ∈ P, if b * Mp S m = a * Nm S m then wt S m * Atil T q δ' ψ g S m else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs with hc
        · rfl
        · by_contra hne
          have hw : wt S m ≠ 0 := left_ne_zero_of_mul hne
          have hA : Atil T q δ' ψ g S m ≠ 0 := right_ne_zero_of_mul hne
          exact hc (h33 T hT3 a b σ ψ hr.b_pos hr.b_le_a hr.coprime hr'.k2 hs S m
            (wt_ne_zero_pos hw) hA).symm
      have h2 : (∑ m ∈ P, if b * Mp S m = a * Nm S m then
            wt S m * ((T : ℂ) / (Real.log T : ℂ) ^ (n - 1) * ψ (X T S m) *
              Sec3.Ival T δ' g S) else 0) =
          (T : ℂ) / (Real.log T : ℂ) ^ (n - 1) * Sec3.Ival T δ' g S *
            ∑ m ∈ P, if b * Mp S m = a * Nm S m then wt S m * ψ (X T S m) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> ring
      have hkε : kOf g + ε S =
          2 * Real.pi * Sec3.Ival T δ' g S / (Real.log T : ℂ) ^ (n - numS S) := by
        simp only [hεdef]; ring
      unfold Dterm
      rw [hsA, hsD, h1, hkε, scalar_id hlogT.ne' (hk S) hn, ← h2, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · simp only [hE]; ring
      · simp
    have hCtil : Ctil T q δ' ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S) =
        ∑ S, (-1 : ℂ) ^ numS S *
          ∑ m ∈ P, if b * Mp S m = a * Nm S m then wt S m * E S m else 0 := by
      unfold Ctil
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => hid S
    -- the Taylor errors, grouped by `(M, N)`
    set Xc := C₃' * T ^ σ with hXc
    have hTσ : 1 ≤ T ^ σ := Real.one_le_rpow hT1'.le hσ0.le
    have hXc1 : 1 ≤ Xc := one_le_mul_of_one_le_of_one_le hC₃'1 hTσ
    set Fb := C₃' * T ^ (δ' / 3) * Real.log T ^ n with hFb
    have hFb0 : 0 ≤ Fb := by positivity
    set F : ℕ → ℕ → ℝ := fun M N => if (M : ℝ) * N ≤ Xc ∧ b * M = a * N then Fb else 0
      with hF
    have hF0 : ∀ M N, 0 ≤ F M N := fun M N => by
      simp only [hF]; split_ifs
      · exact hFb0
      · exact le_rfl
    have hterm : ∀ S, ∀ m ∈ P,
        ‖(if b * Mp S m = a * Nm S m then wt S m * E S m else 0)‖ ≤
          ‖wt S m‖ * F (Mp S m) (Nm S m) := by
      intro S m _
      split_ifs with hc
      · by_cases hw : wt S m = 0
        · simp [hw]
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have h := hdiag T hT4 ψ hψ σ hs a b hr.b_pos hr.b_le_a S m (wt_ne_zero_pos hw) hc
        by_cases hMN : (Mp S m : ℝ) * Nm S m ≤ C₃ * T ^ σ
        · have hMN' : (Mp S m : ℝ) * Nm S m ≤ Xc :=
            hMN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          have hFv : F (Mp S m) (Nm S m) = Fb := by
            simp only [hF, hMN', hc, and_self, ↓reduceIte]
          rw [hFv]
          calc ‖E S m‖ ≤ C₃ * T ^ (δ' / 3) * Real.log T ^ n := by
                simpa only [hMN, ↓reduceIte] using h
            _ ≤ Fb := by
                rw [hFb]; gcongr; exact le_max_left _ _
        · have h0 : ‖E S m‖ ≤ 0 := by simpa only [hMN, ↓reduceIte] using h
          exact h0.trans (hF0 _ _)
      · simpa using mul_nonneg (norm_nonneg (wt S m)) (hF0 (Mp S m) (Nm S m))
    have hsum : ∑ M ∈ Finset.Icc 1 (B ^ n), ∑ N ∈ Finset.Icc 1 (B ^ n),
          F M N / Real.sqrt ((M : ℝ) * N) =
        Fb * ∑ M ∈ Finset.Icc 1 (B ^ n), ∑ N ∈ Finset.Icc 1 (B ^ n),
          (if (M : ℝ) * N ≤ Xc ∧ b * M = a * N then 1 / Real.sqrt ((M : ℝ) * N) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun N _ => ?_
      simp only [hF]; split_ifs <;> ring
    have ha : 0 < a := hr.b_pos.trans_le hr.b_le_a
    have hdsum := Sec3.diag_sum_le a b ha hr.b_pos hr.coprime Xc hXc1 (B ^ n)
    have hlogX : 1 + Real.log Xc ≤ c' * Real.log T := by
      have hC0 : C₃' ≠ 0 := (by linarith : (0 : ℝ) < C₃').ne'
      have hTσ0 : T ^ σ ≠ 0 := (Real.rpow_pos_of_pos hT0 σ).ne'
      have e : Real.log Xc = Real.log C₃' + σ * Real.log T := by
        rw [hXc, Real.log_mul hC0 hTσ0, Real.log_rpow hT0]
      have h1 := mul_le_mul_of_nonneg_left hlT1 (by linarith : (0 : ℝ) ≤ 1 + Real.log C₃')
      have h2 := mul_le_mul_of_nonneg_right hσ2 hlogT.le
      rw [e, hc']; linarith
    have hcl1 : 1 ≤ c * Real.log T := one_le_mul_of_one_le_of_one_le hc1 hlT1
    have hnB0 : 0 ≤ (n : ℝ) * Real.log B := mul_nonneg (Nat.cast_nonneg _) hlB0
    have hnB : (n : ℝ) * Real.log B ≤ c * Real.log T := by
      rw [hc, mul_assoc]; exact mul_le_mul_of_nonneg_left hlB (Nat.cast_nonneg _)
    have hsq0 : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2
      (mul_pos (Nat.cast_pos.2 ha) (Nat.cast_pos.2 hr.b_pos))
    have hasym2 : T ^ (δ' / 3) * Real.log T ^ (2 * n + 1) ≤ T ^ (1 - δ / 4) := by
      calc _ ≤ T ^ (δ' / 3) * T ^ (1 - δ / 4 - δ' / 3) := by gcongr; exact h8 T hT8
        _ = T ^ (1 - δ / 4) := by rw [← Real.rpow_add hT0]; ring_nf
    have hasym1 : T ^ (1 - δ' / 3) * Real.log T ^ (n + 2) ≤ T ^ (1 - δ / 4) := by
      calc _ ≤ T ^ (1 - δ' / 3) * T ^ (δ' / 3 - δ / 4) := by gcongr; exact h7 T hT7
        _ = T ^ (1 - δ / 4) := by rw [← Real.rpow_add hT0]; ring_nf
    have hperS : ∀ S, ‖(-1 : ℂ) ^ numS S *
        ∑ m ∈ P, (if b * Mp S m = a * Nm S m then wt S m * E S m else 0)‖ ≤
          c ^ n * (C₃' * c') * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := by
      intro S
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      calc _ ≤ ∑ m ∈ P, ‖(if b * Mp S m = a * Nm S m then wt S m * E S m else 0)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ P, ‖wt S m‖ * F (Mp S m) (Nm S m) := Finset.sum_le_sum (hterm S)
        _ ≤ ((n : ℝ) * Real.log B) ^ numS S * ∑ M ∈ Finset.Icc 1 (B ^ n),
              ∑ N ∈ Finset.Icc 1 (B ^ n), F M N / Real.sqrt ((M : ℝ) * N) :=
            Sec3.sum_wt_le S B F hF0
        _ ≤ (c * Real.log T) ^ n * (Fb * ((1 + Real.log Xc) / Real.sqrt ((a : ℝ) * b))) := by
            rw [hsum]
            refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hdsum hFb0) ?_ (by positivity)
            · exact (pow_le_pow_left₀ hnB0 hnB _).trans (pow_le_pow_right₀ hcl1 (hk S))
            · refine mul_nonneg hFb0 (Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun N _ => ?_)
              split_ifs
              · positivity
              · exact le_rfl
        _ ≤ (c * Real.log T) ^ n * (Fb * (c' * Real.log T / Real.sqrt ((a : ℝ) * b))) := by
            gcongr
        _ = c ^ n * (C₃' * c') * (T ^ (δ' / 3) * Real.log T ^ (2 * n + 1)) /
              Real.sqrt ((a : ℝ) * b) := by
            rw [hFb]; ring_nf
        _ ≤ c ^ n * (C₃' * c') * T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b) := by
            gcongr
        _ = _ := by ring
    calc ‖Cpsi T q ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S)‖
        = ‖(Cpsi T q ψ g - Ctil T q δ' ψ g) +
            (Ctil T q δ' ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S))‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖Cpsi T q ψ g - Ctil T q δ' ψ g‖ +
            ‖Ctil T q δ' ψ g - (N T : ℂ) * ∑ S, Dterm T a b ψ S * (kOf g + ε S)‖ :=
          norm_add_le _ _
      _ ≤ |C₁| * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) +
            K * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := by
          refine add_le_add ?_ ?_
          · calc _ ≤ C₁ * (T ^ (1 - δ' / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (n + 2)) :=
                  hC1
              _ ≤ |C₁| * (T ^ (1 - δ' / 3) / Real.sqrt ((a : ℝ) * b) * Real.log T ^ (n + 2)) := by
                  gcongr; exact le_abs_self _
              _ = |C₁| * ((T ^ (1 - δ' / 3) * Real.log T ^ (n + 2)) /
                    Real.sqrt ((a : ℝ) * b)) := by ring
              _ ≤ |C₁| * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := by gcongr
          · rw [hCtil]
            calc _ ≤ ∑ S, ‖(-1 : ℂ) ^ numS S *
                    ∑ m ∈ P, (if b * Mp S m = a * Nm S m then wt S m * E S m else 0)‖ :=
                  norm_sum_le _ _
              _ ≤ ∑ S : Fin n → Kind,
                    c ^ n * (C₃' * c') * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) :=
                  Finset.sum_le_sum fun S _ => hperS S
              _ = K * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hK]; ring
      _ = (|C₁| + K) * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end TwistedCorrelations.Proof
