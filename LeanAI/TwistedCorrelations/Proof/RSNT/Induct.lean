/-
  [RS1] Lemmas 3.8, 3.9: the bounds, by induction on the number of entries.

  `Fsum_bound`: with `E(r, s) = 2r` if `r = s` and `2 min(r, s) - 2` otherwise.  Induction on
  `r + s` with `RSNT.Fsum_le_rec` (`i₀ = 0`) and `RSNT.Fsum_congr` (`↥(Iᶜ) ≃ Fin (r - |I|)`).
  For `r, s ≥ 1`, a term `(I, J)` with `a = |I| ≥ 1`, `b = |J|`:
  * `b = 0`: `Gsum = 0`;
  * `a = b = 1`: `(log Y)² · (log Y)^{E(r-1, s-1)}`, and `2 + E(r-1, s-1) = E(r, s)` when
    `r - 1, s - 1` are both `0` or both `≥ 1`; if exactly one of them is `0`, `Fsum = 0`;
  * otherwise `Gsum ≤ C` and `E(r-a, s-b) ≤ 2 min(r-a, s-b) ≤ 2 min(r, s) - 2 ≤ E(r, s)`.
  This is [RS1]'s count: only the factors with `a = b = 1` and exponent `1` give `(log x)²`.
  Base cases: an empty side (`RSNT.Fsum_eq_zero_left`/`right`, `RSNT.Fsum_empty_le`).
  `Fbad_bound`: the same induction with `RSNT.Fbad_le_rec` (`Fbad` with `u = 0` is `0`).
  `Y ≥ 3`, so `log Y ≥ 1` and powers of `log Y` increase with the exponent.
-/
import LeanAI.TwistedCorrelations.Proof.RSNT.Basic
import LeanAI.TwistedCorrelations.Proof.RSNT.Rec

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.RSNT

namespace InductAux

/-- The exponent of (3.58). -/
def E (r s : ℕ) : ℕ := if r = s then 2 * r else 2 * min r s - 2

lemma one_le_log {Y : ℝ} (hY : 3 ≤ Y) : 1 ≤ Real.log Y := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- Raise the exponent and make the constant nonnegative. -/
lemma raise {f C L : ℝ} {e e' : ℕ} (hL : 1 ≤ L) (hf : f ≤ C * L ^ e) (he : e ≤ e') :
    f ≤ max C 0 * L ^ e' :=
  calc f ≤ C * L ^ e := hf
    _ ≤ max C 0 * L ^ e :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)
    _ ≤ max C 0 * L ^ e' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL he) (le_max_right _ _)

/-- A product of two bounds. -/
lemma mul_bound {g f Cg Cf L : ℝ} {e₁ e₂ e : ℕ} (hL : 1 ≤ L) (hf0 : 0 ≤ f)
    (hg : g ≤ Cg * L ^ e₁) (hf : f ≤ Cf * L ^ e₂) (he : e₁ + e₂ ≤ e) :
    g * f ≤ (max Cg 0 * max Cf 0) * L ^ e := by
  have hL0 : 0 ≤ L := by linarith
  calc g * f ≤ (max Cg 0 * L ^ e₁) * (max Cf 0 * L ^ e₂) :=
        mul_le_mul (raise hL hg le_rfl) (raise hL hf le_rfl) hf0
          (mul_nonneg (le_max_right _ _) (pow_nonneg hL0 _))
    _ = (max Cg 0 * max Cf 0) * L ^ (e₁ + e₂) := by ring
    _ ≤ (max Cg 0 * max Cf 0) * L ^ e :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL he)
          (mul_nonneg (le_max_right _ _) (le_max_right _ _))

/-- Finitely many bounds add up. -/
lemma sum_bound {α : Type*} [Fintype α] (e : ℕ) (f : α → ℝ → ℝ)
    (h : ∀ a, ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y → f a Y ≤ C * Real.log Y ^ e) :
    ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y → ∑ a, f a Y ≤ C * Real.log Y ^ e := by
  choose C hC using h
  exact ⟨∑ a, C a, fun Y hY => by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun a _ => hC a Y hY⟩

lemma card_compl_coe {n : ℕ} (I : Finset (Fin n)) : Fintype.card ↥(Iᶜ) = n - I.card := by
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]

lemma card_le {n : ℕ} (I : Finset (Fin n)) : I.card ≤ n := by
  simpa using I.card_le_univ

lemma Fsum_compl {r s : ℕ} (I : Finset (Fin r)) (J : Finset (Fin s)) (Y : ℝ) :
    Fsum ↥(Iᶜ) ↥(Jᶜ) Y = Fsum (Fin (r - I.card)) (Fin (s - J.card)) Y :=
  Fsum_congr (Fintype.equivFinOfCardEq (card_compl_coe I))
    (Fintype.equivFinOfCardEq (card_compl_coe J)) Y

lemma Fbad_compl {r s : ℕ} (I : Finset (Fin r)) (J : Finset (Fin s)) (Y : ℝ) :
    Fbad ↥(Iᶜ) ↥(Jᶜ) Y = Fbad (Fin (r - I.card)) (Fin (s - J.card)) Y :=
  Fbad_congr (Fintype.equivFinOfCardEq (card_compl_coe I))
    (Fintype.equivFinOfCardEq (card_compl_coe J)) Y

/-- The bound (3.58) for one pair `(r, s)`. -/
def FB (r s : ℕ) : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y → Fsum (Fin r) (Fin s) Y ≤ C * Real.log Y ^ E r s

lemma Gsum_zero_of_card {r s : ℕ} (I : Finset (Fin r)) (J : Finset (Fin s)) (hI : 1 ≤ I.card)
    (hJ : J.card = 0) (Y : ℝ) : Gsum ↥I ↥J Y = 0 := by
  have : IsEmpty ↥J := Finset.isEmpty_coe_sort.mpr (Finset.card_eq_zero.mp hJ)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hI
  have : Nonempty ↥I := ⟨⟨i, hi⟩⟩
  exact Gsum_eq_zero_right _ _ Y

/-- A term `(I, J)` with `|I| ≥ 1`, `(|I|, |J|) ≠ (1, 1)`: a bounded factor. -/
lemma term_other {r s : ℕ} (IH : ∀ r' < r, ∀ s', FB r' s')
    (I : Finset (Fin r)) (J : Finset (Fin s)) (hI : 1 ≤ I.card)
    (hIJ : ¬ (I.card = 1 ∧ J.card = 1)) :
    ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
      Gsum ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y ≤ C * Real.log Y ^ (2 * min r s - 2) := by
  rcases Nat.eq_zero_or_pos J.card with hJ | hJ
  · exact ⟨0, fun Y _ => by rw [Gsum_zero_of_card I J hI hJ]; simp⟩
  · obtain ⟨Cg, hCg⟩ := Gsum_le I.card J.card hI hJ hIJ
    have hIr := card_le I
    have hJs := card_le J
    obtain ⟨Cf, hCf⟩ := IH (r - I.card) (by omega) (s - J.card)
    refine ⟨max Cg 0 * max Cf 0, fun Y hY => ?_⟩
    refine mul_bound (e₁ := 0) (e₂ := E (r - I.card) (s - J.card)) (one_le_log hY)
      (Fsum_nonneg _ _ Y) ?_ ?_ ?_
    · rw [pow_zero, mul_one]; exact hCg Y ↥I ↥J (Fintype.card_coe I) (Fintype.card_coe J)
    · rw [Fsum_compl]; exact hCf Y hY
    · unfold E; split_ifs <;> omega

/-- The term `|I| = |J| = 1`: the factor `(log Y)²`. -/
lemma term_11 {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (IH : ∀ r' < r, ∀ s', FB r' s')
    (I : Finset (Fin r)) (J : Finset (Fin s)) (hI : I.card = 1) (hJ : J.card = 1) :
    ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
      Gsum ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y ≤ C * Real.log Y ^ E r s := by
  obtain ⟨Cg, hCg⟩ := Gsum_one_le
  by_cases h0 : (r - 1 = 0 ∧ s - 1 ≠ 0) ∨ (r - 1 ≠ 0 ∧ s - 1 = 0)
  · refine ⟨0, fun Y _ => ?_⟩
    have hF : Fsum (Fin (r - 1)) (Fin (s - 1)) Y = 0 := by
      rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : IsEmpty (Fin (r - 1)) := by rw [h1]; infer_instance
        have : Nonempty (Fin (s - 1)) := ⟨⟨0, by omega⟩⟩
        exact Fsum_eq_zero_left _ _ Y
      · have : IsEmpty (Fin (s - 1)) := by rw [h2]; infer_instance
        have : Nonempty (Fin (r - 1)) := ⟨⟨0, by omega⟩⟩
        exact Fsum_eq_zero_right _ _ Y
    rw [Fsum_compl, hI, hJ, hF]; simp
  · obtain ⟨Cf, hCf⟩ := IH (r - 1) (by omega) (s - 1)
    refine ⟨max Cg 0 * max Cf 0, fun Y hY => ?_⟩
    refine mul_bound (e₁ := 2) (e₂ := E (r - 1) (s - 1)) (one_le_log hY) (Fsum_nonneg _ _ Y)
      ?_ ?_ ?_
    · exact hCg Y hY ↥I ↥J (by rw [Fintype.card_coe, hI]) (by rw [Fintype.card_coe, hJ])
    · rw [Fsum_compl, hI, hJ]; exact hCf Y hY
    · unfold E; split_ifs <;> omega

/-- The induction step for (3.58). -/
lemma step {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (IH : ∀ r' < r, ∀ s', FB r' s') : FB r s := by
  have : NeZero r := ⟨by omega⟩
  have hE : 2 * min r s - 2 ≤ E r s := by unfold E; split_ifs <;> omega
  obtain ⟨C, hC⟩ := sum_bound (E r s) (fun (I : Finset (Fin r)) Y => ∑ J : Finset (Fin s),
      if (0 : Fin r) ∈ I then Gsum ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y else 0) fun I =>
    sum_bound (E r s) _ fun J => by
      by_cases h0 : (0 : Fin r) ∈ I
      · simp only [h0, ↓reduceIte]
        have hI : 1 ≤ I.card := Finset.card_pos.mpr ⟨0, h0⟩
        by_cases h11 : I.card = 1 ∧ J.card = 1
        · exact term_11 hr hs IH I J h11.1 h11.2
        · obtain ⟨C, hC⟩ := term_other IH I J hI h11
          exact ⟨max C 0, fun Y hY => raise (one_le_log hY) (hC Y hY) hE⟩
      · exact ⟨0, fun Y _ => by simp [h0]⟩
  exact ⟨C, fun Y hY => (Fsum_le_rec (Fin r) (Fin s) 0 Y).trans (hC Y hY)⟩

end InductAux

/-- (3.58): `Fsum ≪ (log Y)^{2r}` if `r = s`, `≪ (log Y)^{2 min(r,s) - 2}` otherwise. -/
theorem Fsum_bound (r s : ℕ) : ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
    Fsum (Fin r) (Fin s) Y ≤ C * Real.log Y ^ (if r = s then 2 * r else 2 * min r s - 2) := by
  have key : ∀ r s, InductAux.FB r s := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r IH =>
      intro s
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · exact ⟨1, fun Y _ => by simpa [InductAux.E] using Fsum_empty_le (Fin 0) (Fin 0) Y⟩
        · have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
          exact ⟨0, fun Y _ => by rw [Fsum_eq_zero_left]; simp⟩
      · rcases Nat.eq_zero_or_pos s with rfl | hs
        · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
          exact ⟨0, fun Y _ => by rw [Fsum_eq_zero_right]; simp⟩
        · exact InductAux.step hr hs IH
  exact key r s

namespace InductAux

/-- The bound (3.52) for one `u`. -/
def FBad (u : ℕ) : Prop :=
  ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y → Fbad (Fin u) (Fin u) Y ≤ C * Real.log Y ^ (2 * u - 2)

/-- The term `|I| = |J| = 1` of `Fbad_le_rec`. -/
lemma bad_term_11 {u : ℕ} (hu : 1 ≤ u) (IH : FBad (u - 1))
    (I : Finset (Fin u)) (J : Finset (Fin u)) (hI : I.card = 1) (hJ : J.card = 1) :
    ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
      Gbad ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y + Gsum ↥I ↥J Y * Fbad ↥(Iᶜ) ↥(Jᶜ) Y ≤
        C * Real.log Y ^ (2 * u - 2) := by
  have hIc : Fintype.card ↥I = 1 := by rw [Fintype.card_coe, hI]
  have hJc : Fintype.card ↥J = 1 := by rw [Fintype.card_coe, hJ]
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
      Gbad ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y ≤ C * Real.log Y ^ (2 * u - 2) := by
    obtain ⟨Cb, hCb⟩ := Gbad_one_le
    obtain ⟨Cf, hCf⟩ : FB (u - 1) (u - 1) := Fsum_bound (u - 1) (u - 1)
    refine ⟨max Cb 0 * max Cf 0, fun Y hY => ?_⟩
    refine mul_bound (e₁ := 0) (e₂ := E (u - 1) (u - 1)) (one_le_log hY) (Fsum_nonneg _ _ Y)
      ?_ ?_ ?_
    · rw [pow_zero, mul_one]; exact hCb Y ↥I ↥J hIc hJc
    · rw [Fsum_compl, hI, hJ]; exact hCf Y hY
    · unfold E; split_ifs <;> omega
  obtain ⟨C₂, hC₂⟩ : ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
      Gsum ↥I ↥J Y * Fbad ↥(Iᶜ) ↥(Jᶜ) Y ≤ C * Real.log Y ^ (2 * u - 2) := by
    rcases Nat.lt_or_ge u 2 with hu2 | hu2
    · refine ⟨0, fun Y _ => ?_⟩
      have : IsEmpty (Fin (u - 1)) := by rw [show u - 1 = 0 by omega]; infer_instance
      rw [Fbad_compl, hI, hJ, Fbad_empty]; simp
    · obtain ⟨Cg, hCg⟩ := Gsum_one_le
      obtain ⟨Cf, hCf⟩ := IH
      refine ⟨max Cg 0 * max Cf 0, fun Y hY => ?_⟩
      refine mul_bound (e₁ := 2) (e₂ := 2 * (u - 1) - 2) (one_le_log hY) (Fbad_nonneg _ _ Y)
        ?_ ?_ ?_
      · exact hCg Y hY ↥I ↥J hIc hJc
      · rw [Fbad_compl, hI, hJ]; exact hCf Y hY
      · omega
  exact ⟨C₁ + C₂, fun Y hY => by rw [add_mul]; exact add_le_add (hC₁ Y hY) (hC₂ Y hY)⟩

/-- The induction step for (3.52). -/
lemma bad_step {u : ℕ} (hu : 1 ≤ u) (IH : FBad (u - 1)) : FBad u := by
  have : NeZero u := ⟨by omega⟩
  have hFB : ∀ r' < u, ∀ s', FB r' s' := fun r' _ s' => Fsum_bound r' s'
  obtain ⟨C, hC⟩ := sum_bound (2 * u - 2) (fun (I : Finset (Fin u)) Y => ∑ J : Finset (Fin u),
      if (0 : Fin u) ∈ I then
        (if I.card = 1 ∧ J.card = 1 then
          Gbad ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y + Gsum ↥I ↥J Y * Fbad ↥(Iᶜ) ↥(Jᶜ) Y
        else Gsum ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y)
      else 0) fun I =>
    sum_bound (2 * u - 2) _ fun J => by
      by_cases h0 : (0 : Fin u) ∈ I
      · have hI : 1 ≤ I.card := Finset.card_pos.mpr ⟨0, h0⟩
        by_cases h11 : I.card = 1 ∧ J.card = 1
        · simp only [h0, h11, and_self, ↓reduceIte]
          exact bad_term_11 hu IH I J h11.1 h11.2
        · simp only [h0, h11, ↓reduceIte]
          obtain ⟨C, hC⟩ := term_other hFB I J hI h11
          exact ⟨C, fun Y hY => by simpa using hC Y hY⟩
      · exact ⟨0, fun Y _ => by simp [h0]⟩
  exact ⟨C, fun Y hY => (Fbad_le_rec (Fin u) (Fin u) 0 Y).trans (hC Y hY)⟩

end InductAux

/-- (3.52): the tuples that are not `u` distinct primes contribute `≪ (log Y)^{2u-2}`. -/
theorem Fbad_bound (u : ℕ) : ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
    Fbad (Fin u) (Fin u) Y ≤ C * Real.log Y ^ (2 * u - 2) := by
  induction u with
  | zero => exact ⟨0, fun Y _ => by rw [Fbad_empty]; simp⟩
  | succ u IH => exact InductAux.bad_step (by omega) (by rw [Nat.add_sub_cancel]; exact IH)

end TwistedCorrelations.Proof.RSNT
