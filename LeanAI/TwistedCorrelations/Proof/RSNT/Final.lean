/-
  [RS1] Lemmas 3.8 and 3.9 in the form of `RS_Lemma3_8`, `RS_Lemma3_9`.

  For `∏ m₁ = ∏ m₂ = N`, `√(∏m₁ ∏m₂) = N`, and the condition `N² ≤ T^K` is `N ≤ T^{K/2}`; every entry
  of a non-zero term is `≤ N`.  So the sum of `RS_Lemma3_9` is at most `Fsum (Fin r) (Fin s) Y`
  with `Y = max(T^{K/2}, 3)` (`RSNT.Fsum_mono`), and the sum of `RS_Lemma3_8` (entries `≤ T^K`,
  so `N ≤ T^{uK}`) at most `Fbad (Fin u) (Fin u) Y` with `Y = max(T^{uK}, 3)`.  Then
  `RSNT.Fsum_bound`, `RSNT.Fbad_bound`, and `log Y ≤ c log T` for `T ≥ 2` (`c` depending on
  `K`, `u`).  If `K ≤ 0`, the ranges `[1, ⌊T^K⌋]` are empty or `{1}`, and the sums are bounded
  trivially.
-/
import LeanAI.TwistedCorrelations.Proof.RSNT.Induct

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.RSNT

namespace FinalAux

/-- Comparing sums over different index sets: the terms of `f` outside `t` are `≤ 0`, those
inside are `≤ g`, and `g ≥ 0` on `t`. -/
theorem sum_le_sum_of_supp {α : Type*} (s t : Finset α) (f g : α → ℝ)
    (h1 : ∀ x ∈ s, x ∉ t → f x ≤ 0) (h2 : ∀ x ∈ s, x ∈ t → f x ≤ g x)
    (h3 : ∀ x ∈ t, 0 ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ t, g x := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ t) f]
  have hA : ∑ x ∈ s.filter (· ∈ t), f x ≤ ∑ x ∈ s.filter (· ∈ t), g x :=
    Finset.sum_le_sum fun x hx => by
      rw [Finset.mem_filter] at hx; exact h2 x hx.1 hx.2
  have hB : ∑ x ∈ s.filter (fun x => ¬ x ∈ t), f x ≤ 0 :=
    Finset.sum_nonpos fun x hx => by
      rw [Finset.mem_filter] at hx; exact h1 x hx.1 hx.2
  have hC : ∑ x ∈ s.filter (· ∈ t), g x ≤ ∑ x ∈ t, g x :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.1 hx).2)
      (fun x hx _ => h3 x hx)
  linarith

theorem one_le_of_mem {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {M : ℕ}
    (hm : m ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 M)) (i : ι) : 1 ≤ m i :=
  (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm i)).1

theorem le_of_mem {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {M : ℕ}
    (hm : m ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 M)) (i : ι) : m i ≤ M :=
  (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm i)).2

/-- Entries `≥ 1` and product `≤ Y` put a tuple in the range of `Fsum _ _ Y`. -/
theorem mem_of_prod_le {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ} {Y : ℝ}
    (hm : ∀ i, 1 ≤ m i) (h : ((∏ i, m i : ℕ) : ℝ) ≤ Y) :
    m ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  refine ⟨hm i, ?_⟩
  have hle : m i ≤ ∏ j, m j :=
    Nat.le_of_dvd (Finset.prod_pos fun j _ => hm j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  exact hle.trans (Nat.le_floor h)

theorem term_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℕ) (y : κ → ℕ) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / d :=
  div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
    (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) hd

theorem sqrt_prod_eq {N₁ N₂ : ℕ} (h : N₁ = N₂) :
    Real.sqrt (((N₁ * N₂ : ℕ) : ℝ)) = (N₁ : ℝ) := by
  subst h; push_cast; exact Real.sqrt_mul_self (Nat.cast_nonneg _)

theorem le_sqrt_of_cond {N₁ N₂ : ℕ} {X : ℝ} (h : ((N₁ * N₂ : ℕ) : ℝ) ≤ X ∧ N₁ = N₂) :
    (N₁ : ℝ) ≤ Real.sqrt X := by
  obtain ⟨h1, rfl⟩ := h
  have hX : 0 ≤ X := le_trans (Nat.cast_nonneg _) h1
  rw [Real.le_sqrt (Nat.cast_nonneg _) hX]
  push_cast at h1; nlinarith

/-- `log (max a 3) ≤ c' log T` for `T ≥ 2` from `log a ≤ c log T`. -/
theorem log_max_three_le {a c T : ℝ} (hT : 2 ≤ T) (hc : 0 ≤ c)
    (hlog : Real.log a ≤ c * Real.log T) :
    Real.log (max a 3) ≤ (c + Real.log 3 / Real.log 2) * Real.log T := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hq : 0 ≤ Real.log 3 / Real.log 2 := div_nonneg hl3 hl2.le
  have hlT0 : 0 ≤ Real.log T := hl2.le.trans hlT
  rcases le_total a 3 with h | h
  · rw [max_eq_right h]
    have : Real.log 3 ≤ Real.log 3 / Real.log 2 * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlT hl3
    nlinarith [mul_nonneg hc hlT0]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg hq hlT0]

/-- From `S ≤ F ≤ C (log Y)^E` and `log Y ≤ c log T` to `S ≤ C' (log T)^E`. -/
theorem final_bound (E : ℕ) {C c S F Y T : ℝ} (hY : 3 ≤ Y)
    (hlog : Real.log Y ≤ c * Real.log T) (hS : S ≤ F) (hF : F ≤ C * Real.log Y ^ E) :
    S ≤ max C 0 * c ^ E * Real.log T ^ E := by
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h1 : Real.log Y ^ E ≤ (c * Real.log T) ^ E := pow_le_pow_left₀ hlY hlog E
  have h2 : C * Real.log Y ^ E ≤ max C 0 * Real.log Y ^ E :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlY _)
  have h3 : max C 0 * Real.log Y ^ E ≤ max C 0 * (c * Real.log T) ^ E :=
    mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  rw [mul_pow, ← mul_assoc] at h3
  linarith

end FinalAux

open FinalAux

/-- `RS_Lemma3_8`. -/
theorem rs38 (u : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∑ m₁ ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T ^ K⌋₊),
      ∑ m₂ ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T ^ K⌋₊),
        (if ∏ i, m₁ i = ∏ j, m₂ j ∧ ¬ ((∀ i, (m₁ i).Prime) ∧ Function.Injective m₁) then
          (∏ i, vonMangoldt (m₁ i)) * (∏ j, vonMangoldt (m₂ j)) /
            Real.sqrt (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) else 0)
        ≤ C * Real.log T ^ (2 * u - 2) := by
  obtain ⟨C, hC⟩ := Fbad_bound u
  refine ⟨max C 0 * (|(u : ℝ) * K| + Real.log 3 / Real.log 2) ^ (2 * u - 2),
    fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hTK : 0 < T ^ K := Real.rpow_pos_of_pos hT0 K
  have hlT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set Y := max ((T ^ K) ^ u) 3 with hYdef
  have hY3 : 3 ≤ Y := le_max_right _ _
  have hlog : Real.log Y ≤ (|(u : ℝ) * K| + Real.log 3 / Real.log 2) * Real.log T := by
    apply log_max_three_le hT (abs_nonneg _)
    rw [Real.log_pow, Real.log_rpow hT0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) hlT0
  -- every tuple in the range has product `≤ (T^K)^u ≤ Y`
  have hprod : ∀ m ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T ^ K⌋₊),
      ((∏ i, m i : ℕ) : ℝ) ≤ Y := by
    intro m hm
    refine le_trans ?_ (le_max_left _ _)
    push_cast
    calc ∏ i, (m i : ℝ) ≤ ∏ _i : Fin u, T ^ K :=
          Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ =>
            (Nat.cast_le.2 (le_of_mem hm i)).trans (Nat.floor_le hTK.le))
      _ = (T ^ K) ^ u := by simp
  have hsub : ∀ m ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T ^ K⌋₊),
      m ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊Y⌋₊) := fun m hm =>
    mem_of_prod_le (one_le_of_mem hm) (hprod m hm)
  refine final_bound _ hY3 hlog ?_ (hC Y hY3)
  unfold Fbad
  apply sum_le_sum_of_supp
  · intro m₁ hm₁ hm₁'
    exact absurd (hsub m₁ hm₁) hm₁'
  · intro m₁ hm₁ _
    apply sum_le_sum_of_supp
    · intro m₂ hm₂ hm₂'
      exact absurd (hsub m₂ hm₂) hm₂'
    · intro m₂ hm₂ _
      by_cases h : ∏ i, m₁ i = ∏ j, m₂ j ∧ ¬ ((∀ i, (m₁ i).Prime) ∧ Function.Injective m₁)
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, hprod m₁ hm₁, h.2⟩, sqrt_prod_eq h.1]
      · rw [ite_eq_right h]
        split_ifs
        · exact term_nonneg _ _ (Nat.cast_nonneg _)
        · exact le_rfl
    · intro y _
      split_ifs
      · exact term_nonneg _ _ (Nat.cast_nonneg _)
      · exact le_rfl
  · intro x _
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact term_nonneg _ _ (Nat.cast_nonneg _)
    · exact le_rfl

/-- `RS_Lemma3_9`. -/
theorem rs39 (r s : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∑ m₁ ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 ⌊T ^ K⌋₊),
      ∑ m₂ ∈ Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 ⌊T ^ K⌋₊),
        (if (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) ≤ T ^ K ∧ ∏ i, m₁ i = ∏ j, m₂ j then
          (∏ i, vonMangoldt (m₁ i)) * (∏ j, vonMangoldt (m₂ j)) /
            Real.sqrt (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) else 0)
        ≤ C * Real.log T ^ (if r = s then 2 * r else 2 * min r s - 2) := by
  obtain ⟨C, hC⟩ := Fsum_bound r s
  refine ⟨max C 0 * (|K| / 2 + Real.log 3 / Real.log 2) ^
    (if r = s then 2 * r else 2 * min r s - 2), fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hTK : 0 < T ^ K := Real.rpow_pos_of_pos hT0 K
  have hlT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set Y := max (Real.sqrt (T ^ K)) 3 with hYdef
  have hY3 : 3 ≤ Y := le_max_right _ _
  have hlog : Real.log Y ≤ (|K| / 2 + Real.log 3 / Real.log 2) * Real.log T := by
    apply log_max_three_le hT (by positivity)
    rw [Real.log_sqrt hTK.le, Real.log_rpow hT0]
    have := mul_le_mul_of_nonneg_right (le_abs_self K) hlT0
    linarith
  -- a non-zero term has `∏ m₁ = ∏ m₂ ≤ √(T^K) ≤ Y`
  have hcond : ∀ m₁ : Fin r → ℕ, ∀ m₂ : Fin s → ℕ,
      (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) ≤ T ^ K ∧ ∏ i, m₁ i = ∏ j, m₂ j →
      ((∏ i, m₁ i : ℕ) : ℝ) ≤ Y ∧ ((∏ j, m₂ j : ℕ) : ℝ) ≤ Y := by
    intro m₁ m₂ h
    have h1 := (le_sqrt_of_cond h).trans (le_max_left _ 3)
    exact ⟨h1, h.2 ▸ h1⟩
  refine final_bound _ hY3 hlog ?_ (hC Y hY3)
  unfold Fsum
  apply sum_le_sum_of_supp
  · intro m₁ hm₁ hm₁'
    apply Finset.sum_nonpos
    intro m₂ hm₂
    split_ifs with h
    · exact absurd (mem_of_prod_le (one_le_of_mem hm₁) (hcond m₁ m₂ h).1) hm₁'
    · exact le_rfl
  · intro m₁ hm₁ _
    apply sum_le_sum_of_supp
    · intro m₂ hm₂ hm₂'
      split_ifs with h
      · exact absurd (mem_of_prod_le (one_le_of_mem hm₂) (hcond m₁ m₂ h).2) hm₂'
      · exact le_rfl
    · intro m₂ hm₂ _
      by_cases h : (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) ≤ T ^ K ∧ ∏ i, m₁ i = ∏ j, m₂ j
      · rw [ite_eq_left h, ite_eq_left ⟨h.2, (hcond m₁ m₂ h).1⟩, sqrt_prod_eq h.2]
      · rw [ite_eq_right h]
        split_ifs
        · exact term_nonneg _ _ (Nat.cast_nonneg _)
        · exact le_rfl
    · intro y _
      split_ifs
      · exact term_nonneg _ _ (Nat.cast_nonneg _)
      · exact le_rfl
  · intro x _
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact term_nonneg _ _ (Nat.cast_nonneg _)
    · exact le_rfl

end TwistedCorrelations.Proof.RSNT
