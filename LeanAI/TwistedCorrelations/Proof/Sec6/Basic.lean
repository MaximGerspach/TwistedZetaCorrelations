/-
  Small facts used in Section 6 of the paper and in the assembly of parts (i)–(iii).
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

/-- (K4) for `n` implies (K4) for every `ν ≤ n`. -/
theorem K4_mono {ν n : ℕ} (h : ν ≤ n) {T q δ : ℝ} (hK : K4 n T q δ) : K4 ν T q δ :=
  fun M N hM hN hω hNT => hK M N hM hN (hω.trans h) hNT

/-- `(log T)^K ≤ T^ε` for large `T`. -/
theorem log_pow_le_rpow (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ : ℝ, ∀ T, T₁ ≤ T → Real.log T ^ K ≤ T ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (K : ℝ) hε).bound one_pos
  rw [Filter.eventually_atTop] at h
  obtain ⟨T₁, hT₁⟩ := h
  refine ⟨max T₁ 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_of_max_le_right hT
  have h1 := hT₁ T (le_of_max_le_left hT)
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul, Real.rpow_natCast] at h1
  exact h1

/-- (K1) in the form used in the proof. -/
theorem suppIn_of_K1 {n : ℕ} {T q σ : ℝ} {φ : (Fin n → ℝ) → ℂ} (h : K1 T q φ σ) :
    SuppIn σ (phiShift T q φ) :=
  fun _ hξ => h (subset_tsupport _ hξ)

theorem card_parts_le {n : ℕ} (F : Partn n) : F.parts.card ≤ n := by
  simpa using F.card_parts_le_card

theorem card_parts_pos {n : ℕ} (hn : 0 < n) (F : Partn n) : 0 < F.parts.card := by
  refine Finset.card_pos.2 (F.parts_nonempty ?_)
  rw [Finset.bot_eq_empty]
  exact (Finset.univ_nonempty_iff.2 ⟨(⟨0, hn⟩ : Fin n)⟩).ne_empty

/-- One estimate for each set partition gives an estimate for their sum against weights:
the constants are combined over the finitely many partitions. -/
theorem sum_partitions_bound {n : ℕ} {α : Type*} (H : ℝ → α → Prop) (B : ℝ → α → ℝ)
    (hB : ∀ T x, H T x → 0 ≤ B T x) (u : Partn n → ℝ → α → ℂ) (w : Partn n → ℂ)
    (h : ∀ F, ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ x, H T x → ‖u F T x‖ ≤ C * B T x) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ x, H T x → ‖∑ F, w F * u F T x‖ ≤ C * B T x := by
  choose C T₀ hC using h
  refine ⟨∑ F, ‖w F‖ * |C F|, ∑ F, |T₀ F|, fun T hT x hx => ?_⟩
  calc ‖∑ F, w F * u F T x‖ ≤ ∑ F, ‖w F‖ * ‖u F T x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ ∑ F, ‖w F‖ * (|C F| * B T x) := by
        gcongr with F
        have hT' : T₀ F ≤ T := (le_abs_self _).trans
          ((Finset.single_le_sum (fun F _ => abs_nonneg (T₀ F)) (Finset.mem_univ F)).trans hT)
        exact (hC F T hT' x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hB T x hx))
    _ = (∑ F, ‖w F‖ * |C F|) * B T x := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun F _ => by ring

/-- `q = a/b > 0`. -/
theorem div_pos_of_le {a b : ℕ} (hb : 0 < b) (hba : b ≤ a) : (0 : ℝ) < (a : ℝ) / b := by
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 : (0 : ℝ) < a := by exact_mod_cast lt_of_lt_of_le hb hba
  positivity

/-- `T^{1-α} (log T)^K ≤ |C|`-multiples: the arithmetic of absorbing a power of `log T`. -/
theorem absorb {C T s α β : ℝ} {K : ℕ} (hT : 0 < T) (hs : 0 ≤ s) (hlog : Real.log T ^ K ≤ T ^ β)
    (hlog0 : 0 ≤ Real.log T) :
    C * (T ^ (1 - α) / s * Real.log T ^ K) ≤ |C| * (T ^ (1 - α + β) / s) := by
  have hX : 0 ≤ T ^ (1 - α) / s * Real.log T ^ K := by positivity
  calc C * (T ^ (1 - α) / s * Real.log T ^ K) ≤ |C| * (T ^ (1 - α) / s * Real.log T ^ K) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) hX
    _ ≤ |C| * (T ^ (1 - α) / s * T ^ β) := by gcongr
    _ = |C| * (T ^ (1 - α + β) / s) := by
        rw [Real.rpow_add hT]; ring

end TwistedCorrelations.Proof
