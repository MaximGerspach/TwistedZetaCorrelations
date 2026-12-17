/-
  Section 6 of the paper: moving to distinct zeros, and the proofs of parts
  (i), (ii) and (iii) of the main theorem.
-/
import LeanAI.TwistedCorrelations.Proof.MainTerm
import LeanAI.TwistedCorrelations.Proof.Convergence
import LeanAI.TwistedCorrelations.Proof.P52.Main
import LeanAI.TwistedCorrelations.Proof.P63.Main
import LeanAI.TwistedCorrelations.Proof.Sec6.Mobius
import LeanAI.TwistedCorrelations.Proof.Sec6.PropCF

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

/-- The identity behind **Proposition 6.2** [prop:5.2]: summing the main terms of
Proposition 6.1 against `μ(F)` and applying [RS1, Theorem 4.1] and Parseval's identity
gives the main term with the functions `f̃_c^{(q)}` of (23oct.1). -/
theorem prop52_identity {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) {T : ℝ}
    (hT : 1 < T) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) {σ : ℝ}
    (hσ : σ < 2) (hs : SuppIn σ (phiShift T ((a : ℝ) / b) φ)) :
    ∑ F : Partn n, (muPart F : ℂ) * MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ)) =
      ∑ c ∈ Finset.range (n + 1), integralDeltaMean c fun x => ftil T a b φ c x * (W c x : ℂ) :=
  P52.prop52 hφ T a b hσ hs

/-- **Proposition 6.3**: `f̃_c^{(q)} = f_c^{(q)}`. -/
theorem ftil_eq_fc {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) {T : ℝ}
    (hT : 1 < T) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (c : ℕ)
    (x : Fin c → ℝ) :
    ftil T a b φ c x = fc T a b φ c x :=
  P63.ftil_eq_fc hn hφ T ha hb c x

/-! ### Assembly of the three parts -/

/-- **Theorem 1.2 (ii)**: from Möbius inversion, (19nov.1) and Corollary 3.6 [CorOmega>n]
applied with `ν` in place of `n`, as in the paper. -/
theorem partII : PartII := by
  intro n hn δ hδ φ hφ g hg κ hκ
  let H : ℝ → ℕ × ℕ × ℝ → Prop := fun T x =>
    2 ≤ T ∧ 0 < x.2.1 ∧ x.2.1 ≤ x.1 ∧ Nat.Coprime x.1 x.2.1 ∧ 0 < x.2.2 ∧
      K1 T ((x.1 : ℝ) / x.2.1) φ x.2.2 ∧ K2 T x.1 x.2.1 δ x.2.2 ∧
      (x.1 : ℝ) * x.2.1 ≤ κ * T ^ x.2.2 ∧ n < numPrimeFactors x.1 + numPrimeFactors x.2.1
  let B : ℝ → ℕ × ℕ × ℝ → ℝ := fun T x => T ^ (1 - δ / 4) / Real.sqrt ((x.1 : ℝ) * x.2.1)
  have hB : ∀ T x, H T x → 0 ≤ B T x := fun T x hx => by
    have : (0 : ℝ) ≤ T := by linarith [hx.1]
    positivity
  have hF : ∀ F : Partn n, ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ x, H T x →
      ‖CF T ((x.1 : ℝ) / x.2.1) φ g F‖ ≤ C * B T x := by
    intro F
    obtain ⟨M, hM⟩ := tame_pushF hφ F
    obtain ⟨C, T₀, hC⟩ := CorOmega_gt_n (card_parts_pos hn F) (areWeights_gF hg F) hδ hκ M
    obtain ⟨T₁, hT₁⟩ := log_pow_le_rpow (F.parts.card + 2) (show 0 < δ / 12 by positivity)
    refine ⟨|C|, max T₀ T₁, fun T hT x hx => ?_⟩
    obtain ⟨a, b, σ⟩ := x
    obtain ⟨hT2, hb, hba, hcop, hσ, hK1, hK2, hab, hω⟩ := hx
    have hT0 : 0 < T := by linarith
    rw [CF_eq_Cpsi hn hφ hg (by linarith) (div_pos_of_le hb hba) F]
    refine (hC T (le_of_max_le_left hT) _ (hM T _) a b σ ⟨hb, hba, hcop, hσ, hK2, hab⟩
      (suppIn_pushF (suppIn_of_K1 hK1) F) (lt_of_le_of_lt (card_parts_le F) hω)).trans ?_
    refine (absorb hT0 (Real.sqrt_nonneg _) (hT₁ T (le_of_max_le_right hT))
      (Real.log_nonneg (by linarith))).trans (le_of_eq ?_)
    simp only [B]
    congr 3
    ring
  obtain ⟨C, T₀, hC⟩ := sum_partitions_bound H B hB
    (fun F T x => CF T ((x.1 : ℝ) / x.2.1) φ g F) (fun F => (muPart F : ℂ)) hF
  refine ⟨C, max T₀ 2, fun T hT a b hb hba hcop σ hσ hK1 hK2 hab hω => ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  rw [mobius T _ φ g (summable_unr hφ hg (by linarith) (div_pos_of_le hb hba))]
  exact hC T (le_of_max_le_left hT) (a, b, σ) ⟨hT2, hb, hba, hcop, hσ, hK1, hK2, hab, hω⟩

/-- **Theorem 1.2 (iii)**: from Möbius inversion, (19nov.1) and Proposition 3.8 [Prop3.1++Irr]
applied with `ν` in place of `n`, as in the paper. -/
theorem partIII : PartIII := by
  intro n hn δ hδ φ hφ g hg
  let H : ℝ → ℝ × ℝ → Prop := fun T x =>
    2 ≤ T ∧ 1 ≤ x.1 ∧ Irrational x.1 ∧ 0 < x.2 ∧ K1 T x.1 φ x.2 ∧ K3 T x.1 δ x.2 ∧
      K4 n T x.1 δ
  let B : ℝ → ℝ × ℝ → ℝ := fun T x => T ^ (1 - δ / 8) / Real.sqrt x.1
  have hB : ∀ T x, H T x → 0 ≤ B T x := fun T x hx => by
    have : (0 : ℝ) ≤ T := by linarith [hx.1]
    positivity
  have hF : ∀ F : Partn n, ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ x, H T x →
      ‖CF T x.1 φ g F‖ ≤ C * B T x := by
    intro F
    obtain ⟨M, hM⟩ := tame_pushF hφ F
    obtain ⟨C, T₀, hC⟩ := Prop3_1ppIrr (card_parts_pos hn F) (areWeights_gF hg F) hδ M
    obtain ⟨T₁, hT₁⟩ := log_pow_le_rpow (F.parts.card + 3) (show 0 < δ / 24 by positivity)
    refine ⟨|C|, max T₀ T₁, fun T hT x hx => ?_⟩
    obtain ⟨q, σ⟩ := x
    obtain ⟨hT2, hq, hirr, hσ, hK1, hK3, hK4⟩ := hx
    have hT0 : 0 < T := by linarith
    rw [CF_eq_Cpsi hn hφ hg (by linarith) (by linarith) F]
    have h1 := hC T (le_of_max_le_left hT) _ (hM T _) q hq hirr σ hσ hK3
      (K4_mono (card_parts_le F) hK4) (suppIn_pushF (suppIn_of_K1 hK1) F)
    have h2 : C * (T ^ (1 - δ / 6) * Real.log T ^ (F.parts.card + 3) / Real.sqrt q) =
        C * (T ^ (1 - δ / 6) / Real.sqrt q * Real.log T ^ (F.parts.card + 3)) := by ring
    rw [h2] at h1
    refine h1.trans ((absorb hT0 (Real.sqrt_nonneg _) (hT₁ T (le_of_max_le_right hT))
      (Real.log_nonneg (by linarith))).trans (le_of_eq ?_))
    simp only [B]
    congr 3
    ring
  obtain ⟨C, T₀, hC⟩ := sum_partitions_bound H B hB
    (fun F T x => CF T x.1 φ g F) (fun F => (muPart F : ℂ)) hF
  refine ⟨C, max T₀ 2, fun T hT q hq hirr σ hσ hK1 hK3 hK4 => ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  rw [mobius T q φ g (summable_unr hφ hg (by linarith) (by linarith))]
  exact hC T (le_of_max_le_left hT) (q, σ) ⟨hT2, hq, hirr, hσ, hK1, hK3, hK4⟩

/-- **Theorem 1.2 (i)**: Möbius inversion, Proposition 6.1 [PropC_F] for every partition,
and Proposition 6.2 [prop:5.2] together with `f̃_c = f_c` (Proposition 6.3), as in the paper. -/
theorem partI : PartI := by
  intro n hn δ hδ φ hφ g hg κ hκ
  obtain ⟨C, T₀, hC⟩ := PropC_F hn hδ hφ hg hκ
  refine ⟨(∑ F : Partn n, ‖(muPart F : ℂ)‖) * |C|, max T₀ 2,
    fun T hT a b hb hba hcop σ hσ hK1 hK2 hab hω => ?_⟩
  have hT2 : 2 ≤ T := le_of_max_le_right hT
  have hT1 : 1 < T := by linarith
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hσ2 : σ < 2 := by
    have h1 : (1 : ℝ) ≤ (a : ℝ) * b := by
      have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha.ne' hb.ne')
      exact_mod_cast this
    have h2 : 0 ≤ Real.log ((a : ℝ) * b) / Real.log T :=
      div_nonneg (Real.log_nonneg h1) hlogT.le
    have := hK2
    unfold K2 at this
    linarith
  have hfc : ∀ c (x : Fin c → ℝ), fc T a b φ c x = ftil T a b φ c x :=
    fun c x => (ftil_eq_fc hn hφ hT1 ha hb hcop c x).symm
  have hmain : mainTerm T a b φ g = (N T : ℂ) * kOf g / (Real.sqrt ((a : ℝ) * b) : ℂ) *
      ∑ F : Partn n, (muPart F : ℂ) * MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ)) := by
    unfold mainTerm
    simp_rw [hfc]
    rw [prop52_identity hn hφ hT1 ha hb hcop hσ2 (suppIn_of_K1 hK1)]
  have herr : 0 ≤ errI T a b := by
    unfold errI
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => div_nonneg ?_ hlogT.le)
    exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  rw [mobius T _ φ g (summable_unr hφ hg hT1 (div_pos_of_le hb hba)), hmain, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ F : Partn n, (muPart F : ℂ) * CF T ((a : ℝ) / b) φ g F -
      (N T : ℂ) * kOf g / (Real.sqrt ((a : ℝ) * b) : ℂ) *
        ((muPart F : ℂ) * MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ))) =
      (muPart F : ℂ) * (CF T ((a : ℝ) / b) φ g F - (N T : ℂ) * kOf g /
        (Real.sqrt ((a : ℝ) * b) : ℂ) * MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ))) :=
    fun F => by ring
  simp_rw [hterm]
  change _ ≤ _ * errI T a b
  calc _ ≤ ∑ F : Partn n, ‖(muPart F : ℂ)‖ * ‖CF T ((a : ℝ) / b) φ g F - (N T : ℂ) * kOf g /
        (Real.sqrt ((a : ℝ) * b) : ℂ) * MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ))‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul]
    _ ≤ ∑ F : Partn n, ‖(muPart F : ℂ)‖ * (|C| * errI T a b) := by
        gcongr with F
        exact (hC T (le_of_max_le_left hT) a b σ ⟨hb, hba, hcop, hσ, hK2, hab⟩ hK1 hω F).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) herr)
    _ = (∑ F : Partn n, ‖(muPart F : ℂ)‖) * |C| * errI T a b := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun F _ => by ring

end TwistedCorrelations.Proof
