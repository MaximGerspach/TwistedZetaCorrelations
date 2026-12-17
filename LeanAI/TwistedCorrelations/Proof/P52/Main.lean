/-
  **Proposition 5.2** [prop:5.2], the identity part: assembled from the steps in this folder.
-/
import LeanAI.TwistedCorrelations.Proof.P52.PairsAB
import LeanAI.TwistedCorrelations.Proof.P52.Regroup
import LeanAI.TwistedCorrelations.Proof.P52.Steps

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

/-- The identity of Proposition 5.2: the main terms of Proposition 6.1, summed against
`μ(F)`, give the main term with the functions `f̃_c^{(q)}` of (23oct.1).  It needs neither
`T > 1` nor any condition on `a` and `b`: it is an identity of finite sums of integrals. -/
theorem prop52 {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ) (a b : ℕ) {σ : ℝ}
    (hσ : σ < 2) (hs : SuppIn σ (phiShift T ((a : ℝ) / b) φ)) :
    ∑ F : Partn n, (muPart F : ℂ) * MP T a b (pushF F (phiShift T ((a : ℝ) / b) φ)) =
      ∑ c ∈ Finset.range (n + 1), integralDeltaMean c fun x => ftil T a b φ c x * (W c x : ℂ) := by
  have hψ := isTest_phiShift hφ T ((a : ℝ) / b)
  simp_rw [MP_pushF_blocks hψ]
  rw [regroup52, ← final_regroup hφ T a b]
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  split_ifs with hAB
  · rw [perAB hψ T a b hAB]
    exact rs41_all (isTest_chiAB hψ T a b hAB) hσ (suppIn_chiAB hs T a b hAB) T
  · rfl

end TwistedCorrelations.Proof.P52
