/-
  Corollaries 1.3, 1.4: linearity of `Φ_c` on test functions.

  `fOf` and `integralDeltaMean` are integrals; on test functions all the integrands involved are
  integrable (`P52.Steps.dInt_fOf_mul_W`, `P52.Steps.integralDeltaMean_sum`), so `Φ_c` is linear.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor

namespace PhiLinAux

open P52 P52.Steps P63.Assembly RS41

theorem fOf_sum {c : ℕ} {ι : Type*} (s : Finset ι) {χ : ι → (Fin c → ℝ) → ℂ}
    (hχ : ∀ i ∈ s, IsTest (χ i)) (x : Fin c → ℝ) :
    fOf (fun v => ∑ i ∈ s, χ i v) (fun j => (x j : ℂ)) =
      ∑ i ∈ s, fOf (χ i) (fun j => (x j : ℂ)) := by
  unfold fOf
  simp only [Finset.sum_mul]
  exact integralDeltaSum_sum s fun i hi => dInt_mul_exp (hχ i hi) x

theorem fOf_const_mul {c : ℕ} (k : ℂ) (χ : (Fin c → ℝ) → ℂ) (x : Fin c → ℂ) :
    fOf (fun v => k * χ v) x = k * fOf χ x := by
  unfold fOf
  simp only [mul_assoc]
  exact integralDeltaSum_const_mul k _

theorem fOf_sub {c : ℕ} {χ₁ χ₂ : (Fin c → ℝ) → ℂ} (h₁ : IsTest χ₁) (h₂ : IsTest χ₂)
    (x : Fin c → ℝ) :
    fOf (fun v => χ₁ v - χ₂ v) (fun j => (x j : ℂ)) =
      fOf χ₁ (fun j => (x j : ℂ)) - fOf χ₂ (fun j => (x j : ℂ)) := by
  unfold fOf
  cases c with
  | zero => simp only [integralDeltaSum, sub_mul]
  | succ m =>
    simp only [integralDeltaSum_succ, sub_mul]
    exact integral_sub (dInt_mul_exp h₁ x) (dInt_mul_exp h₂ x)

theorem integralDeltaMean_const_mul {c : ℕ} (k : ℂ) (F : (Fin c → ℝ) → ℂ) :
    integralDeltaMean c (fun x => k * F x) = k * integralDeltaMean c F := by
  cases c with
  | zero => rfl
  | succ m =>
    simp only [integralDeltaMean]
    rw [integralDeltaSum_const_mul]
    ring

theorem integralDeltaMean_sub {c : ℕ} {F G : (Fin c → ℝ) → ℂ} (hF : DInt c F)
    (hG : DInt c G) :
    integralDeltaMean c (fun x => F x - G x) = integralDeltaMean c F - integralDeltaMean c G := by
  cases c with
  | zero => rfl
  | succ m =>
    simp only [integralDeltaMean, integralDeltaSum_succ]
    rw [integral_sub hF hG, mul_sub]

end PhiLinAux

open PhiLinAux P52.Steps

theorem phi_sum {c : ℕ} {ι : Type*} (s : Finset ι) {χ : ι → (Fin c → ℝ) → ℂ}
    (hχ : ∀ i ∈ s, IsTest (χ i)) :
    Phi c (fun v => ∑ i ∈ s, χ i v) = ∑ i ∈ s, Phi c (χ i) := by
  unfold Phi
  have h : (fun x : Fin c → ℝ =>
      fOf (fun v => ∑ i ∈ s, χ i v) (fun j => (x j : ℂ)) * (W c x : ℂ)) =
      fun x => ∑ i ∈ s, fOf (χ i) (fun j => (x j : ℂ)) * (W c x : ℂ) := by
    funext x
    rw [fOf_sum s hχ x, Finset.sum_mul]
  rw [h]
  exact integralDeltaMean_sum s fun i hi => dInt_fOf_mul_W (hχ i hi)

theorem phi_const_mul {c : ℕ} (k : ℂ) (χ : (Fin c → ℝ) → ℂ) :
    Phi c (fun v => k * χ v) = k * Phi c χ := by
  unfold Phi
  simp only [fOf_const_mul, mul_assoc]
  exact integralDeltaMean_const_mul k _

theorem phi_sub {c : ℕ} {χ₁ χ₂ : (Fin c → ℝ) → ℂ} (h₁ : IsTest χ₁) (h₂ : IsTest χ₂) :
    Phi c (fun v => χ₁ v - χ₂ v) = Phi c χ₁ - Phi c χ₂ := by
  unfold Phi
  simp only [fOf_sub h₁ h₂, sub_mul]
  exact integralDeltaMean_sub (dInt_fOf_mul_W h₁) (dInt_fOf_mul_W h₂)

end TwistedCorrelations.Proof.Cor
