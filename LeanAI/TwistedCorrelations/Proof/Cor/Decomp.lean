/-
  Corollaries 1.3, 1.4: the main term of Theorem 1.2 written with `Φ_c`.

  By `P63.ftil_eq_fc`, `f_c = f̃_c`; by `P52.Steps.ftil_mul_W` and `P52.Steps.tmAB_self`,
  `f̃_c W_c = Σ_{𝒜,ℬ} f_{χ_{𝒜,ℬ}} W_c`, and `χ_{𝒜,ℬ}` (`P52.chiAB_eq`) is a finite combination of
  the test functions `chiS (F_𝒜 ∪ F_ℬ) t(m) φ^{(q)}` (`P52.isTest_fiberInt`).  Then `Φ_c` is linear
  (`Cor.phi_sum`, `Cor.phi_const_mul`).
-/
import LeanAI.TwistedCorrelations.Proof.Cor.PhiLin

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor

open P52

namespace DecompAux

open P52.Steps

/-- `Φ(φ_{𝒜,ℬ})`, expanded by linearity. -/
theorem phi_chiAB {n : ℕ} {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    Phi _ (chiAB T a b ψ A B) =
      ∑ FA : Finpartition A, ∑ FB : Finpartition B, (muPart FA : ℂ) * (muPart FB : ℂ) *
        ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
          coef T FA.parts mA * coef T FB.parts mB *
            Phi _ (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ ((A ∪ B)ᶜ)
              rfl) := by
  rw [chiAB_eq, phi_sum _ fun FA _ => isTest_sum _ fun FB _ => isTest_const_mul _ <|
    isTest_sum _ fun mA _ => isTest_sum _ fun mB _ => isTest_const_mul _ <|
      isTest_fiberInt hAB FA FB _ hψ rfl]
  refine Finset.sum_congr rfl fun FA _ => ?_
  rw [phi_sum _ fun FB _ => isTest_const_mul _ <|
    isTest_sum _ fun mA _ => isTest_sum _ fun mB _ => isTest_const_mul _ <|
      isTest_fiberInt hAB FA FB _ hψ rfl]
  refine Finset.sum_congr rfl fun FB _ => ?_
  rw [phi_const_mul, phi_sum _ fun mA _ => isTest_sum _ fun mB _ => isTest_const_mul _ <|
      isTest_fiberInt hAB FA FB _ hψ rfl]
  congr 1
  refine Finset.sum_congr rfl fun mA _ => ?_
  rw [phi_sum _ fun mB _ => isTest_const_mul _ <| isTest_fiberInt hAB FA FB _ hψ rfl]
  refine Finset.sum_congr rfl fun mB _ => ?_
  rw [phi_const_mul]
  rfl

/-- The term of `(𝒜, ℬ)`. -/
theorem dMean_tmAB {n : ℕ} {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ) (c : ℕ)
    (A B : Finset (Fin n)) :
    integralDeltaMean c (tmAB T a b ψ c A B) =
      if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
        ∑ FA : Finpartition A, ∑ FB : Finpartition B, (muPart FA : ℂ) * (muPart FB : ℂ) *
          ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
            coef T FA.parts mA * coef T FB.parts mB *
              Phi c (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ ((A ∪ B)ᶜ)
                h.2)
      else 0 := by
  by_cases h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c
  · rw [dite_eq_left h]
    obtain ⟨hAB, rfl⟩ := h
    rw [tmAB_self T a b ψ hAB]
    exact phi_chiAB hψ T a b hAB
  · rw [dite_eq_right h, tmAB_eq_zero T a b ψ h]
    exact integralDeltaMean_zero c

end DecompAux

open DecompAux P52.Steps

theorem decomp {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    ∑ c ∈ Finset.range (n + 1), integralDeltaMean c (fun x => fc T a b φ c x * (W c x : ℂ)) =
      Dsum T a b φ := by
  unfold Dsum
  refine Finset.sum_congr rfl fun c _ => ?_
  have hψ := isTest_phiShift hφ T ((a : ℝ) / b)
  have hfun : (fun x => fc T a b φ c x * (W c x : ℂ)) = fun x =>
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        tmAB T a b (phiShift T ((a : ℝ) / b) φ) c A B x := by
    funext x
    rw [← P63.ftil_eq_fc hn hφ T ha hb, ftil_mul_W]
  rw [hfun, integralDeltaMean_sum _ fun A _ => dInt_sum _ fun B _ => dInt_tmAB hψ T a b c A B]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [integralDeltaMean_sum _ fun B _ => dInt_tmAB hψ T a b c A B]
  refine Finset.sum_congr rfl fun B _ => ?_
  exact dMean_tmAB hψ T a b c A B

end TwistedCorrelations.Proof.Cor
