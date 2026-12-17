/-
  **`f̃_c^{(q)} = f_c^{(q)}`** (the proposition after Proposition 5.2 in the paper), assembled
  from the expansion of the integrand and the Fourier inversion in the block variables.
-/
import LeanAI.TwistedCorrelations.Proof.P63.Expand
import LeanAI.TwistedCorrelations.Proof.P63.FourierPos
import LeanAI.TwistedCorrelations.Proof.P63.FourierZero

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P63

open RS41 P52

variable {n : ℕ}

namespace Assembly

open P52.Steps

/-! ## Linearity of `integralDeltaSum` -/

theorem integralDeltaSum_sum {c : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin c → ℝ) → ℂ}
    (hF : ∀ i ∈ s, DInt c (F i)) :
    integralDeltaSum c (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, integralDeltaSum c (F i) := by
  cases c with
  | zero => rfl
  | succ m =>
    simp only [integralDeltaSum_succ]
    exact integral_finsetSum s hF

theorem integralDeltaSum_const_mul {c : ℕ} (w : ℂ) (F : (Fin c → ℝ) → ℂ) :
    integralDeltaSum c (fun x => w * F x) = w * integralDeltaSum c F := by
  cases c with
  | zero => rfl
  | succ m =>
    simp only [integralDeltaSum_succ]
    exact integral_const_mul w _

theorem dInt_const_mul {c : ℕ} (w : ℂ) {F : (Fin c → ℝ) → ℂ} (hF : DInt c F) :
    DInt c fun x => w * F x := by
  cases c with
  | zero => trivial
  | succ m => exact Integrable.const_mul hF w

/-- A test function times the phase `e(-⟨x, v⟩)` is integrable on the hyperplane. -/
theorem dInt_mul_exp {c : ℕ} {G : (Fin c → ℝ) → ℂ} (hG : IsTest G) (x : Fin c → ℝ) :
    DInt c fun v => G v *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ))) := by
  cases c with
  | zero => trivial
  | succ m =>
    obtain ⟨h1, h2⟩ := isTest_comp_hypPt hG
    have he : Continuous fun v : Fin (m + 1) → ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ))) := by
      fun_prop
    exact (h1.continuous.mul (he.comp continuous_hypPt)).integrable_of_hasCompactSupport
      h2.mul_right

/-! ## The terms -/

/-- `φ_{𝒜,ℬ}`, written with `mSet`, `coef` and `tBlk`. -/
theorem phiAB_eq (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (A B : Finset (Fin n))
    (w : Fin n → ℝ) :
    phiAB T a b ψ A B w = ∑ FA : Finpartition A, ∑ FB : Finpartition B,
      ((muPart FA : ℂ) * (muPart FB : ℂ)) *
        ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
          coef T FA.parts mA * coef T FB.parts mB *
            fiberInt (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ w :=
  rfl

theorem tBlk_eq_tOf (T : ℝ) {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (mA : FA.parts → ℕ) (mB : FB.parts → ℕ) :
    tBlk T FA.parts FB.parts mA mB = tOf (sOf T mA mB) :=
  rfl

/-- `y ↦ e(⟨y, s⟩) Fq(y)` is integrable. -/
theorem integrable_exp_mul_Fq (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c)
    (x : Fin c → ℝ) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ) (s : Blocks FA FB → ℝ) :
    Integrable (fun y => Complex.exp (2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (s P : ℂ)) *
      Fq FA FB hc x ψ L y) (blockMeasure c FA FB) := by
  have hF : Integrable (Fq FA FB hc x ψ L) (blockMeasure c FA FB) := by
    rcases Nat.eq_zero_or_pos c with rfl | hc1
    · exact integrable_Fq_zero hn hAB FA FB hc x hψ L
    · exact integrable_Fq_pos hn hAB FA FB hc hc1 x hψ L
  refine hF.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · have : 2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (s P : ℂ) =
        ((2 * Real.pi * ∑ P, y P * s P : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

/-- One term: Fourier inversion in the block variables. -/
theorem term_eq (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c)
    (x : Fin c → ℝ) {mA : FA.parts → ℕ} {mB : FB.parts → ℕ}
    (hmA : mA ∈ mSet a FA.parts) (hmB : mB ∈ mSet b FB.parts) :
    integralDeltaSum c (fun v => fiberInt (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
        (phiShift T ((a : ℝ) / b) φ) (embedC _ hc v) *
          Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ)))) =
      ∫ y, Complex.exp (2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (sOf T mA mB P : ℂ)) *
        Fq FA FB hc x (phiShift T ((a : ℝ) / b) φ) (L T ((a : ℝ) / b)) y
          ∂(blockMeasure c FA FB) := by
  rw [tBlk_eq_tOf]
  rcases Nat.eq_zero_or_pos c with rfl | hc1
  · rw [blockFourier_zero hn hAB FA FB hc x (isTest_phiShift hφ T _) _ _
      (sum_sOf ha hb hmA hmB)]
    simp [integralDeltaSum]
  · rw [blockFourier_pos hn hAB FA FB hc hc1 x (isTest_phiShift hφ T _) _ _
      (sum_sOf ha hb hmA hmB)]

/-- The term of `(𝒜, ℬ)`. -/
theorem perAB (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) {A B : Finset (Fin n)} (hAB : Disjoint A B) {c : ℕ}
    (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ) :
    integralDeltaSum c (fun v => phiAB T a b (phiShift T ((a : ℝ) / b) φ) A B (embedC _ hc v) *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ)))) =
      ∑ FA : Finpartition A, ∑ FB : Finpartition B, (muPart FA : ℂ) * (muPart FB : ℂ) *
        ∫ y, fcIntegrand T a b φ FA FB hc x y ∂(blockMeasure c FA FB) := by
  set ψ := phiShift T ((a : ℝ) / b) φ
  have hψ : IsTest ψ := isTest_phiShift hφ T _
  set E : (Fin c → ℝ) → ℂ := fun v =>
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ)))
  have hg : ∀ (FA : Finpartition A) (FB : Finpartition B) (mA : FA.parts → ℕ)
      (mB : FB.parts → ℕ), DInt c fun v =>
        fiberInt (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ (embedC _ hc v) * E v :=
    fun FA FB mA mB => dInt_mul_exp (isTest_fiberInt hAB FA FB _ hψ hc) x
  have hfun : (fun v => phiAB T a b ψ A B (embedC _ hc v) * E v) = fun v =>
      ∑ FA : Finpartition A, ∑ FB : Finpartition B, ((muPart FA : ℂ) * (muPart FB : ℂ)) *
        ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
          coef T FA.parts mA * coef T FB.parts mB *
            (fiberInt (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ (embedC _ hc v) *
              E v) := by
    funext v
    simp only [phiAB_eq, Finset.sum_mul, mul_assoc]
  rw [hfun, integralDeltaSum_sum _ fun FA _ => dInt_sum _ fun FB _ => dInt_const_mul _ <|
    dInt_sum _ fun mA _ => dInt_sum _ fun mB _ => dInt_const_mul _ (hg FA FB mA mB)]
  refine Finset.sum_congr rfl fun FA _ => ?_
  rw [integralDeltaSum_sum _ fun FB _ => dInt_const_mul _ <|
    dInt_sum _ fun mA _ => dInt_sum _ fun mB _ => dInt_const_mul _ (hg FA FB mA mB)]
  refine Finset.sum_congr rfl fun FB _ => ?_
  rw [integralDeltaSum_const_mul, integralDeltaSum_sum _ fun mA _ =>
    dInt_sum _ fun mB _ => dInt_const_mul _ (hg FA FB mA mB)]
  congr 1
  have hint : ∀ (mA : FA.parts → ℕ) (mB : FB.parts → ℕ), Integrable (fun y =>
      Complex.exp (2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (sOf T mA mB P : ℂ)) *
        Fq FA FB hc x ψ (L T ((a : ℝ) / b)) y) (blockMeasure c FA FB) :=
    fun mA mB => integrable_exp_mul_Fq hn hAB FA FB hc x hψ _ _
  simp_rw [fcIntegrand_expand hn φ T ha hb FA FB hc x]
  rw [integral_finsetSum _ fun mA _ => integrable_finsetSum _ fun mB _ =>
    (hint mA mB).const_mul _]
  refine Finset.sum_congr rfl fun mA hmA => ?_
  rw [integralDeltaSum_sum _ fun mB _ => dInt_const_mul _ (hg FA FB mA mB),
    integral_finsetSum _ fun mB _ => (hint mA mB).const_mul _]
  refine Finset.sum_congr rfl fun mB hmB => ?_
  rw [integralDeltaSum_const_mul, integral_const_mul,
    term_eq hn hφ T ha hb hAB FA FB hc x hmA hmB]

end Assembly

/-- `f̃_c^{(q)} = f_c^{(q)}`. -/
theorem ftil_eq_fc (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (c : ℕ) (x : Fin c → ℝ) :
    ftil T a b φ c x = fc T a b φ c x := by
  unfold ftil fc
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  by_cases h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c
  · rw [dite_eq_left h, dite_eq_left h]
    exact Assembly.perAB hn hφ T ha hb h.1 h.2 x
  · rw [dite_eq_right h, dite_eq_right h]

end TwistedCorrelations.Proof.P63
