/-
  The absolute convergence of the series and integrals in the theorem: the
  `Convergence` part of `MainTheorem`, which the paper leaves implicit.
-/
import LeanAI.TwistedCorrelations.Proof.Sec2.Unr
import LeanAI.TwistedCorrelations.Proof.P63.Main
import LeanAI.TwistedCorrelations.Checks

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Conv

open RS41 P52 P52.Steps P63

variable {n : ℕ}

/-- The sum over `n`-tuples of distinct entries of the list of zeros converges absolutely:
it is a sub-sum of the sum over all `n`-tuples. -/
theorem summable_corrTerm {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) {g : Fin n → ℝ → ℂ}
    (hg : AreWeights g) {T q : ℝ} (hT : 1 < T) (hq : 0 < q) :
    Summable fun z : Fin n ↪ ZeroIndex => corrTerm T q φ g fun j => (z j).γ :=
  (summable_unr hφ hg hT hq).comp_injective Function.Embedding.coe_injective

/-- The integrand of `f_c^{(q)}(x)` is integrable in `y`: it is a finite sum of the functions
`y ↦ e(⟨y, s⟩) Fq(y)`, each of which is integrable. -/
theorem integrable_fcIntegrand (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {c : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ) :
    Integrable (fcIntegrand T a b φ FA FB hc x) (blockMeasure c FA FB) := by
  have hψ := isTest_phiShift hφ T ((a : ℝ) / b)
  refine (integrable_finsetSum (mSet a FA.parts) fun mA _ =>
    integrable_finsetSum (mSet b FB.parts) fun mB _ =>
    (Assembly.integrable_exp_mul_Fq hn hAB FA FB hc x hψ (L T ((a : ℝ) / b))
      (sOf T mA mB)).const_mul (coef T FA.parts mA * coef T FB.parts mB)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  exact (fcIntegrand_expand hn φ T ha hb FA FB hc x y).symm

/-- `u ↦ f_{m+1}^{(q)}(x(u)) W_{m+1}(x(u))` is integrable on the hyperplane: there
`f_{m+1}^{(q)} = f̃_{m+1}^{(q)}`, and `f̃ W` is a finite sum of the terms `tmAB`. -/
theorem integrable_fc_mul_W (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    Integrable fun u : Fin m → ℝ =>
      fc T a b φ (m + 1) (Fin.cons (-∑ i, u i) u) * (W (m + 1) (Fin.cons (-∑ i, u i) u) : ℂ) := by
  have hψ := isTest_phiShift hφ T ((a : ℝ) / b)
  have hD : Integrable fun u : Fin m → ℝ => ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      tmAB T a b (phiShift T ((a : ℝ) / b) φ) (m + 1) A B (hypPt u) :=
    dInt_sum (c := m + 1) _ fun A _ => dInt_sum _ fun B _ => dInt_tmAB hψ T a b (m + 1) A B
  refine hD.congr (Filter.Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [← ftil_mul_W, ftil_eq_fc hn hφ T ha hb]
  rfl

end Conv

/-- The `Convergence` part of the main theorem. -/
theorem convergence : Convergence := by
  intro n hn φ hφ g hg T hT
  refine ⟨Checks.integrable_kOf hn g hg, fun q hq => Conv.summable_corrTerm hφ hg hT hq,
    fun a b ha hb c => ⟨?_, ?_⟩⟩
  · intro A B FA FB hAB hc x
    exact Conv.integrable_fcIntegrand hn hφ T ha hb hAB FA FB hc x
  · rintro m rfl
    exact Conv.integrable_fc_mul_W hn hφ T ha hb m

end TwistedCorrelations.Proof
