/-
  The results of Rudnick and Sarnak [RS1] that the paper uses, in the form in which
  it uses them.  None of them was found in an existing Lean library.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Main
import LeanAI.TwistedCorrelations.Proof.RS31.Main
import LeanAI.TwistedCorrelations.Proof.RSNT.Final

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

/-- **[RS1, Lemma 3.1]**, in the form used here: bounds for `g_T`.

Deviation from [RS1]: the decay `|g_T(x)| ≪ (log T)/|x|` and the bound `∫ |g_T| ≪ (log T)²`
are each weaker by a factor `log T` than the sharp bounds.  They follow from two integrations
by parts and Stirling's formula for `Γ_ℝ'/Γ_ℝ`.  Every later use has a power of `T` to spare,
and the lemmas that use them carry the extra powers of `log T` explicitly.  Proved in
`RS31/Main.lean`. -/
theorem RS_Lemma3_1 {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      (∀ x, ‖gT T g x‖ ≤ C * Real.log T) ∧
      (∀ x, ‖gT T g x‖ * |x| ≤ C * Real.log T) ∧
      (∀ x, ‖gT T g x‖ * x ^ 2 ≤ C * T) ∧
      Integrable (gT T g) ∧ ∫ x, ‖gT T g x‖ ≤ C * Real.log T ^ 2 :=
  RS31.lemma31 hg hgc

/- [RS1, Lemma 3.6] (`RS_Lemma3_6`) is in `RS36/Main.lean`: its proof uses the integrals over
the hyperplane of Section 3, which come after this file. -/

/-- **[RS1, Lemma 3.8]**, as used in the proof of Lemma 5.1 [LemmaMT.1]: in
`Σ_{m₁ ⋯ m_u = m'₁ ⋯ m'_u} ∏ Λ(m_i)Λ(m'_i)/√(m_i m'_i)`, the tuples that are not `u` distinct
primes contribute `≪ (log T)^{2u-2}`. -/
theorem RS_Lemma3_8 (u : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∑ m₁ ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T ^ K⌋₊),
      ∑ m₂ ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T ^ K⌋₊),
        (if ∏ i, m₁ i = ∏ j, m₂ j ∧ ¬ ((∀ i, (m₁ i).Prime) ∧ Function.Injective m₁) then
          (∏ i, vonMangoldt (m₁ i)) * (∏ j, vonMangoldt (m₂ j)) /
            Real.sqrt (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) else 0)
        ≤ C * Real.log T ^ (2 * u - 2) :=
  RSNT.rs38 u K

/-- **[RS1, Lemma 3.9]**, the bound (2apr.3). -/
theorem RS_Lemma3_9 (r s : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
      ∑ m₁ ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 ⌊T ^ K⌋₊),
      ∑ m₂ ∈ Fintype.piFinset (fun _ : Fin s => Finset.Icc 1 ⌊T ^ K⌋₊),
        (if (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) ≤ T ^ K ∧ ∏ i, m₁ i = ∏ j, m₂ j then
          (∏ i, vonMangoldt (m₁ i)) * (∏ j, vonMangoldt (m₂ j)) /
            Real.sqrt (((∏ i, m₁ i) * ∏ j, m₂ j : ℕ) : ℝ) else 0)
        ≤ C * Real.log T ^ (if r = s then 2 * r else 2 * min r s - 2) :=
  RSNT.rs39 r s K

/-- **[RS1, Theorem 4.1]**, in the form used in the proof of Proposition 6.2 [prop:5.2]: for
`χ ∈ C_c^∞(ℝᶜ)` supported in `K(σ)` with `σ < 2`,
`Σ_{F ∈ Π_c} μ(F) Σ_{pairs} ∫ |y₁ ⋯ y_u| χ_F(Z(y)) dy = ∫ W_c(x) δ((x₁+⋯+x_c)/c) f_χ(x) dx`,
where `f_χ` is obtained from `χ` by (30mar.1).  The left side is the main term of
Proposition 5.2 with `a = b = 1`, which does not depend on `T`. -/
theorem RS_Theorem4_1 {c : ℕ} (hc : 0 < c) {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) {σ : ℝ}
    (hσ : σ < 2) (hs : SuppIn σ χ) (T : ℝ) :
    ∑ F : Finpartition (Finset.univ : Finset (Fin c)), (muPart F : ℂ) * MP T 1 1 (pushF F χ) =
      integralDeltaMean c fun x => (W c x : ℂ) * fOf χ fun i => (x i : ℂ) :=
  RS41.theorem41 hc hχ hσ hs T

end TwistedCorrelations.Proof
