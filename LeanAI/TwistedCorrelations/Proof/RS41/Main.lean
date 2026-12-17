/-
  [RS1, Theorem 4.1], assembled from the pieces in this folder.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Kac
import LeanAI.TwistedCorrelations.Proof.RS41.Fourier
import LeanAI.TwistedCorrelations.Proof.RS41.Cycles
import LeanAI.TwistedCorrelations.Proof.RS41.Pairs
import LeanAI.TwistedCorrelations.Proof.RS41.RegroupL
import LeanAI.TwistedCorrelations.Proof.RS41.RegroupR

open scoped BigOperators

noncomputable section

namespace TwistedCorrelations.Proof.RS41

/-- **[RS1, Theorem 4.1]**: for `χ ∈ C_c^∞(ℝᶜ)` supported in `Σ|ξ_j| ≤ σ < 2`,
`Σ_F μ(F) Σ_{matchings} ∫ |y₁ ⋯ y_u| χ_F(Z(y)) dy = ∫ W_c(x) δ((x₁+⋯+x_c)/c) f_χ(x) dx`. -/
theorem theorem41 {c : ℕ} (hc : 0 < c) {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) {σ : ℝ}
    (hσ : σ < 2) (hs : SuppIn σ χ) (T : ℝ) :
    ∑ F : Partn c, (muPart F : ℂ) * MP T 1 1 (pushF F χ) =
      integralDeltaMean c fun x => (W c x : ℂ) * fOf χ fun i => (x i : ℂ) := by
  calc ∑ F : Partn c, (muPart F : ℂ) * MP T 1 1 (pushF F χ)
      = ∑ F : Partn c, (muPart F : ℂ) *
          ∑ G ∈ pairings F, subInt G (fun u => (pw F G u : ℂ)) χ := by
        simp_rw [MP_one_pushF hχ]
    _ = ∑ G : Partn c, subInt G (fun u => ∏ Q ∈ G.parts, (Xloc Q u : ℂ)) χ := regroupL hχ
    _ = ∑ G : Partn c, subInt G (fun u => ∏ Q ∈ G.parts, (Yloc Q u : ℂ)) χ := by
        refine Finset.sum_congr rfl fun G _ => subInt_congr fun z hz => ?_
        refine Finset.prod_congr rfl fun Q hQ => ?_
        have hsupp := hs _ hz
        rw [Yloc_eq_Xloc (Finpartition.nonempty_of_mem_parts _ hQ) (bsum_embG G z hQ)]
        calc ∑ ℓ ∈ Q, |embG G z ℓ| ≤ ∑ ℓ, |embG G z ℓ| :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
          _ ≤ σ := hsupp
          _ < 2 := hσ
    _ = ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          subInt (orb σ) (fun u => (rho σ u : ℂ)) χ := (regroupR hχ).symm
    _ = ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : ℂ) * Jσ σ χ := by
        simp_rw [J_eq_subInt hχ]
    _ = _ := (rhs_expand hc hχ).symm

end TwistedCorrelations.Proof.RS41
