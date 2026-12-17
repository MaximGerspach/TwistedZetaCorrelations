/-
  Definitions for the proof of `f̃_c^{(q)} = f_c^{(q)}` (`ftil_eq_fc` in `Distinct.lean`; the
  proposition after Proposition 5.2 in the paper).

  The proof follows the paper.  In `f_c^{(q)}` the Dirichlet convolutions are expanded, so that
  the integrand in `y` becomes a finite sum over the factorisations `m` of terms
  `e(⟨y, s(m)⟩) (f q^{(·)})(z(y,x))`, where `s(m)` collects the numbers `∓log m_P / log T`;
  and `(f q^{(·)})(z) = ∫_{Σ w = -L} φ^{(q)}(w) e(-⟨z, w⟩) dw`.  The paper's
  `δ(v) = ∫ e(± y v) dy` is Fourier inversion in the block variables: integrating over `y`
  yields the integral of `φ^{(q)}` over the subspace where every block sum is prescribed,
  which is the summand of `f̃_c^{(q)}`.  For `c = 0` the variable of one block is fixed at `0`
  (the normalisation in `f_0^{(q)}`) and the same argument runs with one block fewer.
-/
import LeanAI.TwistedCorrelations.Proof.P52.Main

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P63

open RS41 P52

variable {n : ℕ}

/-- The prescribed block sums `s(m)`: `-log m_A / log T` on a block `A` of `F_𝒜` and
`log m_B / log T` on a block `B` of `F_ℬ`. -/
def sOf {A B : Finset (Fin n)} {FA : Finpartition A} {FB : Finpartition B} (T : ℝ)
    (mA : FA.parts → ℕ) (mB : FB.parts → ℕ) : Blocks FA FB → ℝ :=
  Sum.elim (fun P => -(Real.log (mA P) / Real.log T)) (fun P => Real.log (mB P) / Real.log T)

/-- Block sums indexed by the blocks themselves, as `fiberInt` wants them (`0` off the
blocks). -/
def tOf {A B : Finset (Fin n)} {FA : Finpartition A} {FB : Finpartition B}
    (s : Blocks FA FB → ℝ) (P : Finset (Fin n)) : ℝ :=
  if h : P ∈ FA.parts then s (Sum.inl ⟨P, h⟩)
  else if h' : P ∈ FB.parts then s (Sum.inr ⟨P, h'⟩) else 0

/-- `∫_{Σ w = -L} ψ(w) e(-⟨z(y,x), w⟩) dw`; for `ψ = φ^{(q)}` this is `(f q^{(·)})(z(y,x))`. -/
def Fq {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) {c : ℕ}
    (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ) (ψ : (Fin n → ℝ) → ℂ) (L : ℝ)
    (y : Blocks FA FB → ℝ) : ℂ :=
  intDelta n L fun w => ψ w *
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ ℓ, (zPoint FA FB hc y x ℓ : ℂ) * (w ℓ : ℂ)))

end TwistedCorrelations.Proof.P63
