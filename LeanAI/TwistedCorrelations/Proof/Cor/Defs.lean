/-
  Corollaries 1.3 and 1.4: shared definitions.

  The proofs work with the form `f̃_c` of `f_c` (`ftil_eq_fc`): the main term of Theorem 1.2 is a
  finite combination of the integrals `Φ_c(χ) = ∫ f_χ(x) W_c(x) δ((x₁+⋯+x_c)/c) dx` of the
  transforms `f_χ` (30mar.1) of test functions `χ` on `ℝᶜ`, where `χ` is `φ^{(q)}` integrated over
  the coordinates of the blocks with prescribed block sums (`chiS`).  In this form the phases of
  `Λ_y` and `q^{(z)}` are shifts of `φ` and of the block sums.
-/
import LeanAI.TwistedCorrelations.Corollaries
import LeanAI.TwistedCorrelations.Proof.Main

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Cor

open P52

/-- `Φ_c(χ) = ∫_{ℝᶜ} f_χ(x) W_c(x) δ((x₁+⋯+x_c)/c) dx`, with `f_χ` as in (30mar.1). -/
def Phi (c : ℕ) (χ : (Fin c → ℝ) → ℂ) : ℂ :=
  integralDeltaMean c fun x => fOf χ (fun i => (x i : ℂ)) * (W c x : ℂ)

/-- The function on `ℝᶜ` (the coordinates in `C`, in increasing order) obtained by integrating
`ψ` over the coordinates in the blocks `S` with block sums `t`. -/
def chiS {n c : ℕ} (S : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (C : Finset (Fin n)) (hc : C.card = c) : (Fin c → ℝ) → ℂ :=
  fun v => fiberInt S t ψ (embedC C hc v)

/-- The main term of Theorem 1.2 without the factor `N(T) k(𝐡)/√(ab)`, written with `Φ_c`
(see `Cor.decomp`). -/
def Dsum {n : ℕ} (T : ℝ) (a b : ℕ) (φ : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑ c ∈ Finset.range (n + 1), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
      ∑ FA : Finpartition A, ∑ FB : Finpartition B, (muPart FA : ℂ) * (muPart FB : ℂ) *
        ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
          coef T FA.parts mA * coef T FB.parts mB *
            Phi c (chiS (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB)
              (phiShift T ((a : ℝ) / b) φ) ((A ∪ B)ᶜ) h.2)
    else 0

/-- The same with the phases removed (`φ` in place of `φ^{(q)}`, block sums `0`) and only the
partitions with `s` blocks in `𝒜` and `t` blocks in `ℬ`. -/
def D0 {n : ℕ} (s t : ℕ) (φ : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑ c ∈ Finset.range (n + 1), ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
      ∑ FA ∈ Finset.univ.filter (fun FA : Finpartition A => FA.parts.card = s),
      ∑ FB ∈ Finset.univ.filter (fun FB : Finpartition B => FB.parts.card = t),
        (muPart FA : ℂ) * (muPart FB : ℂ) *
          Phi c (chiS (FA.parts ∪ FB.parts) (fun _ => 0) φ ((A ∪ B)ᶜ) h.2)
    else 0

/-! ## Ordered tuples of blocks -/

/-- `P₁, …, P_r` are non-empty and pairwise disjoint. -/
def IsBlockTuple {n r : ℕ} (P : Fin r → Finset (Fin n)) : Prop :=
  (∀ i, (P i).Nonempty) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

instance {n r : ℕ} : DecidablePred (IsBlockTuple (n := n) (r := r)) := fun _ => by
  unfold IsBlockTuple; infer_instance

/-- The complement `𝒞` of the union of the blocks. -/
def tupleC {n r : ℕ} (P : Fin r → Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ.sup P)ᶜ

/-- `μ` of the partition formed by the blocks: `∏ (-1)^{|P_i|-1} (|P_i|-1)!`. -/
def muTuple {n r : ℕ} (P : Fin r → Finset (Fin n)) : ℂ :=
  ∏ i, ((-1 : ℂ) ^ ((P i).card - 1) * (((P i).card - 1).factorial : ℂ))

/-- Block sums equal to `τ` on the blocks of `S`, and `0` on other sets. -/
def tConst {n : ℕ} (S : Finset (Finset (Fin n))) (τ : ℝ) (Q : Finset (Fin n)) : ℝ :=
  if Q ∈ S then τ else 0

/-- The `i`-th block of the standard tuple of a composition `ns` of `n - c`: the coordinates
`l < n - c` with `ns.index l = i` (consecutive, in order). -/
def stdBlock {n c : ℕ} (ns : Composition (n - c)) (i : Fin ns.length) : Finset (Fin n) :=
  Finset.univ.filter fun l => ∃ h : (l : ℕ) < n - c, ns.index ⟨l, h⟩ = i

/-- The last `c` coordinates. -/
def stdC (n c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun l => n - c ≤ (l : ℕ)

/-- `∫_{ℝᶜ} (∫_{ℝ^r} e(τ Σ_i y_i) ∫_{Σ w = -L} ψ(w) e(-⟨z, w⟩) dw dy) W_c(x) δ((x₁+⋯+x_c)/c) dx`
with `z = (y₁^{(n₁)}, …, y_r^{(n_r)}, x)` (`compPoint`); for `c = 0` the variable `y₁` is fixed
at `0` (`compMeasure`).  For `τ = L = 0` and `ψ = φ` the inner integral over `w` is `f(z)`; for
`ψ = φ^{(q)}` it is `f(z) q^{(z)}` (`P63.Expand.fOf_mul_qPow`). -/
def Jgen {n : ℕ} (c : ℕ) (ns : Composition (n - c)) (τ L : ℝ) (ψ : (Fin n → ℝ) → ℂ) : ℂ :=
  integralDeltaMean c fun x =>
    (∫ y, Complex.exp (2 * Real.pi * Complex.I * ((τ * ∑ i, y i : ℝ) : ℂ)) *
        intDelta n L (fun w => ψ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint ns y x l : ℂ) * (w l : ℂ)))) ∂(compMeasure c ns.length)) *
      (W c x : ℂ)

end TwistedCorrelations.Proof.Cor
