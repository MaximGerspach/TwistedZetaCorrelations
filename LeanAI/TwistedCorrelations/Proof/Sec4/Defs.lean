/-
  Section 4 of the paper: notation for splitting the diagonal (1apr.5) into (1apr.8)–(1apr.10).

  For prime powers `x_i` (the `m_i`, `i ∈ 𝒮₊`) and `y_j` (the `m_j`, `j ∈ 𝒮₋`) and coprime
  `a, b`, each entry is of type `0` (coprime to `ab`), `1` (a power of a prime dividing `a`) or
  `2` (a power of a prime dividing `b`); these are the index sets `𝓘₁, 𝓘₂, 𝓘₃` and
  `𝓙₁, 𝓙₂, 𝓙₃` of the paper.  The main configurations are `r₁ = s₁`, `r₃ = 0`, `s₂ = 0`.
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec4

/-- The main configurations of Proposition 4.2 [LemmaD1]: as many `x_i` as `y_j` are coprime
to `ab` (`r₁ = s₁`), no `x_i` has a prime factor of `b` (`r₃ = 0`), and no `y_j` has a prime
factor of `a` (`s₂ = 0`). -/
def MainCfg {ι κ : Type} [Fintype ι] [Fintype κ] (a b : ℕ) (x : ι → ℕ) (y : κ → ℕ) : Prop :=
  (Finset.univ.filter fun i => Nat.Coprime (x i) (a * b)).card =
      (Finset.univ.filter fun j => Nat.Coprime (y j) (a * b)).card ∧
    (∀ i, Nat.Coprime (x i) b) ∧ ∀ j, Nat.Coprime (y j) a

instance {ι κ : Type} [Fintype ι] [Fintype κ] (a b : ℕ) (x : ι → ℕ) (y : κ → ℕ) :
    Decidable (MainCfg a b x y) := by
  unfold MainCfg; infer_instance

/-- `MainCfg` for `m` restricted to `𝒮₊` and to `𝒮₋`. -/
def MainS {n : ℕ} (a b : ℕ) (S : Fin n → Kind) (m : Fin n → ℕ) : Prop :=
  MainCfg a b (fun i : {j // S j = Kind.plus} => m i) (fun j : {j // S j = Kind.minus} => m j)

instance {n : ℕ} (a b : ℕ) (S : Fin n → Kind) (m : Fin n → ℕ) : Decidable (MainS a b S m) := by
  unfold MainS; infer_instance

/-- The main type assignments: `r₁ = s₁`, `r₃ = 0`, `s₂ = 0` (types `0, 1, 2` for the paper's
`1, 2, 3`). -/
def MainT {ι κ : Type} [Fintype ι] [Fintype κ] (tx : ι → Fin 3) (ty : κ → Fin 3) : Prop :=
  Fintype.card {i // tx i = 0} = Fintype.card {j // ty j = 0} ∧ (∀ i, tx i ≠ 2) ∧
    ∀ j, ty j ≠ 1

instance {ι κ : Type} [Fintype ι] [Fintype κ] (tx : ι → Fin 3) (ty : κ → Fin 3) :
    Decidable (MainT tx ty) := by
  unfold MainT; infer_instance

/-- The sum for (1apr.8): `Σ_{∏x = ∏y, ∏x ∏y ≤ X} ∏ Λ(x_i) ∏ Λ(y_j)/√(∏x ∏y)` over
`x : ι → [1, B]`, `y : κ → [1, B]` (the shape of `RS_Lemma3_9`). -/
def sum1 (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (B : ℕ)
    (X : ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
    ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
      if (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ X ∧ ∏ i, x i = ∏ j, y j then
        (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
          Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
      else 0

/-- The sum for (1apr.9): `Σ_{∏x = a ∏y, p | x_i y_j ⇒ p | a} ∏ Λ(x_i) ∏ Λ(y_j)/√(∏x ∏y)`.
With the roles of `x` and `y` exchanged and `b` for `a` it is the sum for (1apr.10). -/
def sum2 (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a B : ℕ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
    ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
      if ∏ i, x i = a * ∏ j, y j ∧ (∀ i, ∀ p ∈ (x i).primeFactors, p ∣ a) ∧
          (∀ j, ∀ p ∈ (y j).primeFactors, p ∣ a) then
        (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
          Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
      else 0

end TwistedCorrelations.Proof.Sec4
