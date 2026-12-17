/-
  [RS1] Lemmas 3.8 and 3.9: the sums over tuples of prime powers with equal products.

  For `∏ x = ∏ y`, `√(∏x ∏y) = ∏ x`, so the sums of [RS1, Lemmas 3.8, 3.9] are `Fsum` and `Fbad`
  below.  [RS1] collect, in each tuple, the entries that are powers of the same prime: the sum
  becomes a sum of products over distinct primes of factors
  `Σ_p (log p)^{a+b}/p^{k₁+⋯+k_a}` (3.59), where `a` (resp. `b`) entries of `x` (resp. `y`) are
  powers `p^{k_i}` (resp. `p^{l_j}`) of `p` with `Σ k_i = Σ l_j`; the factor with `a = b = 1`,
  `k = l = 1` is `Σ_p (log p)²/p ≪ (log x)²`, all others are bounded.  `Gsum` is one such factor
  (summed over the prime `p`), `Gbad` the part of the factor `a = b = 1` with `k ≥ 2`.
-/
import Mathlib

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.RSNT

/-- `Σ_{∏x = ∏y ≤ Y} ∏ Λ(x_i) ∏ Λ(y_j)/∏x` over `x : ι → [1, Y]`, `y : κ → [1, Y]`. -/
def Fsum (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (Y : ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
    ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊),
      if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y then
        (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)
      else 0

/-- `Fsum` restricted to the `x` that are not `|ι|` distinct primes ([RS1, Lemma 3.8]). -/
def Fbad (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (Y : ℝ) : ℝ :=
  ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
    ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊),
      if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧
          ¬ ((∀ i, (x i).Prime) ∧ Function.Injective x) then
        (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)
      else 0

/-- One factor of (3.59): all entries are powers of one prime `p ≤ Y`, summed over `p`. -/
def Gsum (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (Y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊),
        if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧
            (∀ i, (x i).primeFactors ⊆ {p}) ∧ (∀ j, (y j).primeFactors ⊆ {p}) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)
        else 0

/-- `Gsum` restricted to the `x` that are not all prime. -/
def Gbad (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (Y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊),
        if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧
            (∀ i, (x i).primeFactors ⊆ {p}) ∧ (∀ j, (y j).primeFactors ⊆ {p}) ∧
            ¬ (∀ i, (x i).Prime) then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)
        else 0

end TwistedCorrelations.Proof.RSNT
