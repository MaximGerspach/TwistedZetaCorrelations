/-
  Section 5 of the paper: notation for the proofs of Lemma 5.1 [LemmaMT.1] and
  Proposition 5.2 [Prop4.2].
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5

/-- The sum of [LemmaMT.1] before the factor `(log T)^{-2u}`: over `m` equal to `m₀` outside
`𝓘 ∪ 𝓙`, coprime to `ab` on `𝓘 ∪ 𝓙`, with `∏_𝓘 m = ∏_𝓙 m`. -/
def inner {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind)
    (I J : Finset (Fin n)) (m₀ : Fin n → ℕ) : ℂ :=
  ∑' m : Fin n → ℕ,
    (if (∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
        (∏ i ∈ I, m i) = (∏ j ∈ J, m j) then
      (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
    else 0)

/-- The main term of [LemmaMT.1]: `Σ_σ ∫_{[0,1]^u} y₁ ⋯ y_u φ^{(q)}(X̃_{𝒮,σ}(y, m)) dy`. -/
def oint {n : ℕ} (T : ℝ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind) (m₀ : Fin n → ℕ)
    (I J : Finset (Fin n)) : ℂ :=
  ∑ e : I ≃ J, ∫ y in Set.Icc (0 : I → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T S m₀ e y)

/-- The entries `m₀` outside `𝓘 ∪ 𝓙` in (2apr.6): `∏_{𝒮₊ \ 𝓘} m₀ = a`, `∏_{𝒮₋ \ 𝓙} m₀ = b`,
and `m₀ = 1` elsewhere (with `𝒜 = 𝒮₊ \ 𝓘`, `ℬ = 𝒮₋ \ 𝓙`, the set of `MP`). -/
def Dset {n : ℕ} (S : Fin n → Kind) (I J : Finset (Fin n)) (a b : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun ℓ =>
      if ℓ ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I then a.divisors
      else if ℓ ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J then b.divisors
      else {1}).filter fun m =>
    (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
      (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b

/-- The main term of Proposition 5.2 before rearranging: `Σ_𝒮 Σ_{𝓘,𝓙} Σ_{m₀}
∏_{𝒜 ∪ ℬ} (-Λ(m₀)/log T) · Σ_σ ∫_{[0,1]^u} …`, with `𝒜 = 𝒮₊ \ 𝓘`, `ℬ = 𝒮₋ \ 𝓙`. -/
def MPtil {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑ S : Fin n → Kind, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
    if (∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card then
      ∑ m₀ ∈ Dset S I J a b,
        (∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
            (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
          ((-(vonMangoldt (m₀ i) / Real.log T) : ℝ) : ℂ)) * oint T ψ S m₀ I J
    else 0

/-- The labelled partition with `𝒮₊ = 𝒜 ∪ 𝓘`, `𝒮₋ = ℬ ∪ 𝓙`. -/
def Sof {n : ℕ} (A B I J : Finset (Fin n)) : Fin n → Kind := fun ℓ =>
  if ℓ ∈ A ∪ I then Kind.plus else if ℓ ∈ B ∪ J then Kind.minus else Kind.zero

end TwistedCorrelations.Proof.Sec5
