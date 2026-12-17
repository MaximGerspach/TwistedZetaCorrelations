/-
  Twisted Correlations of Zeta Zeros (A. Fazzari, M. Gerspach)

  STATEMENTS of Corollaries 1.3 and 1.4 (`cor:Smallab` and `cor:absquarefree` in the paper).

  This file uses the definitions of `Statement.lean`, adds the few that the corollaries need,
  and contains two propositions, `Corollary13 : Prop` and `Corollary14 : Prop`.  It proves
  nothing.
-/
import LeanAI.TwistedCorrelations.Statement

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations

/-! ## 1. Common definitions -/

/-- `φ` is symmetric under permutations of its arguments. -/
def IsSymmetric {n : ℕ} (φ : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (ξ : Fin n → ℝ), φ (ξ ∘ π) = φ ξ

/-- `∏_{p | ab} log p / log T`. -/
def primeWeight (T : ℝ) (a b : ℕ) : ℝ :=
  ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T

/-! ## 2. Corollary 1.3 -/

/-- For a composition `ns` of `n - c` with blocks `n₁, …, n_r` (`r = ns.length`), the point
`(y₁^{(n₁)}, …, y_r^{(n_r)}, x) ∈ ℝⁿ`: its first `n - c` coordinates are `y₁` repeated `n₁`
times, then `y₂` repeated `n₂` times, …, then `y_r` repeated `n_r` times; its last `c`
coordinates are those of `x`.  (`ns.index j` is the block containing `j`.) -/
def compPoint {n c : ℕ} (ns : Composition (n - c)) (y : Fin ns.length → ℝ) (x : Fin c → ℝ)
    (l : Fin n) : ℝ :=
  if h : (l : ℕ) < n - c then y (ns.index ⟨l, h⟩)
  else x ⟨l - (n - c), by have := l.isLt; omega⟩

/-- The measure `dy` on `ℝ^r`: Lebesgue measure; for `c = 0` the first variable is instead
fixed at `0`, so that the integral is the one over the hyperplane `y₁ = 0`. -/
def compMeasure (c r : ℕ) : Measure (Fin r → ℝ) :=
  Measure.pi fun i => if c = 0 ∧ (i : ℕ) = 0 then Measure.dirac 0 else volume

/-- `I_n^{(r)}(f) = n! Σ_{c=0}^{n-r} (-1)^{n-c}/c! Σ_{n₁+⋯+n_r = n-c, n_i ≥ 1} 1/(n₁ ⋯ n_r)
  ∫_{ℝᶜ} ∫_{ℝ^r} f(y₁^{(n₁)}, …, y_r^{(n_r)}, x) W_c(x) δ((x₁+⋯+x_c)/c) dy dx`.
The tuples `(n₁, …, n_r)` are the compositions of `n - c` with `r` blocks.  For `c = 0` the
integral over `x` is omitted (`integralDeltaMean 0`) and the integral over `y` is over the
hyperplane `y₁ = 0` (`compMeasure 0`). -/
def Iterm {n : ℕ} (r : ℕ) (φ : (Fin n → ℝ) → ℂ) : ℂ :=
  (n.factorial : ℂ) * ∑ c ∈ Finset.range (n - r + 1),
    ((-1) ^ (n - c) / (c.factorial : ℂ)) *
      ∑ ns ∈ Finset.univ.filter (fun ns : Composition (n - c) => ns.length = r),
        (1 / ∏ i, (ns.blocksFun i : ℂ)) *
          integralDeltaMean c fun x =>
            (∫ y, fOf φ (fun l => (compPoint ns y x l : ℂ)) ∂(compMeasure c ns.length)) *
              (W c x : ℂ)

/-- Corollary 1.3 [cor:Smallab].  Let `q = a/b` and `φ` be as in part (i) of Theorem 1.2,
and `r = ω(ab)`; let `φ` be symmetric.  Then
`R_n^{(q)}(f,T) = N(T)/√(ab) ∏_{p | ab} (log p / log T) (k(𝐡) I_n^{(r)}(f) + O((1 + log ab)/log T))`.
The quantifiers are those of `PartI`: `C` and `T₀` depend only on `n, δ, φ, 𝐡` and `κ`. -/
def Corollary13 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ → IsSymmetric φ →
  ∀ (g : Fin n → ℝ → ℂ), AreWeights g → ∀ (κ : ℝ), 0 < κ →
  ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
  ∀ (a b : ℕ), 0 < b → b ≤ a → Nat.Coprime a b →
  ∀ (σ : ℝ), 0 < σ → K1 T ((a : ℝ) / b) φ σ → K2 T a b δ σ →
    (a : ℝ) * b ≤ κ * T ^ σ → numPrimeFactors a + numPrimeFactors b ≤ n →
    ‖R T ((a : ℝ) / b) φ g
        - ((N T / Real.sqrt ((a : ℝ) * b) * primeWeight T a b : ℝ) : ℂ)
          * (kOf g * Iterm (numPrimeFactors (a * b)) φ)‖
      ≤ C * (N T / Real.sqrt ((a : ℝ) * b) * primeWeight T a b
          * ((1 + Real.log ((a : ℝ) * b)) / Real.log T))

/-! ## 3. Corollary 1.4 -/

/-- The point `(y^{(n-c)}, x) ∈ ℝⁿ`: its first `n - c` coordinates are `y`, its last `c`
coordinates are those of `x`. -/
def repPoint {n c : ℕ} (y : ℝ) (x : Fin c → ℝ) (l : Fin n) : ℝ :=
  if h : (l : ℕ) < n - c then y else x ⟨l - (n - c), by have := l.isLt; omega⟩

/-- The sum in Corollary 1.4,
`Σ_{c=0}^{n-1} (-1)^{n-c} n!/(c! (n-c)) ∫_{ℝᶜ} ∫_ℝ f(y^{(n-c)}, x) e(-cLy/n) W_c(x)
  δ((x₁+⋯+x_c)/c) dy dx`
with `e(t) = e^{2πit}` and `L = log p / log T`, where the summand for `c = 0` is
`(-1)ⁿ (n-1)! f(0, …, 0)`. -/
def cor14Sum {n : ℕ} (T : ℝ) (p : ℕ) (φ : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑ c ∈ Finset.range n,
    if c = 0 then (-1) ^ n * ((n - 1).factorial : ℂ) * fOf φ (fun _ => 0)
    else (-1) ^ (n - c) * ((n.factorial : ℂ) / ((c.factorial : ℂ) * ((n - c : ℕ) : ℂ))) *
      integralDeltaMean c fun x =>
        (∫ y : ℝ, fOf φ (fun l => (repPoint y x l : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * y / n) : ℝ) : ℂ))) *
          (W c x : ℂ)

/-- Corollary 1.4 [cor:absquarefree].  Let `q = p` be a prime and `φ` be as in part (i) of
Theorem 1.2 (so `a = p`, `b = 1`); let `φ` be symmetric.  Then
`R_n^{(p)}(f,T) = N(T) k(𝐡)/√p · (log p / log T) · (the sum above) + O(T log p/(√p log T))`.
The quantifiers are those of `PartI`. -/
def Corollary14 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ → IsSymmetric φ →
  ∀ (g : Fin n → ℝ → ℂ), AreWeights g → ∀ (κ : ℝ), 0 < κ →
  ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
  ∀ (p : ℕ), p.Prime →
  ∀ (σ : ℝ), 0 < σ → K1 T (p : ℝ) φ σ → K2 T p 1 δ σ → (p : ℝ) ≤ κ * T ^ σ →
    ‖R T (p : ℝ) φ g
        - (N T : ℂ) * kOf g / (Real.sqrt p : ℂ) * ((Real.log p / Real.log T : ℝ) : ℂ)
          * cor14Sum T p φ‖
      ≤ C * (T * Real.log p / (Real.sqrt p * Real.log T))

/-! ## 4. Convergence -/

/-- The integrals in `Iterm` and `cor14Sum` converge absolutely, as `Convergence` states for
the main theorem (Lean assigns the value `0` to a divergent integral).  The clauses concern, in
this order: the integral over `y` in `Iterm`, for every `x`; the integral over `x` in `Iterm`, on
the hyperplane `x₁ + ⋯ + x_c = 0` parametrised as in `integralDeltaSum` (`c = m + 1`); the
same two integrals in `cor14Sum`. -/
def CorConvergence : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ →
    (∀ c : ℕ, c ≤ n → ∀ (ns : Composition (n - c)) (x : Fin c → ℝ),
      Integrable (fun y => fOf φ (fun l => (compPoint ns y x l : ℂ)))
        (compMeasure c ns.length)) ∧
    (∀ m : ℕ, m + 1 ≤ n → ∀ ns : Composition (n - (m + 1)),
      Integrable fun u : Fin m → ℝ =>
        (∫ y, fOf φ (fun l => (compPoint ns y (Fin.cons (-∑ i, u i) u) l : ℂ))
            ∂(compMeasure (m + 1) ns.length)) * (W (m + 1) (Fin.cons (-∑ i, u i) u) : ℂ)) ∧
    (∀ (T : ℝ) (p c : ℕ), 0 < c → c < n → ∀ x : Fin c → ℝ,
      Integrable fun y : ℝ => fOf φ (fun l => (repPoint y x l : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * y / n) : ℝ) : ℂ))) ∧
    (∀ (T : ℝ) (p m : ℕ), m + 1 < n →
      Integrable fun u : Fin m → ℝ =>
        (∫ y : ℝ, fOf φ (fun l => (repPoint y (Fin.cons (-∑ i, u i) u) l : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((-(((m + 1 : ℕ) : ℝ) * L T p * y / n) : ℝ) : ℂ))) *
          (W (m + 1) (Fin.cons (-∑ i, u i) u) : ℂ))

/-- Corollaries 1.3 and 1.4, with the convergence of the integrals in them. -/
def Corollaries : Prop :=
  CorConvergence ∧ Corollary13 ∧ Corollary14

end TwistedCorrelations
