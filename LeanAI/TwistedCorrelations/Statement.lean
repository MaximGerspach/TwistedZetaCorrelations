/-
  Twisted Correlations of Zeta Zeros (A. Fazzari, M. Gerspach)

  STATEMENT of the main theorem (Theorem 1.2 = `MainTheorem` in the paper).

  This file contains definitions and one proposition, `MainTheorem : Prop`.
  It proves nothing.  The reference in brackets after each definition is the
  label of the corresponding formula in the LaTeX source.
-/
import Mathlib

open scoped ContDiff BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations

/-! ## 1. The zeros of zeta, listed with multiplicity -/

/-- The nontrivial zeros of `ζ`: the zeros in the open strip `0 < Re s < 1`. -/
def nontrivialZeros : Set ℂ :=
  {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- The list of nontrivial zeros *with multiplicity*: a zero `ρ` of order `m`
occurs as the `m` different entries `(ρ, 0), …, (ρ, m-1)`. -/
def ZeroIndex : Type :=
  Σ ρ : nontrivialZeros, Fin (analyticOrderNatAt riemannZeta (ρ : ℂ))

/-- The ordinate `γ` of a list entry, defined by `ρ = 1/2 + iγ`.
It is a complex number, since RH is not assumed. -/
def ZeroIndex.γ (z : ZeroIndex) : ℂ :=
  ((z.1 : ℂ) - 1 / 2) / Complex.I

/-! ## 2. Integrals against `δ(x₁ + ⋯ + xₙ)` -/

/-- `∫_{ℝⁿ} F(x) δ(x₁ + ⋯ + xₙ) dx`.  For `n = m + 1` the first variable is
eliminated, `x₁ = -(x₂ + ⋯ + xₙ)`.  For `n = 0` the `δ`-function is read as `1`,
so the value is that of `F` at the only point of `ℝ⁰`. -/
def integralDeltaSum : (n : ℕ) → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | m + 1, F => ∫ u : Fin m → ℝ, F (Fin.cons (-∑ i, u i) u)

/-- `∫_{ℝᶜ} F(x) δ((x₁ + ⋯ + x_c)/c) dx`.  Since `δ(s/c) = c δ(s)`, this is `c`
times the previous integral.  For `c = 0` the `δ`-function is read as `1`. -/
def integralDeltaMean : (c : ℕ) → ((Fin c → ℝ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | m + 1, F => ((m + 1 : ℕ) : ℂ) * integralDeltaSum (m + 1) F

/-! ## 3. Test functions and the twisted `n`-level correlation -/

/-- `h(r) = ∫_ℝ g(u) e^{iru} du`, as an entire function of `r ∈ ℂ`. -/
def hOf (g : ℝ → ℂ) (r : ℂ) : ℂ :=
  ∫ u : ℝ, g u * Complex.exp (Complex.I * r * u)

/-- `k(𝐡) = ∫_ℝ h₁(r) ⋯ hₙ(r) dr`. -/
def kOf {n : ℕ} (g : Fin n → ℝ → ℂ) : ℂ :=
  ∫ r : ℝ, ∏ j, hOf (g j) (r : ℂ)

/-- `f(x) = ∫_{ℝⁿ} φ(ξ) δ(ξ₁ + ⋯ + ξₙ) e(-x·ξ) dξ` with `e(t) = e^{2πit}`,
as an entire function of `x ∈ ℂⁿ`.  [30mar.1] -/
def fOf {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℂ) : ℂ :=
  integralDeltaSum n fun ξ =>
    φ ξ * Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, x j * (ξ j : ℂ)))

/-- The summand of the twisted correlation at `(γ₁, …, γₙ) ∈ ℂⁿ`:
`h₁(γ₁/T) ⋯ hₙ(γₙ/T) · q^{i(γ₁+⋯+γₙ)/n} · f((log T/2π) γ₁, …, (log T/2π) γₙ)`. -/
def corrTerm {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ)
    (γ : Fin n → ℂ) : ℂ :=
  (∏ j, hOf (g j) (γ j / T))
    * Complex.exp (Real.log q * (Complex.I * (∑ j, γ j) / n))
    * fOf φ fun j => (Real.log T / (2 * Real.pi) : ℝ) * γ j

/-- The twisted `n`-level correlation `R_n^{(q)}(f,T)`: the sum over `n`-tuples
of *distinct entries of the list* of zeros (injective maps `Fin n ↪ ZeroIndex`),
so a multiple zero may occur several times in a tuple.  [25nov.4] -/
def R {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  ∑' z : Fin n ↪ ZeroIndex, corrTerm T q φ g fun j => (z j).γ

/-- `N(T) = (T/2π) log T`. -/
def N (T : ℝ) : ℝ := T / (2 * Real.pi) * Real.log T

/-! ## 4. The hypotheses (K1)–(K4) -/

/-- `L = log q / log T`. -/
def L (T q : ℝ) : ℝ := Real.log q / Real.log T

/-- `φ^{(q)}(ξ) = φ(ξ₁ + L/n, …, ξₙ + L/n)`.  [25nov.2] -/
def phiShift {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  φ fun j => ξ j + L T q / n

/-- (K1): `supp φ^{(q)} ⊆ K(σ) = {ξ : |ξ₁| + ⋯ + |ξₙ| ≤ σ}`. -/
def K1 {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (σ : ℝ) : Prop :=
  tsupport (phiShift T q φ) ⊆ {ξ | ∑ j, |ξ j| ≤ σ}

/-- (K2), for `q = a/b` in lowest terms: `σ ≤ 2 - log(ab)/log T - δ`. -/
def K2 (T : ℝ) (a b : ℕ) (δ σ : ℝ) : Prop :=
  σ ≤ 2 - Real.log ((a : ℝ) * b) / Real.log T - δ

/-- (K3), for irrational `q`: `σ ≤ 2 - L - δ`. -/
def K3 (T q δ σ : ℝ) : Prop := σ ≤ 2 - L T q - δ

/-- `ω(m)`, the number of distinct prime factors of `m`. -/
def numPrimeFactors (m : ℕ) : ℕ := m.primeFactors.card

/-- (K4), for irrational `q`: `|log(M/(qN))| ≥ T^{-1+δ/2}` for all `M, N ∈ ℕ`
with `ω(MN) ≤ n` and `N ≤ T^{δ/6}`. -/
def K4 (n : ℕ) (T q δ : ℝ) : Prop :=
  ∀ M N : ℕ, 0 < M → 0 < N → numPrimeFactors (M * N) ≤ n → (N : ℝ) ≤ T ^ (δ / 6) →
    T ^ (-1 + δ / 2) ≤ |Real.log ((M : ℝ) / (q * N))|

/-! ## 5. The arithmetic transforms `f_c^{(q)}` -/

/-- `Λ_y(m) = -(Λ(m)/log T) m^{-2πiy/log T}`. -/
def LambdaY (T y : ℝ) (m : ℕ) : ℂ :=
  -((ArithmeticFunction.vonMangoldt m / Real.log T : ℝ) : ℂ)
    * (m : ℂ) ^ (-(2 * Real.pi * Complex.I * y / Real.log T))

/-- The Dirichlet convolution of the functions `Λ_{y_i}`, `i ∈ ι`, at `a`:
`∑_{a = ∏ m_i} ∏ Λ_{y_i}(m_i)`.  For empty `ι` it is `1` at `a = 1`, else `0`. -/
def convLambda {ι : Type} [Fintype ι] [DecidableEq ι] (T : ℝ) (y : ι → ℝ) (a : ℕ) : ℂ :=
  ∑ m ∈ (Fintype.piFinset fun _ : ι => a.divisors) with ∏ i, m i = a,
    ∏ i, LambdaY T (y i) (m i)

/-- The Möbius function of the partition lattice,
`μ(F) = ∏_{P ∈ F} (-1)^{|P|-1} (|P|-1)!`.

The set `Π(A)` of set partitions of `A` is Mathlib's `Finpartition A`.  Its blocks
are non-empty by definition, and `Π(∅)` consists of the empty partition only. -/
def muPart {n : ℕ} {A : Finset (Fin n)} (F : Finpartition A) : ℤ :=
  ∏ P ∈ F.parts, (-1) ^ (P.card - 1) * ((P.card - 1).factorial : ℤ)

/-- The index type of the integration variables `y = ((y_A)_A, (y_B)_B)`:
the blocks of `F_𝒜` together with the blocks of `F_ℬ`. -/
abbrev Blocks {n : ℕ} {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) :
    Type :=
  {P // P ∈ FA.parts} ⊕ {P // P ∈ FB.parts}

/-- The point `z(y,x) ∈ ℝⁿ`: the coordinate `z_ℓ` is `y_P` if `ℓ` lies in the
block `P`, and it is the coordinate of `x` labelled by `ℓ` if `ℓ ∈ 𝒞`.  Here
`𝒞` is the complement of `𝒜 ∪ ℬ`, and the coordinates of `x` are labelled by
the elements of `𝒞` in increasing order. -/
def zPoint {n c : ℕ} {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (hc : ((A ∪ B)ᶜ).card = c) (y : Blocks FA FB → ℝ) (x : Fin c → ℝ) (l : Fin n) : ℝ :=
  if hA : l ∈ A then y (Sum.inl ⟨FA.part l, FA.part_mem.2 hA⟩)
  else if hB : l ∈ B then y (Sum.inr ⟨FB.part l, FB.part_mem.2 hB⟩)
  else x ((((A ∪ B)ᶜ).orderIsoOfFin hc).symm ⟨l, by simp [hA, hB]⟩)

/-- `q^{(z)} = q^{(2πi/(n log T)) (z₁ + ⋯ + zₙ)}`. -/
def qPow {n : ℕ} (T q : ℝ) (z : Fin n → ℝ) : ℂ :=
  Complex.exp (Real.log q * (2 * Real.pi * Complex.I / (n * Real.log T) * ∑ l, (z l : ℂ)))

/-- The block whose variable is set to `0` when `c = 0`: the block of `F_𝒜`
containing the smallest element of `𝒜`, or, if `𝒜 = ∅`, the block of `F_ℬ`
containing the smallest element of `ℬ`.  For `c ≥ 1` there is none. -/
def normBlock {n : ℕ} (c : ℕ) {A B : Finset (Fin n)}
    (FA : Finpartition A) (FB : Finpartition B) : Option (Blocks FA FB) :=
  if c ≠ 0 then none
  else if hA : A.Nonempty then
    some (Sum.inl ⟨FA.part (A.min' hA), FA.part_mem.2 (A.min'_mem hA)⟩)
  else if hB : B.Nonempty then
    some (Sum.inr ⟨FB.part (B.min' hB), FB.part_mem.2 (B.min'_mem hB)⟩)
  else none

/-- The measure `dy` on the block variables: Lebesgue measure in every
variable, except that the variable of the normalising block (present only for
`c = 0`) is fixed at `0`. -/
def blockMeasure {n : ℕ} (c : ℕ) {A B : Finset (Fin n)}
    (FA : Finpartition A) (FB : Finpartition B) : Measure (Blocks FA FB → ℝ) :=
  Measure.pi fun P => if normBlock c FA FB = some P then Measure.dirac 0 else volume

/-- The integrand in the definition of `f_c^{(q)}(x)`:
`⁎_A Λ_{y_A}(a) · ⁎_B Λ_{-y_B}(b) · f(z(y,x)) · q^{(z(y,x))}`. -/
def fcIntegrand {n c : ℕ} (T : ℝ) (a b : ℕ) (φ : (Fin n → ℝ) → ℂ)
    {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ) (y : Blocks FA FB → ℝ) : ℂ :=
  convLambda T (fun P => y (Sum.inl P)) a
    * convLambda T (fun P => -y (Sum.inr P)) b
    * fOf φ (fun l => (zPoint FA FB hc y x l : ℂ))
    * qPow T ((a : ℝ) / b) (zPoint FA FB hc y x)

/-- The arithmetic transform `f_c^{(q)}` for `q = a/b`.  The outer sums run over
the ordered triples `(𝒜, ℬ, 𝒞)` of disjoint sets with union `{1,…,n}` and
`|𝒞| = c`; the triple is determined by `𝒜` and `ℬ`.  [def:FinalFormulaf] -/
def fc {n : ℕ} (T : ℝ) (a b : ℕ) (φ : (Fin n → ℝ) → ℂ) (c : ℕ) (x : Fin c → ℝ) : ℂ :=
  ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
      ∑ FA : Finpartition A, ∑ FB : Finpartition B,
        (muPart FA : ℂ) * (muPart FB : ℂ)
          * ∫ y, fcIntegrand T a b φ FA FB h.2 x y ∂(blockMeasure c FA FB)
    else 0

/-- The sine-kernel determinant `W_c(x) = det [K(x_i - x_j)]` with
`K(x) = sin(πx)/(πx)`, `K(0) = 1`; in particular `W_0 = 1`.  [eq:Wc] -/
def W (c : ℕ) (x : Fin c → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin c => Real.sinc (Real.pi * (x i - x j)))

/-- The main term of part (i):
`N(T) k(𝐡) / √(ab) · ∑_{c=0}^n ∫_{ℝᶜ} f_c^{(q)}(x) W_c(x) δ((x₁+⋯+x_c)/c) dx`. -/
def mainTerm {n : ℕ} (T : ℝ) (a b : ℕ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  (N T : ℂ) * kOf g / (Real.sqrt ((a : ℝ) * b) : ℂ)
    * ∑ c ∈ Finset.range (n + 1), integralDeltaMean c fun x => fc T a b φ c x * (W c x : ℂ)

/-! ## 6. The theorem -/

/-- `φ ∈ C_c^∞(ℝⁿ)`.  (`∞` is smoothness, not analyticity.) -/
def IsTest {n : ℕ} (φ : (Fin n → ℝ) → ℂ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- `g_j ∈ C_c^∞(ℝ)` for all `j`. -/
def AreWeights {n : ℕ} (g : Fin n → ℝ → ℂ) : Prop :=
  ∀ j, ContDiff ℝ ∞ (g j) ∧ HasCompactSupport (g j)

/-- The series and integrals in the theorem converge absolutely.  This is
implicit in the paper.  It is stated here because Lean assigns the value `0` to
a divergent series or integral, and because it is needed to know that the
formulas below speak about the intended quantities.

The four clauses concern, in this order, `k(𝐡)`, the sum over zeros, the integrals
over `y`, and the integral over `x`.  The integrals that define `h_j` and `f` are
not listed, since their integrands are continuous with compact support. -/
def Convergence : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ →
  ∀ (g : Fin n → ℝ → ℂ), AreWeights g → ∀ T : ℝ, 1 < T →
    (Integrable fun r : ℝ => ∏ j, hOf (g j) (r : ℂ)) ∧
    (∀ q : ℝ, 0 < q →
      Summable fun z : Fin n ↪ ZeroIndex => corrTerm T q φ g fun j => (z j).γ) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → ∀ (c : ℕ),
      (∀ (A B : Finset (Fin n)) (FA : Finpartition A) (FB : Finpartition B)
        (_ : Disjoint A B) (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ),
        Integrable (fcIntegrand T a b φ FA FB hc x) (blockMeasure c FA FB)) ∧
      (∀ m : ℕ, c = m + 1 → Integrable fun u : Fin m → ℝ =>
        fc T a b φ (m + 1) (Fin.cons (-∑ i, u i) u)
          * (W (m + 1) (Fin.cons (-∑ i, u i) u) : ℂ)))

/-- Theorem 1.2 (i).  The implied constant `C` and the threshold `T₀` depend only
on `n, δ, φ, 𝐡` and on the implied constant `κ` in the assumption `ab ≪ T^σ`;
they do not depend on `q = a/b`, `σ` or `T`. -/
def PartI : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ →
  ∀ (g : Fin n → ℝ → ℂ), AreWeights g → ∀ (κ : ℝ), 0 < κ →
  ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
  ∀ (a b : ℕ), 0 < b → b ≤ a → Nat.Coprime a b →
  ∀ (σ : ℝ), 0 < σ → K1 T ((a : ℝ) / b) φ σ → K2 T a b δ σ →
    (a : ℝ) * b ≤ κ * T ^ σ → numPrimeFactors a + numPrimeFactors b ≤ n →
    ‖R T ((a : ℝ) / b) φ g - mainTerm T a b φ g‖
      ≤ C * (T / Real.sqrt ((a : ℝ) * b)
          * ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T)

/-- Theorem 1.2 (ii). -/
def PartII : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ →
  ∀ (g : Fin n → ℝ → ℂ), AreWeights g → ∀ (κ : ℝ), 0 < κ →
  ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
  ∀ (a b : ℕ), 0 < b → b ≤ a → Nat.Coprime a b →
  ∀ (σ : ℝ), 0 < σ → K1 T ((a : ℝ) / b) φ σ → K2 T a b δ σ →
    (a : ℝ) * b ≤ κ * T ^ σ → n < numPrimeFactors a + numPrimeFactors b →
    ‖R T ((a : ℝ) / b) φ g‖ ≤ C * (T ^ (1 - δ / 4) / Real.sqrt ((a : ℝ) * b))

/-- Theorem 1.2 (iii). -/
def PartIII : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (δ : ℝ), 0 < δ → ∀ (φ : (Fin n → ℝ) → ℂ), IsTest φ →
  ∀ (g : Fin n → ℝ → ℂ), AreWeights g →
  ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
  ∀ (q : ℝ), 1 ≤ q → Irrational q →
  ∀ (σ : ℝ), 0 < σ → K1 T q φ σ → K3 T q δ σ → K4 n T q δ →
    ‖R T q φ g‖ ≤ C * (T ^ (1 - δ / 8) / Real.sqrt q)

/-- The main theorem (Theorem 1.2) of "Twisted Correlations of Zeta Zeros",
together with the convergence statements implicit in it. -/
def MainTheorem : Prop :=
  Convergence ∧ PartI ∧ PartII ∧ PartIII

end TwistedCorrelations
