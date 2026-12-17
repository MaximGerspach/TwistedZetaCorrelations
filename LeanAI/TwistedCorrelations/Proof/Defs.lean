/-
  Definitions for the proof of the main theorem of "Twisted Correlations of Zeta
  Zeros" (A. Fazzari, M. Gerspach).

  Each definition is an object of the paper; the label of the corresponding
  formula in the LaTeX source is given in brackets.  Nothing here is used in
  `Statement.lean`.

  One deliberate change of viewpoint: from (30mar.3) on, the paper only uses the
  shifted function `φ^{(q)}`.  The estimates of Sections 2–5 are therefore stated
  for an arbitrary function `ψ` in place of `φ^{(q)}`, uniformly over all `ψ` that
  are bounded by `M` and `M`-Lipschitz (`Tame M ψ`).  This is what Section 6 needs
  when it applies Proposition 5.2 to the functions `φ_F^{(q)}` with `ν` variables.
-/
import LeanAI.TwistedCorrelations.Statement

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

/-! ## 0. Notation shared by all sections -/

/-- `∫_{ℝⁿ} F(ξ) δ(ξ₁ + ⋯ + ξₙ + L) dξ`, computed by eliminating `ξ₁`.  Only used for `n ≥ 1`. -/
def intDelta : (n : ℕ) → ℝ → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, _, F => F Fin.elim0
  | m + 1, L, F => ∫ u : Fin m → ℝ, F (Fin.cons (-L - ∑ i, u i) u)

/-- `supp ψ ⊆ K(σ) = {ξ : |ξ₁| + ⋯ + |ξₙ| ≤ σ}`. -/
def SuppIn {n : ℕ} (σ : ℝ) (ψ : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ ξ, ψ ξ ≠ 0 → ∑ j, |ξ j| ≤ σ

/-- `ψ` is bounded by `M` and `M`-Lipschitz for the sup norm on `ℝⁿ`. -/
def Tame {n : ℕ} (M : ℝ) (ψ : (Fin n → ℝ) → ℂ) : Prop :=
  (∀ ξ, ‖ψ ξ‖ ≤ M) ∧ ∀ ξ η, ‖ψ ξ - ψ η‖ ≤ M * dist ξ η

/-- The hypotheses of parts (i) and (ii) on `q = a/b`, `σ` and `T`, with the constant `κ`
of the assumption `ab ≪ T^σ`. -/
structure RatHyp (δ κ T : ℝ) (a b : ℕ) (σ : ℝ) : Prop where
  b_pos : 0 < b
  b_le_a : b ≤ a
  coprime : Nat.Coprime a b
  σ_pos : 0 < σ
  k2 : K2 T a b δ σ
  ab_le : (a : ℝ) * b ≤ κ * T ^ σ

/-- The error term `T/√(ab) · ∏_{p | ab} log p / log T` of part (i). -/
def errI (T : ℝ) (a b : ℕ) : ℝ :=
  T / Real.sqrt ((a : ℝ) * b) * ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T

/-! ## 1. Section 2: the explicit formula -/

/-- `Σ_γ h(γ/T) T^{-iγξ}`, the sum over the list of zeros. -/
def Zsum (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∑' z : ZeroIndex,
    hOf g (z.γ / T) * Complex.exp (-(Complex.I * z.γ * ((ξ * Real.log T : ℝ) : ℂ)))

/-- `C_n^{(q)}(f,T)`: the sum over all `n`-tuples of entries of the list of zeros. -/
def Cunr {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  ∑' z : Fin n → ZeroIndex, corrTerm T q φ g fun j => (z j).γ

/-- The right-hand side of (30mar.3), `∫ ψ(ξ) δ(Σξ + L) ∏_j Σ_γ h_j(γ/T) T^{-iγξ_j} dξ`,
for a function `ψ` in place of `φ^{(q)}`. -/
def Cpsi {n : ℕ} (T q : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  intDelta n (L T q) fun ξ => ψ ξ * ∏ j, Zsum T (g j) (ξ j)

/-- `Γ_ℝ'/Γ_ℝ(1/2 + it) + Γ_ℝ'/Γ_ℝ(1/2 - it)`, where `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`. -/
def gammaR (t : ℝ) : ℂ :=
  logDeriv Complex.Gammaℝ (1 / 2 + t * Complex.I) +
    logDeriv Complex.Gammaℝ (1 / 2 - t * Complex.I)

/-- `g_T(x) = (1/2π) ∫ h(r) (Γ_ℝ'/Γ_ℝ(1/2 + iTr) + Γ_ℝ'/Γ_ℝ(1/2 - iTr)) e^{-irx} dr`. -/
def gT (T : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ r : ℝ, hOf g r * gammaR (T * r) * Complex.exp (-(Complex.I * r * x))

/-- `S⁺(ξ) = -Σ_m Λ(m)/√m · g(ξ T log T + T log m)`. -/
def Splus (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  -∑' m : ℕ, ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
    g (ξ * T * Real.log T + T * Real.log m)

/-- `S⁻(ξ) = -Σ_m Λ(m)/√m · g(ξ T log T - T log m)`. -/
def Sminus (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  -∑' m : ℕ, ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) *
    g (ξ * T * Real.log T - T * Real.log m)

/-- The polar terms `P(ξ) = h(-i/2T) T^{-ξ/2} + h(i/2T) T^{ξ/2}`. -/
def Pol (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  hOf g (-Complex.I / (2 * T)) * ((T ^ (-ξ / 2) : ℝ) : ℂ) +
    hOf g (Complex.I / (2 * T)) * ((T ^ (ξ / 2) : ℝ) : ℂ)

/-- The right-hand side of Lemma 2.1. -/
def EF (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  T * gT T g (ξ * T * Real.log T) + T * Splus T g ξ + T * Sminus T g ξ + Pol T g ξ

/-- The main term of Lemma 2.2, before the product is expanded. -/
def Cnopol {n : ℕ} (T q : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  (T : ℂ) ^ n * intDelta n (L T q) fun ξ => ψ ξ *
    ∏ j, (gT T (g j) (ξ j * T * Real.log T) + Splus T (g j) (ξ j) + Sminus T (g j) (ξ j))

/-! ## 2. The expansion over labelled partitions `(𝒮₊, 𝒮₋, 𝒮₀) ∈ Π*_n` -/

/-- The three labels of a labelled partition `(𝒮₊, 𝒮₋, 𝒮₀)`; such a partition of
`{1, …, n}` is a map `Fin n → Kind`. -/
inductive Kind
  | plus
  | minus
  | zero
  deriving DecidableEq

instance : Fintype Kind :=
  ⟨{Kind.plus, Kind.minus, Kind.zero}, fun k => by cases k <;> simp⟩

/-- `|𝒮₊| + |𝒮₋|`. -/
def numS {n : ℕ} (S : Fin n → Kind) : ℕ :=
  (Finset.univ.filter fun j => S j ≠ Kind.zero).card

/-- `M = ∏_{i ∈ 𝒮₊} m_i`. [4sept.0] -/
def Mp {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => S j = Kind.plus), m j

/-- `N = ∏_{j ∈ 𝒮₋} m_j`. [4sept.0] -/
def Nm {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) : ℕ :=
  ∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus), m j

/-- The factor of `A_𝒮` belonging to a coordinate with the given label. -/
def kern (T : ℝ) (g : ℝ → ℂ) : Kind → ℕ → ℝ → ℂ
  | .plus, m, ξ => g (ξ * T * Real.log T + T * Real.log m)
  | .minus, m, ξ => g (ξ * T * Real.log T - T * Real.log m)
  | .zero, _, ξ => gT T g (ξ * T * Real.log T)

/-- `A_𝒮^{(q)}(m,T)`. [30mar.5] -/
def A {n : ℕ} (T q : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) (S : Fin n → Kind)
    (m : Fin n → ℕ) : ℂ :=
  (T : ℂ) ^ n * intDelta n (L T q) fun ξ => ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j)

/-- The cut-off of Section 3: for `ℓ ∈ 𝒮₀` the variable is restricted to
`|ξ_ℓ T log T| ≤ T^{δ/3}`. -/
def cut (T δ : ℝ) : Kind → ℝ → ℂ
  | .zero, ξ => if |ξ * T * Real.log T| ≤ T ^ (δ / 3) then 1 else 0
  | .plus, _ => 1
  | .minus, _ => 1

/-- `Ã_𝒮^{(q)}(m,T)`. -/
def Atil {n : ℕ} (T q δ : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) (S : Fin n → Kind)
    (m : Fin n → ℕ) : ℂ :=
  (T : ℂ) ^ n * intDelta n (L T q) fun ξ =>
    ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j) * cut T δ (S j) (ξ j)

/-- The weight `Λ(m)/√m` of an entry with label `±`; entries with label `0` are set to `1`. -/
def wt1 : Kind → ℕ → ℂ
  | .zero, m => if m = 1 then 1 else 0
  | .plus, m => ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ)
  | .minus, m => ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ)

/-- `∏_{i ∈ 𝒮₊ ∪ 𝒮₋} Λ(m_i)/√m_i`, and `0` unless `m_ℓ = 1` for `ℓ ∈ 𝒮₀`. -/
def wt {n : ℕ} (S : Fin n → Kind) (m : Fin n → ℕ) : ℂ :=
  ∏ j, wt1 (S j) (m j)

/-- The expansion of `C_n^{(q)}(f,T)` without its polar terms, after Lemma 2.2. -/
def Csum {n : ℕ} (T q : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  ∑ S : Fin n → Kind, (-1 : ℂ) ^ numS S * ∑' m : Fin n → ℕ, wt S m * A T q ψ g S m

/-- `C̃_n^{(q)}(f,T)`: the same with `Ã` in place of `A`. -/
def Ctil {n : ℕ} (T q δ : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) : ℂ :=
  ∑ S : Fin n → Kind, (-1 : ℂ) ^ numS S * ∑' m : Fin n → ℕ, wt S m * Atil T q δ ψ g S m

/-! ## 3. Section 3: the diagonal -/

/-- One coordinate of `X_𝒮(m)`. -/
def X1 (T : ℝ) : Kind → ℕ → ℝ
  | .plus, m => -(Real.log m / Real.log T)
  | .minus, m => Real.log m / Real.log T
  | .zero, _ => 0

/-- `X_𝒮(m)`. [2apr.5] -/
def X {n : ℕ} (T : ℝ) (S : Fin n → Kind) (m : Fin n → ℕ) : Fin n → ℝ :=
  fun j => X1 T (S j) (m j)

/-- `D(T; 𝒮, φ)` of Proposition 3.7 [Prop3.1++]; the size conditions in (1apr.4) are
implied by `ψ(X_𝒮(m)) ≠ 0` and are therefore not written. -/
def Dterm {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind) : ℂ :=
  ((-1 / Real.log T : ℝ) : ℂ) ^ numS S *
    ∑' m : Fin n → ℕ, if b * Mp S m = a * Nm S m then wt S m * ψ (X T S m) else 0

/-! ## 4. Section 4: refining the diagonal -/

/-- `Λ^{*v}`, the `v`-fold Dirichlet convolution of `Λ`; `Λ^{*0}` is `1` at `1` and `0`
elsewhere. [11dec.1] -/
def vonPow (v : ℕ) : ArithmeticFunction ℝ :=
  vonMangoldt ^ v

/-- `M(T; 𝒮, φ)`. [2apr.6]  The sum over `u ≤ c` is not written: for larger `u` the
conditions `∏ m = a`, `∏ m = b` cannot hold. -/
def Mterm {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (S : Fin n → Kind) : ℂ :=
  ((-1 / Real.log T : ℝ) : ℂ) ^ numS S *
  ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
    if (∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card then
      ∑' m : Fin n → ℕ,
        if (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
            (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b ∧
            (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
            (∏ i ∈ I, m i) = (∏ j ∈ J, m j) ∧
            (∀ j, S j = Kind.zero → m j = 1) then
          (∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J),
              ((vonMangoldt (m j) : ℝ) : ℂ)) *
            (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
        else 0
    else 0

/-! ## 5. Section 5: the main term -/

/-- `X̃_{𝒮,σ}(y,m)` of Lemma 5.1: `-y_i` at `i ∈ I`, `y_i` at `σ(i) ∈ J`, and `X_𝒮(m)`
elsewhere. -/
def Xtil {n : ℕ} (T : ℝ) (S : Fin n → Kind) (m : Fin n → ℕ) {I J : Finset (Fin n)}
    (σ : I ≃ J) (y : I → ℝ) : Fin n → ℝ := fun ℓ =>
  if h : ℓ ∈ I then -y ⟨ℓ, h⟩
  else if h' : ℓ ∈ J then y (σ.symm ⟨ℓ, h'⟩)
  else X T S m ℓ

/-- The sets of disjoint pairs `{i_t < j_t}` in `𝒞 = (D)ᶜ`, encoded as the involutions of
`Fin n` that fix every point of `D`; the pairs are the 2-cycles. -/
def matchings {n : ℕ} (D : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ => τ * τ = 1 ∧ ∀ ℓ ∈ D, τ ℓ = ℓ

/-- `Z(y,m)` of (3apr.1), for the matching `τ`; the variable `y_t` of the pair `i_t < j_t`
is indexed by `i_t`. -/
def Zpt {n : ℕ} (T : ℝ) (A B : Finset (Fin n)) (m : Fin n → ℕ) (τ : Equiv.Perm (Fin n))
    (y : {i // i < τ i} → ℝ) : Fin n → ℝ := fun ℓ =>
  if ℓ ∈ A then -(Real.log (m ℓ) / Real.log T)
  else if ℓ ∈ B then Real.log (m ℓ) / Real.log T
  else if h : ℓ < τ ℓ then -y ⟨ℓ, h⟩
  else if h' : τ ℓ < τ (τ ℓ) then y ⟨τ ℓ, h'⟩
  else 0

/-- The main term of Proposition 5.2, without the factor `N(T) k(𝐡)/√(ab)`. -/
def MP {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) : ℂ :=
  ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    if Disjoint A B then
      ∑ m ∈ Fintype.piFinset (fun ℓ => if ℓ ∈ A then a.divisors else
            if ℓ ∈ B then b.divisors else {1}) with
          (∏ i ∈ A, m i) = a ∧ (∏ j ∈ B, m j) = b,
        (∏ i ∈ A ∪ B, ((-(vonMangoldt (m i) / Real.log T) : ℝ) : ℂ)) *
          ∑ τ ∈ matchings (A ∪ B),
            ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y)
    else 0

/-! ## 6. Section 6: distinct zeros -/

/-- The set partitions of `{1, …, n}`. -/
abbrev Partn (n : ℕ) : Type := Finpartition (Finset.univ : Finset (Fin n))

/-- `C_F^{(q)}(f,T)`: the sum over the tuples of entries of the list of zeros that are
constant on the blocks of `F`. -/
def CF {n : ℕ} (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ)
    (F : Finpartition (Finset.univ : Finset (Fin n))) : ℂ :=
  ∑' z : F.parts → ZeroIndex,
    corrTerm T q φ g fun ℓ => (z ⟨F.part ℓ, F.part_mem.2 (Finset.mem_univ ℓ)⟩).γ

/-- The coordinates eliminated by `fiberInt`: the smallest element of each block. -/
def IsFree {n : ℕ} (Ps : Finset (Finset (Fin n))) (ℓ : Fin n) : Prop :=
  ∃ P ∈ Ps, ℓ ∈ P ∧ ∃ ℓ' ∈ P, ℓ' < ℓ

instance {n : ℕ} (Ps : Finset (Finset (Fin n))) : DecidablePred (IsFree Ps) := fun _ => by
  unfold IsFree; infer_instance

/-- The point at which `fiberInt` evaluates `ψ`. -/
def fiberPt {n : ℕ} (Ps : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (v : {ℓ // IsFree Ps ℓ} → ℝ) (ℓ : Fin n) : ℝ :=
  if h : IsFree Ps ℓ then v ⟨ℓ, h⟩
  else if ∃ P ∈ Ps, ℓ ∈ P then
    ∑ P ∈ Ps.filter (ℓ ∈ ·), (t P - ∑ u : {ℓ // IsFree Ps ℓ}, if u.1 ∈ P then v u else 0)
  else w ℓ

/-- `∫ ∏_{P ∈ Ps} δ(t_P - Σ_{ℓ ∈ P} w_ℓ) ψ(w) dw_{∪Ps}` for disjoint non-empty blocks
`P ∈ Ps`: the coordinates in the blocks are integrated over with the sum over each block
fixed at `t_P`; the other coordinates are those of `w`. -/
def fiberInt {n : ℕ} (Ps : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ)
    (ψ : (Fin n → ℝ) → ℂ) (w : Fin n → ℝ) : ℂ :=
  ∫ v : {ℓ // IsFree Ps ℓ} → ℝ, ψ (fiberPt Ps t w v)

/-- `φ_F(ξ) = ∫ ∏_j δ(ξ_j - Σ_{ℓ ∈ F_j} w_ℓ) φ(w) dw`, a function of the block sums; the
blocks are numbered by `F.parts.equivFin`. -/
def pushF {n : ℕ} (F : Finpartition (Finset.univ : Finset (Fin n))) (ψ : (Fin n → ℝ) → ℂ)
    (ξ : Fin F.parts.card → ℝ) : ℂ :=
  fiberInt F.parts (fun P => if h : P ∈ F.parts then ξ (F.parts.equivFin ⟨P, h⟩) else 0) ψ 0

/-- The convolution `g₁ ⋆ ⋯ ⋆ g_k` of a list of functions (`0` for the empty list). -/
def convList : List (ℝ → ℂ) → ℝ → ℂ
  | [] => 0
  | [f] => f
  | f :: l => convolution f (convList l) (ContinuousLinearMap.mul ℝ ℂ) volume

/-- The weight of block `j` of `F`: the convolution of the `g_ℓ` with `ℓ` in the block, whose
transform is `∏_{ℓ ∈ F_j} h_ℓ`. -/
def gF {n : ℕ} (F : Finpartition (Finset.univ : Finset (Fin n))) (g : Fin n → ℝ → ℂ)
    (j : Fin F.parts.card) : ℝ → ℂ :=
  convList (((F.parts.equivFin.symm j).1.sort (· ≤ ·)).map g)

/-- `φ_{𝒜,ℬ}^{(q)}` of Section 6, for `ψ = φ^{(q)}`, as a function on `ℝⁿ` of which only the
coordinates in `𝒞 = (𝒜 ∪ ℬ)ᶜ` matter. -/
def phiAB {n : ℕ} (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (A B : Finset (Fin n))
    (w : Fin n → ℝ) : ℂ :=
  ∑ FA : Finpartition A, ∑ FB : Finpartition B, ((muPart FA : ℂ) * (muPart FB : ℂ)) *
    ∑ mA ∈ (Fintype.piFinset fun _ : FA.parts => a.divisors) with ∏ P, mA P = a,
    ∑ mB ∈ (Fintype.piFinset fun _ : FB.parts => b.divisors) with ∏ P, mB P = b,
      (∏ P, ((-(vonMangoldt (mA P) / Real.log T) : ℝ) : ℂ)) *
      (∏ P, ((-(vonMangoldt (mB P) / Real.log T) : ℝ) : ℂ)) *
      fiberInt (FA.parts ∪ FB.parts)
        (fun P => if h : P ∈ FA.parts then -(Real.log (mA ⟨P, h⟩) / Real.log T)
          else if h' : P ∈ FB.parts then Real.log (mB ⟨P, h'⟩) / Real.log T else 0) ψ w

/-- The point of `ℝⁿ` whose coordinates in `𝒞` are those of `x`, in increasing order, and
whose other coordinates are `0`. -/
def embedC {n c : ℕ} (C : Finset (Fin n)) (hc : C.card = c) (x : Fin c → ℝ) (ℓ : Fin n) : ℝ :=
  if h : ℓ ∈ C then x ((C.orderIsoOfFin hc).symm ⟨ℓ, h⟩) else 0

/-- `f̃_c^{(q)}`. [23oct.1] -/
def ftil {n : ℕ} (T : ℝ) (a b : ℕ) (φ : (Fin n → ℝ) → ℂ) (c : ℕ) (x : Fin c → ℝ) : ℂ :=
  ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
    if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
      integralDeltaSum c fun v =>
        phiAB T a b (phiShift T ((a : ℝ) / b) φ) A B (embedC _ h.2 v) *
          Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ)))
    else 0

end TwistedCorrelations.Proof
