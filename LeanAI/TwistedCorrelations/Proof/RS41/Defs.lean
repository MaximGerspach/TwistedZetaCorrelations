/-
  Definitions for the proof of [RS1, Theorem 4.1] (Rudnick–Sarnak, "Zeros of principal
  L-functions and random matrix theory", Duke Math. J. 81 (1996), Section 4).

  The proof follows [RS1, Section 4]:
  * the left side, a Möbius sum over set partitions `F` and matchings of their blocks, is
    regrouped according to the partition `G` into the subspaces `U_G` on which its terms
    live, and becomes `Σ_G ∫_{U_G} ∏_{Q ∈ G} X_Q · χ` [RS1, Proposition 4.1];
  * the right side, `∫ W_c f_χ`, is expanded over permutations `σ`, and regrouped according
    to the partition of `{1, …, c}` into cycles of `σ`; it becomes
    `Σ_G ∫_{U_G} ∏_{Q ∈ G} (-1)^{|Q|-1} Y_Q · χ` [RS1, Proposition 4.2, Lemmas 4.2, 4.3];
  * `X_Q = (-1)^{|Q|-1} Y_Q` where `χ ≠ 0` [RS1, Proposition 4.3], by Kac's identity (4.35).

  Here `U_G = {u : Σ_{ℓ ∈ Q} u_ℓ = 0 for every block Q of G}` carries the image of Lebesgue
  measure under the parametrisation `embG G` by all coordinates except the smallest one of
  each block.
-/
import LeanAI.TwistedCorrelations.Proof.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

/-! ## The subspaces `U_G` -/

/-- The coordinates of `U_G`: all elements of `{1, …, c}` except the smallest one of each
block of `G`. -/
abbrev Free (G : Partn c) : Type := {ℓ : Fin c // IsFree G.parts ℓ}

/-- The point of `U_G` with the free coordinates `z`: the coordinate at the smallest element of
a block is minus the sum of the other coordinates of the block. -/
def embG (G : Partn c) (z : Free G → ℝ) : Fin c → ℝ :=
  fiberPt G.parts 0 0 z

/-- `∫_{U_G} ρ(u) χ(u) du`. -/
def subInt (G : Partn c) (ρ χ : (Fin c → ℝ) → ℂ) : ℂ :=
  ∫ z : Free G → ℝ, ρ (embG G z) * χ (embG G z)

/-- `Σ_{ℓ ∈ P} u_ℓ`. -/
def bsum (P : Finset (Fin c)) (u : Fin c → ℝ) : ℝ :=
  ∑ ℓ ∈ P, u ℓ

/-! ## The left side: partitions `F` and matchings of their blocks -/

/-- The Möbius function of one block of size `k`, `(-1)^(k-1) (k-1)!`; it is `1` for `k = 0`. -/
def mu1 (k : ℕ) : ℤ :=
  (-1) ^ (k - 1) * ((k - 1).factorial : ℤ)

/-- `F` refines `G`, and each block of `G` is the union of one or two blocks of `F`.  For fixed
`F`, these `G` correspond to the matchings of the blocks of `F`. -/
def Pairing (F G : Partn c) : Prop :=
  F ≤ G ∧ ∀ Q ∈ G.parts, (F.parts.filter (· ⊆ Q)).card ≤ 2

/-- The partitions `G` that pair the blocks of `F`. -/
def pairings (F : Partn c) : Finset (Partn c) := by
  classical exact Finset.univ.filter (Pairing F)

/-- The partitions `F` whose blocks are paired by `G`. -/
def pairedBy (G : Partn c) : Finset (Partn c) := by
  classical exact Finset.univ.filter fun F => Pairing F G

/-- The weight of a block `Q` of `G`: `1` if `Q` is a block of `F`, and `|Σ_{ℓ ∈ P} u_ℓ|` if
`Q` is the union of two blocks `P, P'` of `F`.  It is written symmetrically in `P, P'`, as
`(|Σ_P u| + |Σ_{P'} u|)/2`; on `U_G` the two sums are opposite. -/
def lw (F : Partn c) (Q : Finset (Fin c)) (u : Fin c → ℝ) : ℝ := by
  classical exact
    if Q ∈ F.parts then 1 else (∑ P ∈ F.parts.filter (· ⊆ Q), |bsum P u|) / 2

/-- `∏_{t} |y_t|` of the left side, as a function on `U_G`. -/
def pw (F G : Partn c) (u : Fin c → ℝ) : ℝ :=
  ∏ Q ∈ G.parts, lw F Q u

/-- `X_Q(u)` of [RS1, (4.18)]: `μ(|Q|) + Σ_{Q = A ⊔ A'} μ(|A|) μ(|A'|) |Σ_A u|`, the sum over
the splittings of `Q` into two non-empty sets.  Each splitting is counted once, through the
set `A` that contains the smallest element of `Q`; the term `A = Q` is `μ(|Q|)`. -/
def Xloc (Q : Finset (Fin c)) (u : Fin c → ℝ) : ℝ := by
  classical exact
    ∑ A ∈ Q.powerset.filter (fun A => ∃ h : Q.Nonempty, Q.min' h ∈ A),
      ((mu1 A.card * mu1 (Q \ A).card : ℤ) : ℝ) *
        (if A = Q then 1 else (|bsum A u| + |bsum (Q \ A) u|) / 2)

/-! ## The right side: permutations and their cycles -/

/-- `D_σ η = (η_{σ⁻¹ j} - η_j)_j`: the exponent in
`∏_i K(x_{σ i} - x_i) = ∫_{[-1/2,1/2]^c} e(x · D_σ η) dη`. -/
def Dσ (σ : Equiv.Perm (Fin c)) (η : Fin c → ℝ) : Fin c → ℝ :=
  fun j => η (σ⁻¹ j) - η j

/-- The cube `[-1/2, 1/2]^c`. -/
def box : Set (Fin c → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-1 / 2 : ℝ) (1 / 2)

/-- `∫_{[-1/2,1/2]^c} χ(D_σ η) dη`, the term of `σ` in `∫ W_c f_χ`. -/
def Jσ (σ : Equiv.Perm (Fin c)) (χ : (Fin c → ℝ) → ℂ) : ℂ :=
  ∫ η in box, χ (Dσ σ η)

/-- The partition of `{1, …, c}` into the cycles of `σ`. -/
def orb (σ : Equiv.Perm (Fin c)) : Partn c := by
  classical exact Finpartition.ofSetoid (Equiv.Perm.SameCycle.setoid σ)

/-- The permutations whose partition into cycles is `G`. -/
def cycClass (G : Partn c) : Finset (Equiv.Perm (Fin c)) := by
  classical exact Finset.univ.filter fun σ => orb σ = G

/-- `max_{1 ≤ j ≤ K+1} f j - min_{1 ≤ j ≤ K+1} f j`. -/
def walkRange (f : ℕ → ℝ) (K : ℕ) : ℝ :=
  (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun i => f (i + 1)) -
    (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (fun i => f (i + 1))

/-- `Σ_{i < j} u(σ^i m)`: the position after `j` steps of the walk along the cycle of `σ`
through `m`, with increments `u`. -/
def pathSum (σ : Equiv.Perm (Fin c)) (u : Fin c → ℝ) (m : Fin c) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, u ((σ ^ i) m)

/-- The factor of the cycle `Q` of `σ`: `max(0, 1 - V)`, where `V` is the range of the walk
along the cycle, started at the smallest element of `Q` [RS1, Lemma 4.3]. -/
def cycW (σ : Equiv.Perm (Fin c)) (Q : Finset (Fin c)) (u : Fin c → ℝ) : ℝ :=
  if h : Q.Nonempty then max 0 (1 - walkRange (pathSum σ u (Q.min' h)) (Q.card - 1)) else 1

/-- The density of the term of `σ` on `U_{orb σ}`. -/
def rho (σ : Equiv.Perm (Fin c)) (u : Fin c → ℝ) : ℝ :=
  ∏ Q ∈ (orb σ).parts, cycW σ Q u

/-- `Σ_{i < j} v_i`. -/
def psum {k : ℕ} (v : Fin k → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < j), v i

/-- `V(v) = max_{1 ≤ j ≤ k} Σ_{i<j} v_i - min_{1 ≤ j ≤ k} Σ_{i<j} v_i` [RS1, (4.31)]. -/
def Vord {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  walkRange (psum v) (k - 1)

/-- The orderings of `Q` that start with its smallest element; they correspond to the cyclic
orders of `Q`. -/
def ordsMin (Q : Finset (Fin c)) : Finset (Fin Q.card ≃ Q) := by
  classical exact Finset.univ.filter fun θ =>
    ∃ (h : Q.Nonempty) (h0 : 0 < Q.card), ((θ ⟨0, h0⟩ : Q) : Fin c) = Q.min' h

/-- `(-1)^{|Q|-1} Y_Q(u)` of [RS1, (4.20)], with `Y_Q` computed by [RS1, Lemma 4.3]:
`Y_Q = Σ_{cyclic orders θ of Q} max(0, 1 - V(u ∘ θ))`. -/
def Yloc (Q : Finset (Fin c)) (u : Fin c → ℝ) : ℝ :=
  (-1) ^ (Q.card - 1) * ∑ θ ∈ ordsMin Q, max 0 (1 - Vord fun i => u (θ i))

end TwistedCorrelations.Proof.RS41
