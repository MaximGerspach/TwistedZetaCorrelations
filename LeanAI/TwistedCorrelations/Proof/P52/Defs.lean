/-
  Definitions for the proof of Proposition 6.2 [prop:5.2] of the paper (the identity
  `prop52_identity` in `Distinct.lean`).

  The proof follows the paper.  The main terms `MP T a b χ_F` are summed against `μ(F)`;
  the blocks of `F` that carry the factors of `a` and of `b` are collected into the sets
  `𝒜` and `ℬ`, and the remaining blocks partition `𝒞 = (𝒜 ∪ ℬ)ᶜ`; the variables in
  `𝒜 ∪ ℬ` are integrated first, which produces the function `φ_{𝒜,ℬ}` of the variables in
  `𝒞`; [RS1, Theorem 4.1] is applied to it; and the result is regrouped according to
  `c = |𝒞|`.

  One step is done in a different order than in the paper: each main term is first
  written as an integral over an affine subspace (as in the proof of [RS1, Theorem 4.1],
  `RS41/Pairs.lean`), before the regrouping.  This avoids renumbering the variables
  `y_t` of the pairs, whose numbering depends on how the blocks of `F` are enumerated.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Main

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

/-! ## Affine subspaces -/

/-- The point of `{u : Σ_{ℓ ∈ Q} u_ℓ = t Q for every block Q of G}` with the free
coordinates `z`. -/
def affPt (G : Partn n) (t : Finset (Fin n) → ℝ) (z : Free G → ℝ) : Fin n → ℝ :=
  fiberPt G.parts t 0 z

/-- `∫ ρ ψ` over the affine subspace `{u : Σ_{ℓ ∈ Q} u_ℓ = t Q for Q ∈ G}`. -/
def affInt (G : Partn n) (t : Finset (Fin n) → ℝ) (ρ ψ : (Fin n → ℝ) → ℂ) : ℂ :=
  ∫ z : Free G → ℝ, ρ (affPt G t z) * ψ (affPt G t z)

/-- The pairings of the blocks of `F` (see `RS41.pairings`) that leave every block in `S`
unpaired. -/
def pairingsFix (F : Partn n) (S : Finset (Finset (Fin n))) : Finset (Partn n) := by
  classical exact (pairings F).filter fun G => ∀ P ∈ S, P ∈ G.parts

/-! ## The arithmetic data -/

/-- The tuples `(m_P)_{P ∈ S}` of divisors of `k` with `∏_P m_P = k`. -/
def mSet (k : ℕ) (S : Finset (Finset (Fin n))) : Finset (S → ℕ) :=
  (Fintype.piFinset fun _ : S => k.divisors).filter fun m => ∏ P, m P = k

/-- `∏_{P ∈ S} (-Λ(m_P)/log T)`. -/
def coef (T : ℝ) (S : Finset (Finset (Fin n))) (m : S → ℕ) : ℂ :=
  ∏ P, ((-(vonMangoldt (m P) / Real.log T) : ℝ) : ℂ)

/-- The prescribed block sums: `-log m_P / log T` on the blocks of `SA`, `log m_P / log T`
on the blocks of `SB`, and `0` on all other sets (as in `phiAB`). -/
def tBlk (T : ℝ) (SA SB : Finset (Finset (Fin n))) (mA : SA → ℕ) (mB : SB → ℕ)
    (P : Finset (Fin n)) : ℝ :=
  if h : P ∈ SA then -(Real.log (mA ⟨P, h⟩) / Real.log T)
  else if h' : P ∈ SB then Real.log (mB ⟨P, h'⟩) / Real.log T else 0

/-! ## Gluing partitions of `𝒜`, `ℬ` and `𝒞 = (𝒜 ∪ ℬ)ᶜ` -/

/-- The coordinates of `u` in `C`, in increasing order (the inverse of `embedC`). -/
def restrictC {C : Finset (Fin n)} {c : ℕ} (hc : C.card = c) (u : Fin n → ℝ) : Fin c → ℝ :=
  fun i => u (C.orderEmbOfFin hc i)

/-- A subset of `{1, …, c}`, seen as a subset of `C` through the increasing enumeration. -/
def liftC {C : Finset (Fin n)} {c : ℕ} (hc : C.card = c) (S : Finset (Fin c)) : Finset (Fin n) :=
  S.map (C.orderEmbOfFin hc).toEmbedding

/-- The block through `ℓ` of the partition of `{1, …, n}` glued from `F_𝒜`, `F_ℬ` and the
partition `G` of `{1, …, c} ≅ 𝒞`. -/
def gluePart {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) {c : ℕ}
    (hc : ((A ∪ B)ᶜ).card = c) (G : Partn c) (ℓ : Fin n) : Finset (Fin n) :=
  if ℓ ∈ A then FA.part ℓ
  else if ℓ ∈ B then FB.part ℓ
  else if h : ℓ ∈ (A ∪ B)ᶜ then liftC hc (G.part (((A ∪ B)ᶜ.orderIsoOfFin hc).symm ⟨ℓ, h⟩))
  else ∅

/-- The partition of `{1, …, n}` glued from `F_𝒜`, `F_ℬ` and `G`.  (Defined for all `A, B`;
it is the intended partition when `A` and `B` are disjoint.) -/
def glue {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) {c : ℕ}
    (hc : ((A ∪ B)ᶜ).card = c) (G : Partn c) : Partn n := by
  classical exact Finpartition.ofSetoid (Setoid.ker (gluePart FA FB hc G))

/-- `φ_{𝒜,ℬ}^{(q)}` as a function of the `c = |𝒞|` variables in `𝒞`, in increasing order. -/
def chiAB (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (A B : Finset (Fin n)) :
    (Fin ((A ∪ B)ᶜ.card) → ℝ) → ℂ :=
  fun v => phiAB T a b ψ A B (embedC _ rfl v)

end TwistedCorrelations.Proof.P52
