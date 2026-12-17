/-
  Section 6 of the paper: the merged weights `h_{F,j} = ∏_{ℓ ∈ F_j} h_ℓ` (as convolutions
  of the `g_ℓ`).
-/
import LeanAI.TwistedCorrelations.Proof.Sec6.Basic

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Weights

/-- `f ∈ C_c^∞(ℝ)`. -/
def IsW (f : ℝ → ℂ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f

theorem convList_cons_cons (f g : ℝ → ℂ) (l : List (ℝ → ℂ)) :
    convList (f :: g :: l) =
      convolution f (convList (g :: l)) (ContinuousLinearMap.mul ℝ ℂ) volume := rfl

/-- The integrand of `hOf f r` is integrable for continuous compactly supported `f`. -/
theorem integrable_hOf_integrand {f : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f)
    (r : ℂ) : Integrable (fun u : ℝ => f u * Complex.exp (Complex.I * r * u)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · fun_prop
  · exact hcf.mul_right

/-- The transform of a convolution is the product of the transforms, for every complex `r`. -/
theorem hOf_convolution {f h : ℝ → ℂ} (hf : Continuous f) (hcf : HasCompactSupport f)
    (hh : Continuous h) (hch : HasCompactSupport h) (r : ℂ) :
    hOf (convolution f h (ContinuousLinearMap.mul ℝ ℂ) volume) r = hOf f r * hOf h r := by
  have key : (fun u : ℝ => convolution f h (ContinuousLinearMap.mul ℝ ℂ) volume u
      * Complex.exp (Complex.I * r * u)) =
      convolution (fun t : ℝ => f t * Complex.exp (Complex.I * r * t))
        (fun s : ℝ => h s * Complex.exp (Complex.I * r * s))
        (ContinuousLinearMap.mul ℝ ℂ) volume := by
    funext u
    simp only [convolution_def, ContinuousLinearMap.mul_apply']
    rw [← integral_mul_const]
    congr 1
    funext t
    have : Complex.exp (Complex.I * r * u) =
        Complex.exp (Complex.I * r * t) * Complex.exp (Complex.I * r * ((u - t : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  unfold hOf
  rw [key, integral_convolution (ContinuousLinearMap.mul ℝ ℂ)
    (integrable_hOf_integrand hf hcf r) (integrable_hOf_integrand hh hch r)]
  rfl

/-- The convolution of a non-empty list of `C_c^∞` functions is `C_c^∞`, and its transform is
the product of the transforms. -/
theorem convList_spec : ∀ (l : List (ℝ → ℂ)), l ≠ [] → (∀ f ∈ l, IsW f) →
    IsW (convList l) ∧ ∀ r, hOf (convList l) r = (l.map fun f => hOf f r).prod
  | [], h, _ => absurd rfl h
  | [f], _, hl => ⟨hl f (by simp), fun r => by simp [convList]⟩
  | f :: g :: l, _, hl => by
    obtain ⟨ih1, ih2⟩ :=
      convList_spec (g :: l) (by simp) (fun f hf => hl f (List.mem_cons_of_mem _ hf))
    have hf := hl f (by simp)
    rw [convList_cons_cons]
    refine ⟨⟨?_, ?_⟩, fun r => ?_⟩
    · exact hf.2.contDiff_convolution_left _ hf.1 ih1.1.continuous.locallyIntegrable
    · exact hf.2.convolution _ ih1.2
    · rw [hOf_convolution hf.1.continuous hf.2 ih1.1.continuous ih1.2, ih2 r]
      simp

theorem prod_map_sort {α M : Type*} [CommMonoid M] [LinearOrder α] (s : Finset α)
    (f : α → M) : ((s.sort (· ≤ ·)).map f).prod = ∏ x ∈ s, f x := by
  rw [((s.sort_perm_toList (· ≤ ·)).map f).prod_eq, Finset.prod_map_toList]

/-- `gF F g j` is in `C_c^∞` and its transform is the product over the block. -/
theorem gF_spec {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : AreWeights g) (F : Partn n)
    (j : Fin F.parts.card) :
    IsW (gF F g j) ∧
      ∀ r, hOf (gF F g j) r = ∏ ℓ ∈ (F.parts.equivFin.symm j).1, hOf (g ℓ) r := by
  have hne : (F.parts.equivFin.symm j).1.Nonempty :=
    F.nonempty_of_mem_parts (F.parts.equivFin.symm j).2
  have hl : ((F.parts.equivFin.symm j).1.sort (· ≤ ·)).map g ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [List.length_map, Finset.length_sort]
    exact hne.card_pos
  have hW : ∀ f ∈ ((F.parts.equivFin.symm j).1.sort (· ≤ ·)).map g, IsW f := by
    intro f hf
    obtain ⟨ℓ, -, rfl⟩ := List.mem_map.1 hf
    exact hg ℓ
  obtain ⟨h1, h2⟩ := convList_spec _ hl hW
  refine ⟨h1, fun r => ?_⟩
  unfold gF
  rw [h2 r, List.map_map]
  exact prod_map_sort _ (fun ℓ => hOf (g ℓ) r)

end Weights

open Weights

/-- The transform of a merged weight is the product of the transforms of its factors,
`h_{F,j}(r) = ∏_{ℓ ∈ F_j} h_ℓ(r)`, for every complex `r`. -/
theorem hOf_gF {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : AreWeights g) (F : Partn n)
    (j : Fin F.parts.card) (r : ℂ) :
    hOf (gF F g j) r = ∏ ℓ ∈ (F.parts.equivFin.symm j).1, hOf (g ℓ) r :=
  (gF_spec hg F j).2 r

/-- The merged weights are again in `C_c^∞(ℝ)`. -/
theorem areWeights_gF {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : AreWeights g) (F : Partn n) :
    AreWeights (gF F g) :=
  fun j => (gF_spec hg F j).1

/-- Merging the weights does not change `k(𝐡)`. -/
theorem kOf_gF {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : AreWeights g) (F : Partn n) :
    kOf (gF F g) = kOf g := by
  unfold kOf
  congr 1
  funext r
  simp_rw [hOf_gF hg F]
  rw [Equiv.prod_comp F.parts.equivFin.symm (fun P => ∏ ℓ ∈ P.1, hOf (g ℓ) (r : ℂ)),
    Finset.prod_coe_sort F.parts (fun P => ∏ ℓ ∈ P, hOf (g ℓ) (r : ℂ))]
  conv_rhs => rw [← F.biUnion_parts]
  rw [Finset.prod_biUnion F.disjoint]
  rfl

end TwistedCorrelations.Proof
