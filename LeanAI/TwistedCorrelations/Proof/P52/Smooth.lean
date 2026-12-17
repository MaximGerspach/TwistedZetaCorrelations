/-
  Integrating a test function over the variables of the blocks of `F_𝒜` and `F_ℬ` gives a
  test function of the variables in `𝒞 = (𝒜 ∪ ℬ)ᶜ`, with the same support condition.  This
  is what allows [RS1, Theorem 4.1] to be applied to `φ_{𝒜,ℬ}` in Proposition 5.2.
-/
import LeanAI.TwistedCorrelations.Proof.P52.Defs
import Mathlib.Analysis.Calculus.ContDiff.Convolution

open scoped BigOperators ContDiff Pointwise
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

namespace Smooth

/-! ## Parametric integrals of smooth compactly supported functions -/

section Parametric

variable {P G E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G} [IsLocallyFiniteMeasure μ]

/-- Differentiation under the integral sign: `p ↦ ∫ K p x ∂μ` is `C^m` if `(p, x) ↦ K p x`
is `C^m` and every `K p` vanishes outside a fixed compact set `k`. -/
theorem contDiff_integral_of_vanish {m : ℕ∞} {K : P → G → E} {k : Set G} (hk : IsCompact k)
    (hK0 : ∀ p x, x ∉ k → K p x = 0) (hK : ContDiff ℝ m ↿K) :
    ContDiff ℝ m fun p => ∫ x, K p x ∂μ := by
  -- `∫ K p x dx = ((fun _ => 1) ⋆ (fun x => K p (-x))) 0`.
  have key := contDiffOn_convolution_right_with_param_comp (μ := μ) (n := m)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (s := Set.univ)
    (v := fun _ : P => (0 : G)) contDiffOn_const (f := fun _ : G => (1 : ℝ))
    (g := fun p x => K p (-x)) (k := -k) isOpen_univ hk.neg ?_ (locallyIntegrable_const 1) ?_
  · rw [contDiffOn_univ] at key
    convert key using 2 with p
    simp [convolution]
  · intro p x _ hx
    exact hK0 p (-x) (by simpa using hx)
  · exact (hK.comp (contDiff_fst.prodMk contDiff_snd.neg)).contDiffOn

omit [NormedSpace ℝ P] [NormedSpace ℝ G] [BorelSpace G] [IsLocallyFiniteMeasure μ] in
/-- The partial integral `p ↦ ∫ Φ (p, x) ∂μ` of a function with compact support has compact
support. -/
theorem hasCompactSupport_integral {Φ : P × G → E} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport fun p => ∫ x, Φ (p, x) ∂μ := by
  refine HasCompactSupport.intro (hΦ.isCompact.image continuous_fst) fun p hp => ?_
  have h0 : ∀ x, Φ (p, x) = 0 := fun x => by
    by_contra h
    exact hp ⟨(p, x), subset_tsupport _ h, rfl⟩
  simp [h0]

/-- **The partial integral of a `C_c^m` function is `C_c^m`**: if `Φ : P × G → E` is `C^m`
with compact support, then so is `p ↦ ∫ Φ (p, x) ∂μ`. -/
theorem contDiff_integral_of_hasCompactSupport {m : ℕ∞} {Φ : P × G → E} (hΦ : ContDiff ℝ m Φ)
    (hc : HasCompactSupport Φ) :
    ContDiff ℝ m (fun p => ∫ x, Φ (p, x) ∂μ) ∧ HasCompactSupport fun p => ∫ x, Φ (p, x) ∂μ := by
  refine ⟨contDiff_integral_of_vanish (K := fun p x => Φ (p, x))
    (hc.isCompact.image continuous_snd) (fun p x hx => ?_) hΦ, hasCompactSupport_integral hc⟩
  by_contra h
  exact hx ⟨(p, x), subset_tsupport _ h, rfl⟩

end Parametric

/-- `IsTest` version: integrating a `C_c^∞` function of `(v, x) ∈ ℝᶜ × ℝ^ι` over `x` gives a
`C_c^∞` function of `v`. -/
theorem isTest_integral {c : ℕ} {ι : Type*} [Fintype ι] {K : (Fin c → ℝ) → (ι → ℝ) → ℂ}
    (hK : ContDiff ℝ ∞ ↿K) (hKc : HasCompactSupport ↿K) :
    IsTest fun v => ∫ x, K v x :=
  contDiff_integral_of_hasCompactSupport (Φ := ↿K) hK hKc

/-! ## The point `fiberPt` -/

/-- A coordinate in no block is that of `w`. -/
lemma fiberPt_of_forall_not_mem {Ps : Finset (Finset (Fin n))} (t : Finset (Fin n) → ℝ)
    (w : Fin n → ℝ) (x : {ℓ // IsFree Ps ℓ} → ℝ) {ℓ : Fin n} (h : ∀ P ∈ Ps, ℓ ∉ P) :
    fiberPt Ps t w x ℓ = w ℓ := by
  have h1 : ¬ IsFree Ps ℓ := fun ⟨P, hP, hℓ, _⟩ => h P hP hℓ
  have h2 : ¬ ∃ P ∈ Ps, ℓ ∈ P := fun ⟨P, hP, hℓ⟩ => h P hP hℓ
  simp [fiberPt, h1, h2]

/-- A free coordinate is the corresponding variable. -/
lemma fiberPt_free' {Ps : Finset (Finset (Fin n))} (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (x : {ℓ // IsFree Ps ℓ} → ℝ) (u : {ℓ // IsFree Ps ℓ}) : fiberPt Ps t w x u.1 = x u := by
  simp [fiberPt, u.2]

lemma embedC_orderIsoOfFin {c : ℕ} (C : Finset (Fin n)) (hc : C.card = c) (v : Fin c → ℝ)
    (i : Fin c) : embedC C hc v (C.orderIsoOfFin hc i) = v i := by
  unfold embedC
  rw [dite_eq_left (Finset.coe_mem _)]
  simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]

/-- The coordinates in `𝒞 = (𝒜 ∪ ℬ)ᶜ` lie in no block of `F_𝒜 ∪ F_ℬ`. -/
lemma not_mem_parts {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    {ℓ : Fin n} (hℓ : ℓ ∈ (A ∪ B)ᶜ) : ∀ P ∈ FA.parts ∪ FB.parts, ℓ ∉ P := by
  intro P hP hℓP
  rw [Finset.mem_compl, Finset.mem_union, not_or] at hℓ
  rcases Finset.mem_union.1 hP with hP | hP
  · exact hℓ.1 (FA.le hP hℓP)
  · exact hℓ.2 (FB.le hP hℓP)

lemma fiberPt_embedC {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (t : Finset (Fin n) → ℝ) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c) (v : Fin c → ℝ)
    (x : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) (i : Fin c) :
    fiberPt (FA.parts ∪ FB.parts) t (embedC _ hc v) x ((A ∪ B)ᶜ.orderIsoOfFin hc i) = v i := by
  rw [fiberPt_of_forall_not_mem _ _ _ (not_mem_parts FA FB (Finset.coe_mem _)),
    embedC_orderIsoOfFin]

/-- `(v, x) ↦ fiberPt Ps t (embedC C hc v) x` is smooth (it is affine). -/
lemma contDiff_fiberPt (Ps : Finset (Finset (Fin n))) (t : Finset (Fin n) → ℝ) {c : ℕ}
    {C : Finset (Fin n)} (hc : C.card = c) :
    ContDiff ℝ ∞ fun q : (Fin c → ℝ) × ({ℓ // IsFree Ps ℓ} → ℝ) =>
      fiberPt Ps t (embedC C hc q.1) q.2 := by
  refine contDiff_pi.2 fun ℓ => ?_
  unfold fiberPt
  by_cases h1 : IsFree Ps ℓ
  · simp only [dite_eq_left h1]
    exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
  simp only [dite_eq_right h1]
  by_cases h2 : ∃ P ∈ Ps, ℓ ∈ P
  · simp only [ite_eq_left h2]
    refine ContDiff.sum fun P _ => contDiff_const.sub (ContDiff.sum fun u _ => ?_)
    by_cases hu : u.1 ∈ P
    · simp only [hu, ite_true]
      exact (contDiff_apply ℝ ℝ u).comp contDiff_snd
    · simp only [hu, ite_false]
      exact contDiff_const
  simp only [ite_eq_right h2]
  unfold embedC
  by_cases h3 : ℓ ∈ C
  · simp only [dite_eq_left h3]
    exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
  · simp only [dite_eq_right h3]
    exact contDiff_const

end Smooth

open Smooth

-- `hAB` is not needed: the blocks of `F_𝒜 ∪ F_ℬ` avoid `𝒞` whether or not `𝒜, ℬ` are disjoint.
set_option linter.unusedVariables false in
/-- `v ↦ ∫ ∏_{P ∈ F_𝒜 ∪ F_ℬ} δ(t_P - Σ_{ℓ ∈ P} w_ℓ) ψ(w) dw_{𝒜 ∪ ℬ}`, with `w_𝒞 = v`, is in
`C_c^∞`. -/
theorem isTest_fiberInt {A B : Finset (Fin n)} (hAB : Disjoint A B) (FA : Finpartition A)
    (FB : Finpartition B) (t : Finset (Fin n) → ℝ) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ)
    {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c) :
    IsTest fun v : Fin c → ℝ => fiberInt (FA.parts ∪ FB.parts) t ψ (embedC _ hc v) := by
  -- `tsupport ψ` is bounded
  obtain ⟨R, hR⟩ := hψ.2.isCompact.isBounded.subset_closedBall (0 : Fin n → ℝ)
  have hR' : ∀ y, ψ y ≠ 0 → ‖y‖ ≤ max R 0 := fun y hy => by
    have := hR (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  refine isTest_integral (K := fun v x => ψ (fiberPt (FA.parts ∪ FB.parts) t (embedC _ hc v) x))
    (hψ.1.comp (contDiff_fiberPt _ t hc)) ?_
  refine HasCompactSupport.intro (isCompact_closedBall 0 (max R 0)) fun q hq => ?_
  by_contra h
  apply hq
  have hb := hR' _ h
  rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff,
    pi_norm_le_iff_of_nonneg (le_max_right _ _), pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  constructor
  · intro i
    rw [← fiberPt_embedC FA FB t hc q.1 q.2 i]
    exact (norm_le_pi_norm _ _).trans hb
  · intro u
    rw [← fiberPt_free' t (embedC _ hc q.1) q.2 u]
    exact (norm_le_pi_norm _ _).trans hb

set_option linter.unusedVariables false in
/-- The support condition `Σ|ξ_j| ≤ σ` passes to the function of the variables in `𝒞`. -/
theorem suppIn_fiberInt {A B : Finset (Fin n)} (hAB : Disjoint A B) (FA : Finpartition A)
    (FB : Finpartition B) (t : Finset (Fin n) → ℝ) {ψ : (Fin n → ℝ) → ℂ} {σ : ℝ}
    (hs : SuppIn σ ψ) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c) :
    SuppIn σ fun v : Fin c → ℝ => fiberInt (FA.parts ∪ FB.parts) t ψ (embedC _ hc v) := by
  intro v hv
  obtain ⟨x, hx⟩ : ∃ x, ψ (fiberPt (FA.parts ∪ FB.parts) t (embedC _ hc v) x) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv (by simp [fiberInt, h])
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (Finset.univ.map ((A ∪ B)ᶜ.orderEmbOfFin hc).toEmbedding))
    fun _ _ _ => abs_nonneg _).trans (hs _ hx))
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← fiberPt_embedC FA FB t hc v x i]
  simp

end TwistedCorrelations.Proof.P52
