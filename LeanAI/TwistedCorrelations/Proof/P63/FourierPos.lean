/-
  Fourier inversion in the block variables, for `c = |𝒞| ≥ 1`: the paper's
  `δ(v) = ∫ e(± y v) dy` step in the proof of `f̃_c^{(q)} = f_c^{(q)}`.

  Write `𝒞 = (𝒜 ∪ ℬ)ᶜ`, `c₀ = min 𝒞`, and let `P` run over the blocks of `F_𝒜` and `F_ℬ`.
  * The point `W(s, v', q)` of `{Σ_ℓ w_ℓ = -L}` with block sums `s_P`, free block coordinates
    `q` (`fiberPt`) and coordinates `(-L - Σ s - Σ v', v')` on `𝒞` (`WL`) parametrises the
    hyperplane with Lebesgue measure: `(s, v', q) ↦ tail W` preserves volume (`measurePreserving_Ψ`;
    a shear, a relabelling of the coordinates, and moving the eliminated coordinate from `c₀`
    to `0`, `measurePreserving_tail_insertNth`).
  * Hence `Fq(y) = ∫ e(-⟨y, s⟩) D(s) ds` with `D(s) = ∫ ψ(W(s, ·)) e(-⟨x, w_𝒞⟩)`, a `C_c^∞`
    function of `s` (`Fq_eq_hatF`), so `Fq` is integrable and Fourier inversion
    (`fourier_inversion`, on `ι → ℝ` for any finite `ι`) gives `∫ e(⟨y, s⟩) Fq(y) dy = D(s)`.
  * For `Σ_P s_P = -L`, `D(s)` is the right side (Fubini).

  The helper lemmas are in the namespace `FourierPos`.
-/
import LeanAI.TwistedCorrelations.Proof.P63.Defs

open scoped BigOperators ContDiff FourierTransform RealInnerProductSpace
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P63

open RS41 P52

variable {n : ℕ}

namespace FourierPos

/-! ## Fourier inversion on `ι → ℝ` -/

section Fourier

variable {ι : Type*} [Fintype ι]

/-- `ĝ(w) = ∫ g(v) e(-w·v) dv`, the Fourier transform on `ι → ℝ`. -/
def hatF (g : (ι → ℝ) → ℂ) (w : ι → ℝ) : ℂ :=
  ∫ v : ι → ℝ, g v * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v i : ℂ)))

lemma integral_euclidean' (F : EuclideanSpace ℝ ι → ℂ) :
    ∫ v, F v = ∫ v : ι → ℝ, F (WithLp.toLp 2 v) :=
  ((PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding F).symm

lemma fourier_euclidean_toLp' (g : (ι → ℝ) → ℂ) (w : ι → ℝ) :
    𝓕 (fun v : EuclideanSpace ℝ ι => g (WithLp.ofLp v)) (WithLp.toLp 2 w) = hatF g w := by
  rw [Real.fourier_eq, integral_euclidean', hatF]
  congr 1
  ext v
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

lemma fourierInv_euclidean_toLp' (F : EuclideanSpace ℝ ι → ℂ) (v₀ : ι → ℝ) :
    𝓕⁻ F (WithLp.toLp 2 v₀) = ∫ w : ι → ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v₀ i : ℂ)) *
        F (WithLp.toLp 2 w) := by
  rw [Real.fourierInv_eq, integral_euclidean']
  congr 1
  ext w
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  rw [Finset.sum_congr rfl fun x _ => mul_comm (v₀ x : ℂ) (w x : ℂ)]
  ring

variable {g : (ι → ℝ) → ℂ}

/-- The Schwartz function on `EuclideanSpace ℝ ι` attached to `g ∈ C_c^∞`. -/
def schw (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    SchwartzMap (EuclideanSpace ℝ ι) ℂ :=
  HasCompactSupport.toSchwartzMap (f := fun v : EuclideanSpace ℝ ι => g (WithLp.ofLp v))
    (hgc.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph)
    (hg.comp PiLp.contDiff_ofLp)

lemma hatF_eq_schw (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    hatF g = fun w => 𝓕 (schw hg hgc) (WithLp.toLp 2 w) := by
  ext w
  rw [SchwartzMap.fourier_coe, ← fourier_euclidean_toLp']
  rfl

/-- `ĝ` is integrable for `g ∈ C_c^∞`. -/
lemma integrable_hatF (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable (hatF g) := by
  rw [hatF_eq_schw hg hgc]
  exact ((PiLp.volume_preserving_toLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding).2
    (𝓕 (schw hg hgc)).integrable

/-- **Fourier inversion** on `ι → ℝ`: `∫ e(w·v₀) ĝ(w) dw = g(v₀)` for `g ∈ C_c^∞`. -/
theorem fourier_inversion (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (v₀ : ι → ℝ) :
    ∫ w : ι → ℝ, Complex.exp (2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v₀ i : ℂ)) *
      hatF g w = g v₀ := by
  set S := schw hg hgc
  have h1 : 𝓕⁻ (𝓕 (S : EuclideanSpace ℝ ι → ℂ)) = S :=
    S.continuous.fourierInv_fourier_eq S.integrable (𝓕 S).integrable
  have h2 := congrFun h1 (WithLp.toLp 2 v₀)
  rw [fourierInv_euclidean_toLp'] at h2
  rw [hatF_eq_schw hg hgc]
  exact h2.trans rfl

end Fourier

/-! ## The hyperplane: moving the eliminated coordinate -/

section Hyperplane

/-- `(t, r) ↦ (a - t - Σ r, r)` preserves Lebesgue measure. -/
lemma measurePreserving_reflect {m : ℕ} (a : ℝ) :
    MeasurePreserving (fun p : ℝ × (Fin m → ℝ) => (a - p.1 - ∑ i, p.2 i, p.2))
      (volume.prod volume) (volume.prod volume) := by
  have hg : ∀ r : Fin m → ℝ, MeasurePreserving (fun t : ℝ => a - t - ∑ i, r i) volume volume :=
    fun r => (measurePreserving_sub_right volume (∑ i, r i)).comp
      (Measure.measurePreserving_sub_left volume a)
  have hgm : Measurable (Function.uncurry fun (r : Fin m → ℝ) (t : ℝ) => a - t - ∑ i, r i) := by
    refine Continuous.measurable ?_
    fun_prop
  have hS := (MeasurePreserving.id (volume : Measure (Fin m → ℝ))).skew_product hgm
    (Filter.Eventually.of_forall fun r => (hg r).map_eq)
  exact (Measure.measurePreserving_swap.comp hS).comp Measure.measurePreserving_swap

/-- Moving the eliminated coordinate of the hyperplane `Σ w = a` from `ℓ₀` to `0`:
`z ↦ tail (insertNth ℓ₀ (a - Σ z) z)` preserves Lebesgue measure. -/
theorem measurePreserving_tail_insertNth {m : ℕ} (ℓ₀ : Fin (m + 1)) (a : ℝ) :
    MeasurePreserving
      (fun z : Fin m → ℝ => Fin.tail (Fin.insertNth (α := fun _ => ℝ) ℓ₀ (a - ∑ i, z i) z))
      volume volume := by
  induction ℓ₀ using Fin.cases with
  | zero =>
    simp only [Fin.insertNth_zero', Fin.tail_cons]
    exact MeasurePreserving.id _
  | succ k =>
    cases m with
    | zero => exact k.elim0
    | succ m =>
    have e : (fun z : Fin (m + 1) → ℝ =>
        Fin.tail (Fin.insertNth (α := fun _ => ℝ) k.succ (a - ∑ i, z i) z)) =
        (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm ∘
          (fun p : ℝ × (Fin m → ℝ) => (a - p.1 - ∑ i, p.2 i, p.2)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0) := by
      funext z
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply]
      conv_lhs => rw [← Fin.cons_self_tail z, Fin.insertNth_succ_cons, Fin.tail_cons]
      rw [Fin.sum_univ_succ, sub_sub]
      rfl
    rw [e]
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) k).symm.comp
      ((measurePreserving_reflect a).comp (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0))

end Hyperplane

/-! ## `fiberPt` for a family of pairwise disjoint blocks -/

section Family

variable {Ps : Finset (Finset (Fin n))}
  (hd : ∀ P ∈ Ps, ∀ Q ∈ Ps, ∀ ℓ, ℓ ∈ P → ℓ ∈ Q → P = Q)
include hd

/-- In a block, the free coordinates are the elements other than the smallest one. -/
lemma isFree_iff_ne_min {P : Finset (Fin n)} (hP : P ∈ Ps) {ℓ : Fin n} (hℓ : ℓ ∈ P) :
    IsFree Ps ℓ ↔ ℓ ≠ P.min' ⟨ℓ, hℓ⟩ := by
  constructor
  · rintro ⟨Q, hQ, hℓQ, ℓ', hℓ', hlt⟩ heq
    rw [hd Q hQ P hP ℓ hℓQ hℓ] at hℓ'
    exact absurd hlt (not_lt.2 (heq.trans_le (P.min'_le ℓ' hℓ')))
  · intro hne
    exact ⟨P, hP, hℓ, P.min' _, P.min'_mem _, lt_of_le_of_ne (P.min'_le ℓ hℓ) (Ne.symm hne)⟩

lemma filter_mem_eq {P : Finset (Fin n)} (hP : P ∈ Ps) {ℓ : Fin n} (hℓ : ℓ ∈ P) :
    Ps.filter (ℓ ∈ ·) = {P} := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hQ, hℓQ⟩
    exact hd Q hQ P hP ℓ hℓQ hℓ
  · rintro rfl
    exact ⟨hP, hℓ⟩

lemma not_isFree_min {P : Finset (Fin n)} (hP : P ∈ Ps) (hne : P.Nonempty) :
    ¬ IsFree Ps (P.min' hne) := by
  rw [isFree_iff_ne_min hd hP (P.min'_mem hne)]
  simp

/-- The value of `fiberPt` at the smallest element of a block. -/
lemma fiberPt_min (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ) (v : {ℓ // IsFree Ps ℓ} → ℝ)
    {P : Finset (Fin n)} (hP : P ∈ Ps) (hne : P.Nonempty) :
    fiberPt Ps t w v (P.min' hne) = t P - ∑ u : {ℓ // IsFree Ps ℓ}, if u.1 ∈ P then v u else 0 :=
  Fubini.fiberPt_of_filter_eq (not_isFree_min hd hP hne) (filter_mem_eq hd hP (P.min'_mem hne))

/-- The sum over a block is the sum over its free elements plus the value at its smallest
element. -/
lemma sum_free_add {P : Finset (Fin n)} (hP : P ∈ Ps) (hne : P.Nonempty) (f : Fin n → ℝ) :
    (∑ u : {ℓ // IsFree Ps ℓ}, if u.1 ∈ P then f u.1 else 0) + f (P.min' hne) =
      ∑ ℓ ∈ P, f ℓ := by
  have h1 : (∑ u : {ℓ // IsFree Ps ℓ}, if u.1 ∈ P then f u.1 else 0) =
      ∑ ℓ ∈ P.erase (P.min' hne), f ℓ := by
    rw [← Finset.sum_subtype (Finset.univ.filter (IsFree Ps)) (by simp)
      (fun ℓ => if ℓ ∈ P then f ℓ else 0), ← Finset.sum_filter]
    congr 1
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hfree, hℓ⟩
      exact ⟨(isFree_iff_ne_min hd hP hℓ).1 hfree, hℓ⟩
    · rintro ⟨hne', hℓ⟩
      exact ⟨(isFree_iff_ne_min hd hP hℓ).2 hne', hℓ⟩
  rw [h1, Finset.sum_erase_add _ _ (P.min'_mem hne)]

/-- The block sums of `fiberPt` are the prescribed values `t`. -/
lemma sum_fiberPt (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ) (v : {ℓ // IsFree Ps ℓ} → ℝ)
    {P : Finset (Fin n)} (hP : P ∈ Ps) (hne : P.Nonempty) :
    ∑ ℓ ∈ P, fiberPt Ps t w v ℓ = t P := by
  rw [← sum_free_add hd hP hne, fiberPt_min hd t w v hP hne]
  have : ∀ u : {ℓ // IsFree Ps ℓ},
      (if u.1 ∈ P then fiberPt Ps t w v u.1 else 0) = if u.1 ∈ P then v u else 0 :=
    fun u => by rw [Fubini.fiberPt_of_isFree u.2]
  rw [Finset.sum_congr rfl fun u _ => this u]
  ring

end Family

/-! ## The blocks of `F_𝒜` and `F_ℬ` -/

section Blocks

variable {A B : Finset (Fin n)} {FA : Finpartition A} {FB : Finpartition B}

/-- The block (a set of coordinates) indexed by `P : Blocks FA FB`. -/
def blk : Blocks FA FB → Finset (Fin n) := Sum.elim Subtype.val Subtype.val

lemma blk_mem (P : Blocks FA FB) : blk P ∈ FA.parts ∪ FB.parts := by
  rcases P with P | P
  · exact Finset.mem_union_left _ P.2
  · exact Finset.mem_union_right _ P.2

lemma blk_nonempty (P : Blocks FA FB) : (blk P).Nonempty := by
  rcases P with P | P
  · exact FA.nonempty_of_mem_parts P.2
  · exact FB.nonempty_of_mem_parts P.2

lemma blk_subset (P : Blocks FA FB) : blk P ⊆ A ∪ B := by
  rcases P with P | P
  · exact fun ℓ h => Finset.mem_union_left _ (FA.le P.2 h)
  · exact fun ℓ h => Finset.mem_union_right _ (FB.le P.2 h)

variable (FA FB) in
/-- Two blocks of `F_𝒜 ∪ F_ℬ` with a common element coincide. -/
lemma eq_of_mem_parts (hAB : Disjoint A B) :
    ∀ P ∈ FA.parts ∪ FB.parts, ∀ Q ∈ FA.parts ∪ FB.parts, ∀ ℓ, ℓ ∈ P → ℓ ∈ Q → P = Q := by
  intro P hP Q hQ ℓ hℓP hℓQ
  rcases Finset.mem_union.1 hP with hP | hP <;> rcases Finset.mem_union.1 hQ with hQ | hQ
  · exact (FA.part_eq_of_mem hP hℓP).symm.trans (FA.part_eq_of_mem hQ hℓQ)
  · exact absurd (FB.le hQ hℓQ) (Finset.disjoint_left.1 hAB (FA.le hP hℓP))
  · exact absurd (FB.le hP hℓP) (Finset.disjoint_left.1 hAB (FA.le hQ hℓQ))
  · exact (FB.part_eq_of_mem hP hℓP).symm.trans (FB.part_eq_of_mem hQ hℓQ)

lemma blk_injective (hAB : Disjoint A B) : Function.Injective (blk (FA := FA) (FB := FB)) := by
  have key : ∀ (P : {P // P ∈ FA.parts}) (Q : {P // P ∈ FB.parts}), P.1 ≠ Q.1 := by
    intro P Q h
    obtain ⟨ℓ, hℓ⟩ := FA.nonempty_of_mem_parts P.2
    exact Finset.disjoint_left.1 hAB (FA.le P.2 hℓ) (FB.le Q.2 (h ▸ hℓ))
  rintro (P | P) (Q | Q) h <;> simp only [blk, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd h (key P Q)
  · exact absurd h.symm (key Q P)
  · exact congrArg Sum.inr (Subtype.ext h)

lemma tOf_blk (hAB : Disjoint A B) (s : Blocks FA FB → ℝ) (P : Blocks FA FB) :
    tOf s (blk P) = s P := by
  rcases P with ⟨P, hP⟩ | ⟨P, hP⟩
  · simp [blk, tOf, hP]
  · have hPA : P ∉ FA.parts := fun h => by
      obtain ⟨ℓ, hℓ⟩ := FB.nonempty_of_mem_parts hP
      exact Finset.disjoint_left.1 hAB (FA.le h hℓ) (FB.le hP hℓ)
    simp [blk, tOf, hP, hPA]

/-- Summing over the blocks containing `ℓ` picks the block of `ℓ`. -/
lemma sum_blk_ite (hAB : Disjoint A B) (ℓ : Fin n) (f : Blocks FA FB → ℝ) :
    ∑ P, (if ℓ ∈ blk P then f P else 0) =
      if hA : ℓ ∈ A then f (Sum.inl ⟨FA.part ℓ, FA.part_mem.2 hA⟩)
      else if hB : ℓ ∈ B then f (Sum.inr ⟨FB.part ℓ, FB.part_mem.2 hB⟩) else 0 := by
  have hA' : ∀ g : {P // P ∈ FA.parts} → ℝ,
      ∑ P : {P // P ∈ FA.parts}, (if ℓ ∈ blk (Sum.inl P : Blocks FA FB) then g P else 0) =
        if hA : ℓ ∈ A then g ⟨FA.part ℓ, FA.part_mem.2 hA⟩ else 0 := by
    intro g
    split_ifs with hA
    · rw [Finset.sum_eq_single ⟨FA.part ℓ, FA.part_mem.2 hA⟩]
      · exact ite_eq_left (FA.mem_part hA)
      · intro P _ hne
        exact ite_eq_right fun h => hne (Subtype.ext (FA.part_eq_of_mem P.2 h).symm)
      · simp
    · exact Finset.sum_eq_zero fun P _ => ite_eq_right fun h => hA (FA.le P.2 h)
  have hB' : ∀ g : {P // P ∈ FB.parts} → ℝ,
      ∑ P : {P // P ∈ FB.parts}, (if ℓ ∈ blk (Sum.inr P : Blocks FA FB) then g P else 0) =
        if hB : ℓ ∈ B then g ⟨FB.part ℓ, FB.part_mem.2 hB⟩ else 0 := by
    intro g
    split_ifs with hB
    · rw [Finset.sum_eq_single ⟨FB.part ℓ, FB.part_mem.2 hB⟩]
      · exact ite_eq_left (FB.mem_part hB)
      · intro P _ hne
        exact ite_eq_right fun h => hne (Subtype.ext (FB.part_eq_of_mem P.2 h).symm)
      · simp
    · exact Finset.sum_eq_zero fun P _ => ite_eq_right fun h => hB (FB.le P.2 h)
  rw [Fintype.sum_sum_type, hA' fun P => f (Sum.inl P), hB' fun P => f (Sum.inr P)]
  by_cases hA : ℓ ∈ A
  · have hB : ℓ ∉ B := Finset.disjoint_left.1 hAB hA
    simp [hA, hB]
  · by_cases hB : ℓ ∈ B <;> simp [hA, hB]

lemma exists_mem_blk {ℓ : Fin n} (h : ℓ ∈ A ∪ B) : ∃ P : Blocks FA FB, ℓ ∈ blk P := by
  rcases Finset.mem_union.1 h with h | h
  · exact ⟨Sum.inl ⟨FA.part ℓ, FA.part_mem.2 h⟩, FA.mem_part h⟩
  · exact ⟨Sum.inr ⟨FB.part ℓ, FB.part_mem.2 h⟩, FB.mem_part h⟩

/-- Each element of `𝒜 ∪ ℬ` lies in exactly one block. -/
lemma sum_blk_ite_const (hAB : Disjoint A B) {ℓ : Fin n} (h : ℓ ∈ A ∪ B) (a : ℝ) :
    ∑ P : Blocks FA FB, (if ℓ ∈ blk P then a else 0) = a := by
  rw [sum_blk_ite hAB ℓ fun _ => a]
  rcases Finset.mem_union.1 h with h | h
  · simp [h]
  · by_cases hA : ℓ ∈ A <;> simp [hA, h]

lemma sum_embedC_mul {c : ℕ} (C : Finset (Fin n)) (hc : C.card = c) (x : Fin c → ℝ)
    (w : Fin n → ℝ) : ∑ ℓ, embedC C hc x ℓ * w ℓ = ∑ i, x i * w (C.orderEmbOfFin hc i) := by
  have h1 := Finset.sum_map Finset.univ (C.orderEmbOfFin hc).toEmbedding
    (fun ℓ => embedC C hc x ℓ * w ℓ)
  rw [Finset.map_orderEmbOfFin_univ] at h1
  simp only [RelEmbedding.coe_toEmbedding, Fubini.embedC_orderEmbOfFin] at h1
  rw [← h1]
  refine (Finset.sum_subset (Finset.subset_univ C) fun ℓ _ hℓ => ?_).symm
  rw [Fubini.embedC_of_notMem hc x hℓ, zero_mul]

/-- `z(y, x)` is `y_P` on the block `P` plus `x` placed on `𝒞`. -/
lemma zPoint_eq (hAB : Disjoint A B) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c) (y : Blocks FA FB → ℝ)
    (x : Fin c → ℝ) (ℓ : Fin n) :
    zPoint FA FB hc y x ℓ = ∑ P, (if ℓ ∈ blk P then y P else 0) + embedC _ hc x ℓ := by
  rw [sum_blk_ite hAB]
  unfold zPoint embedC
  by_cases hA : ℓ ∈ A
  · simp [hA]
  · by_cases hB : ℓ ∈ B <;> simp [hA, hB]

/-- `⟨z(y, x), w⟩ = Σ_P y_P Σ_{ℓ ∈ P} w_ℓ + Σ_i x_i w_{𝒞_i}`. -/
theorem sum_zPoint_mul (hAB : Disjoint A B) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c)
    (y : Blocks FA FB → ℝ) (x : Fin c → ℝ) (w : Fin n → ℝ) :
    ∑ ℓ, zPoint FA FB hc y x ℓ * w ℓ =
      ∑ P, y P * ∑ ℓ ∈ blk P, w ℓ + ∑ i, x i * w (((A ∪ B)ᶜ).orderEmbOfFin hc i) := by
  simp_rw [zPoint_eq hAB, add_mul, Finset.sum_add_distrib, Finset.sum_mul, sum_embedC_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

end Blocks

/-! ## The parametrisation of the hyperplane by block sums -/

section Construction

variable {m : ℕ} {A B : Finset (Fin (m + 1))} {FA : Finpartition A} {FB : Finpartition B}
  {c' : ℕ} (hc : ((A ∪ B)ᶜ).card = c' + 1) (hAB : Disjoint A B)

/-- The free coordinates of the blocks of `F_𝒜 ∪ F_ℬ`. -/
abbrev Fr (FA : Finpartition A) (FB : Finpartition B) : Type :=
  {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ}

/-- The variables `(s, v', q)`: block sums, coordinates on `𝒞` other than `c₀`, free block
coordinates. -/
abbrev Xsp (FA : Finpartition A) (FB : Finpartition B) (c' : ℕ) : Type :=
  (Blocks FA FB → ℝ) × ((Fin c' → ℝ) × (Fr FA FB → ℝ))

/-- The coordinates other than `c₀`: the block minima, the other elements of `𝒞`, and the free
block coordinates. -/
abbrev Idx (FA : Finpartition A) (FB : Finpartition B) (c' : ℕ) : Type :=
  Blocks FA FB ⊕ (Fin c' ⊕ Fr FA FB)

/-- The smallest element `c₀` of `𝒞`. -/
def c0 : Fin (m + 1) := ((A ∪ B)ᶜ).orderEmbOfFin hc 0

/-- The position of a coordinate of `Idx`. -/
def pos : Idx FA FB c' → Fin (m + 1)
  | Sum.inl P => (blk P).min' (blk_nonempty P)
  | Sum.inr (Sum.inl j) => ((A ∪ B)ᶜ).orderEmbOfFin hc j.succ
  | Sum.inr (Sum.inr u) => u.1

lemma c0_notMem : c0 hc ∉ A ∪ B :=
  Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ hc 0)

lemma orderEmbOfFin_notMem (i : Fin (c' + 1)) : ((A ∪ B)ᶜ).orderEmbOfFin hc i ∉ A ∪ B :=
  Finset.mem_compl.1 (Finset.orderEmbOfFin_mem _ hc i)

lemma min_mem_union (P : Blocks FA FB) : (blk P).min' (blk_nonempty P) ∈ A ∪ B :=
  blk_subset P (Finset.min'_mem _ _)

lemma pos_ne (x : Idx FA FB c') : pos hc x ≠ c0 hc := by
  rcases x with P | j | u
  · intro h
    exact c0_notMem hc (h ▸ min_mem_union P)
  · intro h
    exact Fin.succ_ne_zero j (((A ∪ B)ᶜ.orderEmbOfFin hc).injective h)
  · intro h
    exact c0_notMem hc (h ▸ Fubini.mem_union_of_isFree FA FB u.2)

include hAB in
lemma pos_injective : Function.Injective (pos (FA := FA) (FB := FB) hc) := by
  have hd := eq_of_mem_parts FA FB hAB
  have hnf : ∀ P : Blocks FA FB,
      ¬ IsFree (FA.parts ∪ FB.parts) ((blk P).min' (blk_nonempty P)) :=
    fun P => not_isFree_min hd (blk_mem P) _
  have hfr : ∀ u : Fr FA FB, u.1 ∈ A ∪ B := fun u => Fubini.mem_union_of_isFree FA FB u.2
  rintro (P | j | u) (Q | j' | u') h <;> simp only [pos] at h
  · refine congrArg Sum.inl (blk_injective hAB ?_)
    refine hd _ (blk_mem P) _ (blk_mem Q) _ (Finset.min'_mem _ (blk_nonempty P)) ?_
    rw [h]
    exact Finset.min'_mem _ _
  · exact absurd (h ▸ min_mem_union P) (orderEmbOfFin_notMem hc _)
  · exact absurd (h ▸ u'.2) (hnf P)
  · exact absurd (h ▸ min_mem_union Q) (orderEmbOfFin_notMem hc _)
  · exact congrArg _ (congrArg Sum.inl (Fin.succ_injective _
      (((A ∪ B)ᶜ.orderEmbOfFin hc).injective h)))
  · exact absurd (h ▸ hfr u') (orderEmbOfFin_notMem hc _)
  · exact absurd (h ▸ u.2) (hnf Q)
  · exact absurd (h ▸ hfr u) (orderEmbOfFin_notMem hc _)
  · exact congrArg _ (congrArg Sum.inr (Subtype.ext h))

include hAB in
lemma pos_surj {ℓ : Fin (m + 1)} (hℓ : ℓ ≠ c0 hc) : ∃ x : Idx FA FB c', pos hc x = ℓ := by
  by_cases hC : ℓ ∈ (A ∪ B)ᶜ
  · obtain ⟨i, rfl⟩ := Fubini.exists_orderEmbOfFin_eq hc hC
    obtain ⟨j, rfl⟩ : ∃ j : Fin c', j.succ = i := Fin.exists_succ_eq.2 fun h => hℓ (by rw [h]; rfl)
    exact ⟨Sum.inr (Sum.inl j), rfl⟩
  · have hℓ' : ℓ ∈ A ∪ B := not_not.1 (Finset.mem_compl.not.1 hC)
    by_cases hf : IsFree (FA.parts ∪ FB.parts) ℓ
    · exact ⟨Sum.inr (Sum.inr ⟨ℓ, hf⟩), rfl⟩
    · obtain ⟨P, hP⟩ := exists_mem_blk (FA := FA) (FB := FB) hℓ'
      refine ⟨Sum.inl P, ?_⟩
      have h := (isFree_iff_ne_min (eq_of_mem_parts FA FB hAB) (blk_mem P) hP).not.1 hf
      exact (not_not.1 h).symm

/-- `Idx ≃ Fin m`, through the positions of the coordinates other than `c₀`. -/
def κ : Idx FA FB c' ≃ Fin m :=
  (Equiv.ofBijective (fun x => (⟨pos hc x, pos_ne hc x⟩ : {ℓ // ℓ ≠ c0 hc}))
    ⟨fun _ _ h => pos_injective hc hAB (congrArg Subtype.val h), fun ℓ => by
      obtain ⟨x, hx⟩ := pos_surj hc hAB ℓ.2
      exact ⟨x, Subtype.ext hx⟩⟩).trans (finSuccAboveEquiv (c0 hc)).symm

lemma succAbove_κ (x : Idx FA FB c') : (c0 hc).succAbove (κ hc hAB x) = pos hc x := by
  have h := (finSuccAboveEquiv (c0 hc)).apply_symm_apply ⟨pos hc x, pos_ne hc x⟩
  rw [finSuccAboveEquiv_apply] at h
  exact congrArg Subtype.val h

/-- Relabelling `(b, v', q)` as a vector on `Fin m`, through `κ`. -/
def E (p : Xsp FA FB c') : Fin m → ℝ :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (κ hc hAB)
    ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm
      (p.1, (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p.2))

lemma E_κ (p : Xsp FA FB c') (x : Idx FA FB c') :
    E hc hAB p (κ hc hAB x) = Sum.elim p.1 (Sum.elim p.2.1 p.2.2) x := by
  rw [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
  rcases x with P | j | u
  · rfl
  · show (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p.2 (Sum.inl j) = p.2.1 j
    rw [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]
  · show (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p.2 (Sum.inr u) = p.2.2 u
    rw [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]

lemma measurePreserving_E :
    MeasurePreserving (E (FA := FA) (FB := FB) hc hAB) volume volume := by
  have h1 : MeasurePreserving (fun p : Xsp FA FB c' =>
      (p.1, (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin c' ⊕ Fr FA FB => ℝ).symm p.2))
      volume volume :=
    (MeasurePreserving.id volume).prod (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ)
  exact ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) (κ hc hAB)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ)).comp h1

lemma sum_E (p : Xsp FA FB c') :
    ∑ i, E hc hAB p i = ∑ P, p.1 P + (∑ j, p.2.1 j + ∑ u, p.2.2 u) := by
  rw [← Equiv.sum_comp (κ (FA := FA) (FB := FB) hc hAB) (E hc hAB p)]
  simp only [E_κ]
  rw [Fintype.sum_sum_type (Sum.elim p.1 (Sum.elim p.2.1 p.2.2))]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_sum_type (Sum.elim p.2.1 p.2.2)]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- `Σ_{u free in P} q_u`. -/
def hsum (q : Fr FA FB → ℝ) (P : Blocks FA FB) : ℝ :=
  ∑ u : Fr FA FB, if u.1 ∈ blk P then q u else 0

include hAB in
lemma sum_hsum (q : Fr FA FB → ℝ) : ∑ P, hsum q P = ∑ u, q u := by
  unfold hsum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ =>
    sum_blk_ite_const hAB (Fubini.mem_union_of_isFree FA FB u.2) (q u)

lemma continuous_hsum (P : Blocks FA FB) : Continuous fun q : Fr FA FB → ℝ => hsum q P := by
  refine continuous_finsetSum _ fun u _ => ?_
  split_ifs
  · exact continuous_apply u
  · exact continuous_const

/-- The shear `(s, v', q) ↦ (s - Σ_{free} q, v', q)`: block sums to block minima. -/
def Sh (p : Xsp FA FB c') : Xsp FA FB c' := (fun P => p.1 P - hsum p.2.2 P, p.2)

lemma measurePreserving_Sh :
    MeasurePreserving (Sh (FA := FA) (FB := FB) (c' := c')) volume volume := by
  have hg : ∀ r : (Fin c' → ℝ) × (Fr FA FB → ℝ), MeasurePreserving
      (fun s : Blocks FA FB → ℝ => fun P => s P - hsum r.2 P) volume volume :=
    fun r => volume_preserving_pi (f := fun P t => t - hsum r.2 P) fun P =>
      measurePreserving_sub_right volume (hsum r.2 P)
  have hgm : Measurable (Function.uncurry fun (r : (Fin c' → ℝ) × (Fr FA FB → ℝ))
      (s : Blocks FA FB → ℝ) => fun P => s P - hsum r.2 P) := by
    refine Continuous.measurable (continuous_pi fun P => ?_)
    exact ((continuous_apply P).comp continuous_snd).sub
      ((continuous_hsum P).comp (continuous_snd.comp continuous_fst))
  have hS := (MeasurePreserving.id (volume : Measure ((Fin c' → ℝ) × (Fr FA FB → ℝ)))).skew_product
    hgm (Filter.Eventually.of_forall fun r => (hg r).map_eq)
  exact (Measure.measurePreserving_swap.comp hS).comp Measure.measurePreserving_swap

/-- The change of variables `(s, v', q) ↦ u`, `u` the coordinates `1, …, m` of the point. -/
def Ψ (L : ℝ) (ξ : Xsp FA FB c') : Fin m → ℝ :=
  Fin.tail (Fin.insertNth (α := fun _ => ℝ) (c0 hc) (-L - ∑ i, E hc hAB (Sh ξ) i)
    (E hc hAB (Sh ξ)))

lemma measurePreserving_Ψ (L : ℝ) :
    MeasurePreserving (Ψ (FA := FA) (FB := FB) hc hAB L) volume volume :=
  ((measurePreserving_tail_insertNth (c0 hc) (-L)).comp (measurePreserving_E hc hAB)).comp
    measurePreserving_Sh

/-- The coordinates `(-L - Σ s - Σ v', v')` on `𝒞`. -/
def V (L : ℝ) (s : Blocks FA FB → ℝ) (v : Fin c' → ℝ) : Fin (c' + 1) → ℝ :=
  Fin.cons (-L - ∑ P, s P - ∑ j, v j) v

/-- The point `W(s, v', q)` of the hyperplane `Σ w = -L`. -/
def WL (L : ℝ) (ξ : Xsp FA FB c') : Fin (m + 1) → ℝ :=
  fiberPt (FA.parts ∪ FB.parts) (tOf ξ.1) (embedC _ hc (V L ξ.1 ξ.2.1)) ξ.2.2

lemma WL_C (L : ℝ) (ξ : Xsp FA FB c') (i : Fin (c' + 1)) :
    WL hc L ξ (((A ∪ B)ᶜ).orderEmbOfFin hc i) = V L ξ.1 ξ.2.1 i := by
  rw [WL, Fubini.fiberPt_union_orderEmbOfFin, Fubini.embedC_orderEmbOfFin]

lemma WL_free (L : ℝ) (ξ : Xsp FA FB c') (u : Fr FA FB) : WL hc L ξ u.1 = ξ.2.2 u := by
  rw [WL, Fubini.fiberPt_of_isFree u.2]

include hAB in
lemma WL_min (L : ℝ) (ξ : Xsp FA FB c') (P : Blocks FA FB) :
    WL hc L ξ ((blk P).min' (blk_nonempty P)) = ξ.1 P - hsum ξ.2.2 P := by
  rw [WL, fiberPt_min (eq_of_mem_parts FA FB hAB) _ _ _ (blk_mem P), tOf_blk hAB]
  rfl

include hAB in
lemma sum_blk_WL (L : ℝ) (ξ : Xsp FA FB c') (P : Blocks FA FB) :
    ∑ ℓ ∈ blk P, WL hc L ξ ℓ = ξ.1 P := by
  rw [WL, sum_fiberPt (eq_of_mem_parts FA FB hAB) _ _ _ (blk_mem P) (blk_nonempty P),
    tOf_blk hAB]

lemma insertNth_eq_WL (L : ℝ) (ξ : Xsp FA FB c') :
    Fin.insertNth (α := fun _ => ℝ) (c0 hc) (-L - ∑ i, E hc hAB (Sh ξ) i) (E hc hAB (Sh ξ)) =
      WL hc L ξ := by
  funext ℓ
  rcases Fin.eq_self_or_eq_succAbove (c0 hc) ℓ with rfl | ⟨i, rfl⟩
  · rw [Fin.insertNth_apply_same, sum_E, c0, WL_C]
    simp only [Sh, V, Fin.cons_zero]
    rw [Finset.sum_sub_distrib, sum_hsum hAB]
    ring
  · rw [Fin.insertNth_apply_succAbove]
    obtain ⟨x, rfl⟩ := (κ (FA := FA) (FB := FB) hc hAB).surjective i
    rw [E_κ, succAbove_κ]
    rcases x with P | j | u
    · simp only [Sum.elim_inl, Sh, pos]
      rw [WL_min hc hAB]
    · simp only [Sum.elim_inr, Sum.elim_inl, Sh, pos]
      rw [WL_C]
      simp [V]
    · simp only [Sum.elim_inr, Sh, pos]
      rw [WL_free]

/-- The parametrisation by `u` of `intDelta` at `Ψ(s, v', q)` is `W(s, v', q)`. -/
lemma cons_Ψ (L : ℝ) (ξ : Xsp FA FB c') :
    (Fin.cons (-L - ∑ i, Ψ hc hAB L ξ i) (Ψ hc hAB L ξ) : Fin (m + 1) → ℝ) = WL hc L ξ := by
  rw [← insertNth_eq_WL hc hAB L ξ]
  set z := E hc hAB (Sh ξ)
  set W' := Fin.insertNth (α := fun _ => ℝ) (c0 hc) (-L - ∑ i, z i) z with hW'
  have hs : ∑ ℓ, W' ℓ = -L := by
    rw [Fin.sum_univ_succAbove _ (c0 hc), hW', Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]
    ring
  have h0 : -L - ∑ i, Fin.tail W' i = W' 0 := by
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.tail]
    linarith
  show (Fin.cons (-L - ∑ i, Fin.tail W' i) (Fin.tail W') : Fin (m + 1) → ℝ) = W'
  rw [h0, Fin.cons_self_tail]

end Construction

/-! ## `Fq` is the Fourier transform of a `C_c^∞` function of the block sums -/

section Analysis

variable {m : ℕ} {A B : Finset (Fin (m + 1))} {FA : Finpartition A} {FB : Finpartition B}
  {c' : ℕ} (hc : ((A ∪ B)ᶜ).card = c' + 1) (hAB : Disjoint A B)

lemma contDiff_hsum (P : Blocks FA FB) :
    ContDiff ℝ ∞ fun q : Fr FA FB → ℝ => hsum q P := by
  refine ContDiff.sum fun u _ => ?_
  by_cases h : u.1 ∈ blk P
  · simp only [h, ite_true]
    exact contDiff_apply ℝ ℝ u
  · simp only [h, ite_false]
    exact contDiff_const

lemma contDiff_V (L : ℝ) (i : Fin (c' + 1)) :
    ContDiff ℝ ∞ fun ξ : Xsp FA FB c' => V L ξ.1 ξ.2.1 i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [V, Fin.cons_zero]
    refine (contDiff_const.sub (ContDiff.sum fun P _ => ?_)).sub (ContDiff.sum fun j _ => ?_)
    · exact (contDiff_apply ℝ ℝ P).comp contDiff_fst
    · exact (contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_snd)
  · simp only [V, Fin.cons_succ]
    exact (contDiff_apply ℝ ℝ j).comp (contDiff_fst.comp contDiff_snd)

include hAB in
/-- `W(s, v', q)` is smooth (it is affine). -/
lemma contDiff_WL (L : ℝ) : ContDiff ℝ ∞ (WL (FA := FA) (FB := FB) hc L) := by
  refine contDiff_pi.2 fun ℓ => ?_
  by_cases hℓ : ℓ = c0 hc
  · subst hℓ
    have h : (fun ξ : Xsp FA FB c' => WL hc L ξ (c0 hc)) = fun ξ => V L ξ.1 ξ.2.1 0 :=
      funext fun ξ => by rw [c0, WL_C]
    rw [h]
    exact contDiff_V L 0
  · obtain ⟨x, rfl⟩ := pos_surj (FA := FA) (FB := FB) hc hAB hℓ
    rcases x with P | j | u
    · have h : (fun ξ : Xsp FA FB c' => WL hc L ξ (pos hc (Sum.inl P))) =
          fun ξ => ξ.1 P - hsum ξ.2.2 P := funext fun ξ => WL_min hc hAB L ξ P
      rw [h]
      exact ((contDiff_apply ℝ ℝ P).comp contDiff_fst).sub
        ((contDiff_hsum P).comp (contDiff_snd.comp contDiff_snd))
    · have h : (fun ξ : Xsp FA FB c' =>
          WL hc L ξ (pos (FA := FA) (FB := FB) hc (Sum.inr (Sum.inl j)))) =
          fun ξ => V L ξ.1 ξ.2.1 j.succ := funext fun ξ => WL_C hc L ξ j.succ
      rw [h]
      exact contDiff_V L j.succ
    · have h : (fun ξ : Xsp FA FB c' => WL hc L ξ (pos hc (Sum.inr (Sum.inr u)))) =
          fun ξ => ξ.2.2 u := funext fun ξ => WL_free hc L ξ u
      rw [h]
      exact (contDiff_apply ℝ ℝ u).comp (contDiff_snd.comp contDiff_snd)

/-- A continuous left inverse of `W`: block sums, coordinates in `𝒞 \ {c₀}`, free
coordinates. -/
def WLinv (w : Fin (m + 1) → ℝ) : Xsp FA FB c' :=
  (fun P => ∑ ℓ ∈ blk P, w ℓ, (fun j => w (((A ∪ B)ᶜ).orderEmbOfFin hc j.succ), fun u => w u.1))

include hAB in
lemma WLinv_WL (L : ℝ) (ξ : Xsp FA FB c') : WLinv hc (WL hc L ξ) = ξ := by
  refine Prod.ext (funext fun P => sum_blk_WL hc hAB L ξ P) (Prod.ext (funext fun j => ?_)
    (funext fun u => WL_free hc L ξ u))
  show WL hc L ξ (((A ∪ B)ᶜ).orderEmbOfFin hc j.succ) = ξ.2.1 j
  rw [WL_C]
  rfl

lemma continuous_WLinv : Continuous (WLinv (FA := FA) (FB := FB) hc) := by
  refine (continuous_pi fun P => continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ).prodMk
    ((continuous_pi fun j => continuous_apply _).prodMk (continuous_pi fun u => continuous_apply _))

include hAB in
lemma isClosedEmbedding_WL (L : ℝ) :
    Topology.IsClosedEmbedding (WL (FA := FA) (FB := FB) hc L) :=
  Function.LeftInverse.isClosedEmbedding (f := WLinv hc) (WLinv_WL hc hAB L)
    (continuous_WLinv hc) (contDiff_WL hc hAB L).continuous

/-- `ψ(W) e(-⟨x, w_𝒞⟩)` at `W = W(s, v', q)`. -/
def gfun (x : Fin (c' + 1) → ℝ) (ψ : (Fin (m + 1) → ℝ) → ℂ) (L : ℝ) (ξ : Xsp FA FB c') : ℂ :=
  ψ (WL hc L ξ) *
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (V L ξ.1 ξ.2.1 i : ℂ)))

include hAB in
lemma contDiff_gfun (x : Fin (c' + 1) → ℝ) {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ)
    (L : ℝ) : ContDiff ℝ ∞ (gfun (FA := FA) (FB := FB) hc x ψ L) := by
  refine (hψ.1.comp (contDiff_WL hc hAB L)).mul ?_
  refine ContDiff.cexp (ContDiff.neg (contDiff_const.mul
    (ContDiff.sum fun i _ => contDiff_const.mul ?_)))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_V L i)

include hAB in
lemma hasCompactSupport_gfun (x : Fin (c' + 1) → ℝ) {ψ : (Fin (m + 1) → ℝ) → ℂ}
    (hψ : IsTest ψ) (L : ℝ) : HasCompactSupport (gfun (FA := FA) (FB := FB) hc x ψ L) :=
  (hψ.2.comp_isClosedEmbedding (isClosedEmbedding_WL hc hAB L)).mul_right

/-- `D(s) = ∫ ψ(W(s, ·)) e(-⟨x, w_𝒞⟩)`, the integral over the fibre `{Y_P(w) = s_P}` of the
hyperplane. -/
def Dfun (x : Fin (c' + 1) → ℝ) (ψ : (Fin (m + 1) → ℝ) → ℂ) (L : ℝ)
    (s : Blocks FA FB → ℝ) : ℂ :=
  ∫ p : (Fin c' → ℝ) × (Fr FA FB → ℝ), gfun hc x ψ L (s, p)

include hAB in
lemma isTest_Dfun (x : Fin (c' + 1) → ℝ) {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ)
    (L : ℝ) : ContDiff ℝ ∞ (Dfun (FA := FA) (FB := FB) hc x ψ L) ∧
      HasCompactSupport (Dfun (FA := FA) (FB := FB) hc x ψ L) :=
  Smooth.contDiff_integral_of_hasCompactSupport (μ := volume) (contDiff_gfun hc hAB x hψ L)
    (hasCompactSupport_gfun hc hAB x hψ L)

include hAB in
/-- **`Fq` is the Fourier transform of `D`**: the change of variables `u ↦ (s, v', q)` and
Fubini. -/
theorem Fq_eq_hatF (x : Fin (c' + 1) → ℝ) {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ)
    (L : ℝ) : Fq FA FB hc x ψ L = hatF (Dfun hc x ψ L) := by
  funext y
  set H : (Fin (m + 1) → ℝ) → ℂ := fun w => ψ w *
    Complex.exp (-(2 * Real.pi * Complex.I * ∑ ℓ, (zPoint FA FB hc y x ℓ : ℂ) * (w ℓ : ℂ)))
    with hH
  have hHc : Continuous H := by
    refine hψ.1.continuous.mul ?_
    fun_prop
  have hcons : Continuous fun u : Fin m → ℝ => (Fin.cons (-L - ∑ i, u i) u : Fin (m + 1) → ℝ) := by
    refine continuous_pi fun j => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact continuous_apply i
  have hmp := measurePreserving_Ψ (FA := FA) (FB := FB) hc hAB L
  have step1 : Fq FA FB hc x ψ L y = ∫ ξ : Xsp FA FB c', H (WL hc L ξ) := by
    show ∫ u : Fin m → ℝ, H (Fin.cons (-L - ∑ i, u i) u) = _
    have h := integral_map (μ := volume) hmp.measurable.aemeasurable
      (f := fun u : Fin m → ℝ => H (Fin.cons (-L - ∑ i, u i) u))
      (by rw [hmp.map_eq]; exact (hHc.comp hcons).aestronglyMeasurable)
    rw [hmp.map_eq] at h
    rw [h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      congrArg H (cons_Ψ hc hAB L ξ))
  have step2 : ∀ ξ : Xsp FA FB c', H (WL hc L ξ) = gfun hc x ψ L ξ *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (ξ.1 P : ℂ))) := by
    intro ξ
    have key := sum_zPoint_mul hAB hc y x (WL hc L ξ)
    simp only [sum_blk_WL hc hAB, WL_C] at key
    have key' : ∑ ℓ, (zPoint FA FB hc y x ℓ : ℂ) * (WL hc L ξ ℓ : ℂ) =
        ∑ P, (y P : ℂ) * (ξ.1 P : ℂ) + ∑ i, (x i : ℂ) * (V L ξ.1 ξ.2.1 i : ℂ) := by
      exact_mod_cast key
    simp only [hH, gfun, key', mul_add, neg_add, Complex.exp_add]
    ring
  have hint : Integrable (fun ξ : Xsp FA FB c' => gfun hc x ψ L ξ *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (ξ.1 P : ℂ)))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (hasCompactSupport_gfun hc hAB x hψ L).mul_right
    exact (contDiff_gfun hc hAB x hψ L).continuous.mul (by fun_prop)
  rw [step1, integral_congr_ae (Filter.Eventually.of_forall step2)]
  refine (integral_prod _ hint).trans ?_
  unfold hatF Dfun
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  exact integral_mul_const _ _

include hAB in
/-- For `Σ_P s_P = -L`, `D(s)` is the right side of `blockFourier_pos` (Fubini). -/
theorem Dfun_eq (x : Fin (c' + 1) → ℝ) {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ)
    (s : Blocks FA FB → ℝ) (hs : ∑ P, s P = -L) :
    Dfun hc x ψ L s = integralDeltaSum (c' + 1) fun v =>
      fiberInt (FA.parts ∪ FB.parts) (tOf s) ψ (embedC _ hc v) *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ))) := by
  have hmk : Continuous fun p : (Fin c' → ℝ) × (Fr FA FB → ℝ) => (s, p) :=
    continuous_const.prodMk continuous_id
  have hint : Integrable fun p : (Fin c' → ℝ) × (Fr FA FB → ℝ) => gfun hc x ψ L (s, p) := by
    refine Continuous.integrable_of_hasCompactSupport
      ((contDiff_gfun hc hAB x hψ L).continuous.comp hmk) ?_
    exact (hasCompactSupport_gfun hc hAB x hψ L).comp_isClosedEmbedding
      (Function.LeftInverse.isClosedEmbedding (f := Prod.snd) (fun p => rfl) continuous_snd hmk)
  rw [Dfun]
  refine (integral_prod _ hint).trans ?_
  show _ = ∫ v : Fin c' → ℝ, _
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  have hV : V L s v = Fin.cons (-∑ i, v i) v := by
    simp only [V, hs]
    congr 1
    ring
  simp only [gfun, WL, hV]
  rw [integral_mul_const]
  rfl

end Analysis

lemma blockMeasure_succ {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (c' : ℕ) : blockMeasure (c' + 1) FA FB = volume := by
  have h : normBlock (c' + 1) FA FB = none := by simp [normBlock]
  simp only [blockMeasure, h, reduceCtorEq, ite_false]
  rfl

end FourierPos

open FourierPos

/-- For `c ≥ 1`, `y ↦ ∫_{Σ w = -L} ψ(w) e(-⟨z(y,x), w⟩) dw` is integrable. -/
theorem integrable_Fq_pos (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c)
    (hc1 : 0 < c) (x : Fin c → ℝ) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ) :
    Integrable (Fq FA FB hc x ψ L) (blockMeasure c FA FB) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [blockMeasure_succ, Fq_eq_hatF hc hAB x hψ L]
  obtain ⟨h1, h2⟩ := isTest_Dfun hc hAB x hψ L
  exact integrable_hatF h1 h2

/-- For `c ≥ 1` and block sums `s` with `Σ_P s_P = -L`:
`∫ e(⟨y, s⟩) ∫_{Σ w = -L} ψ(w) e(-⟨z(y,x), w⟩) dw dy` is the integral of `ψ(w) e(-⟨x, w_𝒞⟩)`
over `{Σ_{ℓ ∈ 𝒞} w_ℓ = 0, Σ_{ℓ ∈ P} w_ℓ = s_P for every block P}`. -/
theorem blockFourier_pos (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) {c : ℕ} (hc : ((A ∪ B)ᶜ).card = c)
    (hc1 : 0 < c) (x : Fin c → ℝ) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ)
    (s : Blocks FA FB → ℝ) (hs : ∑ P, s P = -L) :
    ∫ y, Complex.exp (2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (s P : ℂ)) *
        Fq FA FB hc x ψ L y ∂(blockMeasure c FA FB) =
      integralDeltaSum c fun v => fiberInt (FA.parts ∪ FB.parts) (tOf s) ψ (embedC _ hc v) *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨h1, h2⟩ := isTest_Dfun hc hAB x hψ L
  rw [blockMeasure_succ, Fq_eq_hatF hc hAB x hψ L, fourier_inversion h1 h2 s]
  exact Dfun_eq hc hAB x hψ L s hs

end TwistedCorrelations.Proof.P63
