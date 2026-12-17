/-
  Section 5 of the paper, end of the proof of Proposition 5.2 [Prop4.2]: oriented pairs
  `(𝓘, 𝓙, σ)` and integrals over `[0,1]^u` become sets of `u` disjoint pairs `i_t < j_t` and
  integrals of `|y₁ ⋯ y_u|` over `ℝ^u`.

  For fixed disjoint `𝒜, ℬ` and entries `m`, each `(𝓘, 𝓙, σ)` (disjoint, outside `𝒜 ∪ ℬ`,
  `σ : 𝓘 ≃ 𝓙`) gives the matching `τ` exchanging `i` and `σ(i)`.  Conversely a matching `τ`
  with pairs `k < τ k` comes from exactly `2^u` triples, one for each orientation: for each
  pair, which of `k`, `τ k` is in `𝓘`.  Index the variables by the pairs (`i ↦ min(i, σ i)`):
  with `y_k = y_i` if `i = k` and `y_k = -y_i` if `i = τ k`, `X̃_{Sof 𝒜 ℬ 𝓘 𝓙, σ}(y, m) =
  Z(y, m)` (`Zpt T 𝒜 ℬ m τ`; see `RS41.zpt_lt`, `RS41.zpt_tau`, `RS41.zpt_fix`).  Summing the
  `2^u` orientations, `Σ_o ∫_{[0,1]^u} ∏ y_k g(s_o y) dy = ∫_{[-1,1]^u} |∏ y_k| g(y) dy`
  (the orthants `s_o · (0,1]^u` are disjoint and cover `[-1,1]^u` up to a null set; each
  `y ↦ s_o y` preserves measure).  Finally `ψ(Z(y, m)) = 0` unless every `|y_k| ≤ σ/2 < 1`
  (`Σ_ℓ |Z_ℓ| ≥ 2|y_k|` and `SuppIn σ ψ`), so `[-1,1]^u` can be replaced by `ℝ^u`.

  Helpers (namespace `OrientAux`): `integral_eq_sum_orthant` (the orthants, via the sign
  flips `flip s`); `integral_zpt` (`∫_{ℝ^u}` as the sum of the `2^u` integrals `Kint` over
  `[0,1]^u`); `term_eq` (one triple: the change of variables `piCongrLeft chi`);
  `sum_equiv_eq` (`σ ↦ τ`), `sum_J_eq` (`𝓙 = τ(𝓘)`), `sum_I_eq` (`𝓘 ↦` orientation).
-/
import LeanAI.TwistedCorrelations.Proof.Sec5.Defs
import LeanAI.TwistedCorrelations.Proof.RS41.Pairs

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5

namespace OrientAux

section Orthant

variable {ι : Type*}

/-- Flip the signs of the coordinates `k` with `s k = false`. -/
def flip (s : ι → Bool) (y : ι → ℝ) : ι → ℝ := fun k => if s k then y k else -y k

lemma flip_flip (s : ι → Bool) : Function.Involutive (flip s) := by
  intro y
  funext k
  unfold flip
  cases s k <;> simp

lemma continuous_flip (s : ι → Bool) : Continuous (flip s) := by
  refine continuous_pi fun k => ?_
  unfold flip
  cases s k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (continuous_apply k).neg
  · simp only [↓reduceIte]
    exact continuous_apply k

lemma measurePreserving_flip [Fintype ι] (s : ι → Bool) :
    MeasurePreserving (flip s) volume volume := by
  have h : ∀ k, MeasurePreserving (fun r : ℝ => if s k then r else -r) volume volume := by
    intro k
    cases s k
    · simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
    · simp only [↓reduceIte]
      exact MeasurePreserving.id (volume : Measure ℝ)
  exact volume_preserving_pi h

lemma measurableEmbedding_flip [Fintype ι] (s : ι → Bool) : MeasurableEmbedding (flip s) :=
  MeasurableEmbedding.of_measurable_inverse (continuous_flip s).measurable
    (by rw [(flip_flip s).surjective.range_eq]; exact MeasurableSet.univ)
    (continuous_flip s).measurable (flip_flip s).leftInverse

/-- The integral over `ℝ^ι` as the sum over the `2^ι` orthants, each brought back to the
positive orthant by `flip s`. -/
lemma integral_eq_sum_orthant [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℂ} (hf : Integrable f) :
    ∫ y, f y = ∑ s : ι → Bool, ∫ y in Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)), f (flip s y) := by
  classical
  set box : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) with hbox_def
  have hbox : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  have hO : ∀ s, MeasurableSet (flip s ⁻¹' box) := fun s => (continuous_flip s).measurable hbox
  have hdisj : Pairwise (Function.onFun Disjoint fun s => flip s ⁻¹' box) := by
    intro s s' hss'
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hss'
    refine Set.disjoint_left.2 fun y hy hy' => ?_
    have h1 : 0 < flip s y k := hy k (Set.mem_univ k)
    have h2 : 0 < flip s' y k := hy' k (Set.mem_univ k)
    unfold flip at h1 h2
    cases hs : s k <;> cases hs' : s' k <;> simp only [hs, hs'] at hk h1 h2 <;> simp at hk h1 h2 <;>
      linarith
  have hcov : (⋃ s, flip s ⁻¹' box) =ᵐ[volume] (Set.univ : Set (ι → ℝ)) := by
    rw [ae_eq_univ]
    refine measure_mono_null (t := ⋃ k, {y : ι → ℝ | y k = 0}) ?_
      (measure_iUnion_null fun k => ?_)
    · intro y hy
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy
      by_contra h
      simp only [Set.mem_iUnion, not_exists] at h
      apply hy (fun k => decide (0 < y k))
      intro k _
      have hk : y k ≠ 0 := h k
      show 0 < flip _ y k
      unfold flip
      by_cases hk' : 0 < y k
      · simp [hk']
      · simp only [hk', decide_false]
        simp only [Bool.false_eq_true, ↓reduceIte, Left.neg_pos_iff]
        exact lt_of_le_of_ne (not_lt.1 hk') hk
    · rw [volume_pi]
      exact Measure.pi_hyperplane _ k 0
  rw [← setIntegral_univ, ← setIntegral_congr_set hcov,
    integral_iUnion_fintype hO hdisj fun s => hf.integrableOn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (measurePreserving_flip s).setIntegral_preimage_emb (measurableEmbedding_flip s)]
  congr 2
  ext y
  simp only [Set.mem_preimage, flip_flip s y]

end Orthant


/-! ## The values of `Zpt` -/

section Zpt

variable {n : ℕ} (T : ℝ) (A B : Finset (Fin n)) (m : Fin n → ℕ) {τ : Equiv.Perm (Fin n)}

lemma zpt_lt' (hfix : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ) (y : {i // i < τ i} → ℝ) (k : {i // i < τ i}) :
    Zpt T A B m τ y k.1 = -y k := by
  have hk : k.1 ∉ A ∪ B := fun h => (ne_of_lt k.2) (hfix _ h).symm
  rw [Finset.mem_union, not_or] at hk
  simp only [Zpt, hk.1, hk.2, ↓reduceIte]
  rw [dite_eq_left k.2]

lemma zpt_tau' (hτ : Function.Involutive τ) (hfix : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ)
    (y : {i // i < τ i} → ℝ) (k : {i // i < τ i}) : Zpt T A B m τ y (τ k.1) = y k := by
  have hk : τ k.1 ∉ A ∪ B := fun h => by
    have := hfix _ h
    rw [hτ] at this
    exact (ne_of_lt k.2) this
  rw [Finset.mem_union, not_or] at hk
  have h1 : ¬ τ k.1 < τ (τ k.1) := by
    rw [hτ]
    exact not_lt.2 k.2.le
  have h2 : τ (τ k.1) < τ (τ (τ k.1)) := by
    rw [hτ]
    exact k.2
  simp only [Zpt, hk.1, hk.2, ↓reduceIte]
  rw [dite_eq_right h1, dite_eq_left h2]
  exact congrArg y (Subtype.ext (hτ k.1))

lemma continuous_zpt : Continuous (Zpt T A B m τ) := by
  refine continuous_pi fun ℓ => ?_
  unfold Zpt
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply _).neg
  · exact continuous_apply _
  · exact continuous_const

variable {σ : ℝ} {ψ : (Fin n → ℝ) → ℂ}

/-- `ψ(Z(y, m)) = 0` unless `2|y_k| ≤ σ` for every pair `k`. -/
lemma two_abs_le (hs : SuppIn σ ψ) (hτ : Function.Involutive τ)
    (hfix : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ) (y : {i // i < τ i} → ℝ) (h : ψ (Zpt T A B m τ y) ≠ 0)
    (k : {i // i < τ i}) : 2 * |y k| ≤ σ := by
  have h1 := hs _ h
  have hne : k.1 ≠ τ k.1 := ne_of_lt k.2
  have h2 : |Zpt T A B m τ y k.1| + |Zpt T A B m τ y (τ k.1)| ≤ ∑ j, |Zpt T A B m τ y j| := by
    rw [← Finset.sum_pair (f := fun j => |Zpt T A B m τ y j|) hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => abs_nonneg _
  rw [zpt_lt' T A B m hfix, zpt_tau' T A B m hτ hfix, abs_neg] at h2
  linarith

/-- The integral over `[0,1]^u` of the orientation `s`. -/
def Kint (T : ℝ) (A B : Finset (Fin n)) (m : Fin n → ℕ) (ψ : (Fin n → ℝ) → ℂ)
    (τ : Equiv.Perm (Fin n)) (s : {i // i < τ i} → Bool) : ℂ :=
  ∫ y in Set.Icc (0 : {i // i < τ i} → ℝ) 1,
    ((∏ t, y t : ℝ) : ℂ) * ψ (Zpt T A B m τ (flip s y))

/-- The integral over `ℝ^u` is the sum of the `2^u` integrals over `[0,1]^u`. -/
lemma integral_zpt (hψ : Continuous ψ) (hs : SuppIn σ ψ) (hσ : σ < 2)
    (hτ : Function.Involutive τ) (hfix : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ) :
    ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y) =
      ∑ s : {i // i < τ i} → Bool, Kint T A B m ψ τ s := by
  have hcont : Continuous fun y : {i // i < τ i} → ℝ =>
      ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y) :=
    (Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun t _ => (continuous_apply t).abs)).mul
      (hψ.comp (continuous_zpt T A B m))
  have hsupp : HasCompactSupport fun y : {i // i < τ i} → ℝ =>
      ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y) := by
    refine HasCompactSupport.intro (K := Set.Icc (-1) 1) isCompact_Icc fun y hy => ?_
    by_contra h
    apply hy
    have h0 := two_abs_le T A B m hs hτ hfix y (right_ne_zero_of_mul h)
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := h0 k
      have := neg_abs_le (y k)
      simp only [Pi.neg_apply, Pi.one_apply]
      linarith
    · have := h0 k
      have := le_abs_self (y k)
      simp only [Pi.one_apply]
      linarith
  rw [integral_eq_sum_orthant (hcont.integrable_of_hasCompactSupport hsupp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hbox : MeasurableSet (Set.pi Set.univ fun _ : {i // i < τ i} => Set.Ioi (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  rw [setIntegral_congr_fun hbox (g := fun y => ((∏ t, y t : ℝ) : ℂ) *
    ψ (Zpt T A B m τ (flip s y))) ?_]
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hbox
      (s := Set.pi Set.univ fun _ => Set.Ioc 0 1) ?_ ?_]
    · rw [Kint, volume_pi]
      exact setIntegral_congr_set (Measure.univ_pi_Ioc_ae_eq_Icc (f := 0) (g := 1))
    · exact Set.pi_mono fun _ _ => Set.Ioc_subset_Ioi_self
    · intro y hy
      by_contra h
      apply hy.2
      have h0 := two_abs_le T A B m hs hτ hfix _ (right_ne_zero_of_mul h)
      intro k _
      refine ⟨hy.1 k (Set.mem_univ k), ?_⟩
      have := h0 k
      have hk : |flip s y k| = y k := by
        unfold flip
        cases s k
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
          exact abs_of_pos (hy.1 k (Set.mem_univ k))
        · simp only [↓reduceIte]
          exact abs_of_pos (hy.1 k (Set.mem_univ k))
      linarith
  · intro y hy
    simp only
    congr 2
    refine Finset.prod_congr rfl fun k _ => ?_
    unfold flip
    cases s k
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
      exact abs_of_pos (hy k (Set.mem_univ k))
    · simp only [↓reduceIte]
      exact abs_of_pos (hy k (Set.mem_univ k))

end Zpt

/-! ## One oriented triple: the change of variables -/

section Term

variable {n : ℕ} {I J : Finset (Fin n)} {τ : Equiv.Perm (Fin n)}

/-- The pair `{i, τ i}` of `i ∈ I`, indexed by its smaller element. -/
def pairOf (hτ : Function.Involutive τ) (hI : ∀ i ∈ I, τ i ∉ I) (i : I) : {k // k < τ k} :=
  if h : i.1 < τ i.1 then ⟨i.1, h⟩
  else ⟨τ i.1, by
    rw [hτ]
    exact lt_of_le_of_ne (not_lt.1 h) fun h' => hI i.1 i.2 (by rw [h']; exact i.2)⟩

lemma pairOf_bijective (hτ : Function.Involutive τ) (hI : ∀ i ∈ I, τ i ∉ I)
    (hcov : ∀ ℓ, τ ℓ ≠ ℓ → ℓ ∈ I ∨ τ ℓ ∈ I) : Function.Bijective (pairOf hτ hI) := by
  constructor
  · intro i i' h
    have h' := congrArg Subtype.val h
    unfold pairOf at h'
    by_cases hi : i.1 < τ i.1 <;> by_cases hi' : i'.1 < τ i'.1
    · rw [dite_eq_left hi, dite_eq_left hi'] at h'
      exact Subtype.ext h'
    · rw [dite_eq_left hi, dite_eq_right hi'] at h'
      have e : i.1 = τ i'.1 := h'
      exact (hI i'.1 i'.2 (e ▸ i.2)).elim
    · rw [dite_eq_right hi, dite_eq_left hi'] at h'
      have e : τ i.1 = i'.1 := h'
      exact (hI i.1 i.2 (e ▸ i'.2)).elim
    · rw [dite_eq_right hi, dite_eq_right hi'] at h'
      exact Subtype.ext (τ.injective h')
  · intro k
    rcases hcov k.1 (ne_of_lt k.2).symm with hk | hk
    · refine ⟨⟨k.1, hk⟩, ?_⟩
      unfold pairOf
      rw [dite_eq_left k.2]
    · refine ⟨⟨τ k.1, hk⟩, ?_⟩
      have h : ¬ τ k.1 < τ (τ k.1) := by
        rw [hτ]
        exact not_lt.2 k.2.le
      unfold pairOf
      rw [dite_eq_right h]
      exact Subtype.ext (hτ k.1)

/-- `i ↦ min(i, τ i)`, a bijection from `I` onto the pairs of `τ`. -/
def chi (hτ : Function.Involutive τ) (hI : ∀ i ∈ I, τ i ∉ I)
    (hcov : ∀ ℓ, τ ℓ ≠ ℓ → ℓ ∈ I ∨ τ ℓ ∈ I) : I ≃ {k // k < τ k} :=
  Equiv.ofBijective _ (pairOf_bijective hτ hI hcov)

variable (T : ℝ) (A B : Finset (Fin n)) (m : Fin n → ℕ)

/-- The values of `Z(s_𝓘 · Φ y)` at `i ∈ 𝓘` and at `τ i`. -/
lemma zpt_chi (hτ : Function.Involutive τ) (hI : ∀ i ∈ I, τ i ∉ I)
    (hcov : ∀ ℓ, τ ℓ ≠ ℓ → ℓ ∈ I ∨ τ ℓ ∈ I) (hfix : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ) (y : I → ℝ)
    (i : I) :
    Zpt T A B m τ (flip (fun k => decide (k.1 ∈ I))
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (chi hτ hI hcov) y)) i.1 = -y i ∧
      Zpt T A B m τ (flip (fun k => decide (k.1 ∈ I))
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (chi hτ hI hcov) y)) (τ i.1) = y i := by
  set Φ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) (chi hτ hI hcov)
  have hΦ : Φ y (chi hτ hI hcov i) = y i := by
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  by_cases h : i.1 < τ i.1
  · have hk : chi hτ hI hcov i = ⟨i.1, h⟩ := by
      show pairOf hτ hI i = _
      unfold pairOf
      rw [dite_eq_left h]
    rw [hk] at hΦ
    have hz : flip (fun k => decide (k.1 ∈ I)) (Φ y) ⟨i.1, h⟩ = y i := by
      unfold flip
      simp only [i.2, decide_true, ↓reduceIte]
      exact hΦ
    exact ⟨by rw [zpt_lt' T A B m hfix _ ⟨i.1, h⟩, hz],
      by rw [zpt_tau' T A B m hτ hfix _ ⟨i.1, h⟩, hz]⟩
  · have h' : τ i.1 < τ (τ i.1) := by
      rw [hτ]
      exact lt_of_le_of_ne (not_lt.1 h) fun h' => hI i.1 i.2 (by rw [h']; exact i.2)
    have hk : chi hτ hI hcov i = ⟨τ i.1, h'⟩ := by
      show pairOf hτ hI i = _
      unfold pairOf
      rw [dite_eq_right h]
    rw [hk] at hΦ
    have hz : flip (fun k => decide (k.1 ∈ I)) (Φ y) ⟨τ i.1, h'⟩ = -y i := by
      unfold flip
      simp only [hI i.1 i.2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hΦ]
    constructor
    · have := zpt_tau' T A B m hτ hfix (flip (fun k => decide (k.1 ∈ I)) (Φ y)) ⟨τ i.1, h'⟩
      simp only [hτ i.1] at this
      rw [this, hz]
    · rw [zpt_lt' T A B m hfix _ ⟨τ i.1, h'⟩, hz, neg_neg]

end Term

section Term2

variable {n : ℕ} {I J : Finset (Fin n)} {τ : Equiv.Perm (Fin n)}
variable (T : ℝ) (A B : Finset (Fin n)) (m : Fin n → ℕ) {ψ : (Fin n → ℝ) → ℂ}

/-- One oriented triple `(𝓘, 𝓙, e)` with matching `τ`: the change of variables
`y ↦ Φ y`, `(Φ y)_{min(i, τ i)} = y_i`. -/
lemma term_eq (e : I ≃ J) (hτ : Function.Involutive τ)
    (he : ∀ i : I, (e i : Fin n) = τ i) (hfix : ∀ ℓ, ℓ ∉ I → ℓ ∉ J → τ ℓ = ℓ)
    (hIJ : Disjoint I J) (hd : Disjoint (I ∪ J) (A ∪ B)) :
    ∫ y in Set.Icc (0 : I → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T (Sof A B I J) m e y) =
      Kint T A B m ψ τ (fun k => decide (k.1 ∈ I)) := by
  have hJ : ∀ j : J, τ j = e.symm j := by
    intro j
    have := he (e.symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [this, hτ]
  have hI : ∀ i ∈ I, τ i ∉ I := fun i hi h =>
    Finset.disjoint_left.1 hIJ h (by rw [← he ⟨i, hi⟩]; exact (e ⟨i, hi⟩).2)
  have hcov : ∀ ℓ, τ ℓ ≠ ℓ → ℓ ∈ I ∨ τ ℓ ∈ I := by
    intro ℓ hℓ
    by_cases h1 : ℓ ∈ I
    · exact Or.inl h1
    by_cases h2 : ℓ ∈ J
    · right
      rw [show ℓ = ((⟨ℓ, h2⟩ : J) : Fin n) from rfl, hJ]
      exact (e.symm _).2
    · exact absurd (hfix ℓ h1 h2) hℓ
  have hfixAB : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ := fun ℓ hℓ =>
    hfix ℓ (fun h => Finset.disjoint_left.1 hd (Finset.mem_union_left _ h) hℓ)
      (fun h => Finset.disjoint_left.1 hd (Finset.mem_union_right _ h) hℓ)
  set χ := chi hτ hI hcov
  set Φ := MeasurableEquiv.piCongrLeft (fun _ => ℝ) χ
  have hΦ : ∀ y i, Φ y (χ i) = y i := fun y i => by
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hpre : Φ ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    rw [← χ.forall_congr_right, ← χ.forall_congr_right (q := fun t => Φ y t ≤ 1)]
    simp only [hΦ]
  have hpt : ∀ y, Xtil T (Sof A B I J) m e y =
      Zpt T A B m τ (flip (fun k => decide (k.1 ∈ I)) (Φ y)) := by
    intro y
    funext ℓ
    by_cases h1 : ℓ ∈ I
    · rw [(zpt_chi T A B m hτ hI hcov hfixAB y ⟨ℓ, h1⟩).1]
      unfold Xtil
      rw [dite_eq_left h1]
    by_cases h2 : ℓ ∈ J
    · obtain ⟨i, hi⟩ : ∃ i : I, τ i.1 = ℓ :=
        ⟨e.symm ⟨ℓ, h2⟩, by rw [← hJ ⟨ℓ, h2⟩]; exact hτ ℓ⟩
      subst hi
      rw [(zpt_chi T A B m hτ hI hcov hfixAB y i).2]
      unfold Xtil
      rw [dite_eq_right (hI i.1 i.2), dite_eq_left h2]
      congr 1
      rw [show (⟨τ i.1, h2⟩ : J) = e i from Subtype.ext (he i).symm, Equiv.symm_apply_apply]
    · have hℓ := hfix ℓ h1 h2
      have n1 : ¬ ℓ < τ ℓ := by rw [hℓ]; exact lt_irrefl ℓ
      have n2 : ¬ τ ℓ < τ (τ ℓ) := by rw [hℓ, hℓ]; exact lt_irrefl ℓ
      unfold Xtil Zpt X Sof
      rw [dite_eq_right h1, dite_eq_right h2]
      by_cases hA : ℓ ∈ A
      · simp [hA, X1]
      · by_cases hB : ℓ ∈ B
        · simp [hA, hB, h1, h2, X1]
        · simp [hA, hB, h1, h2, X1, n1, n2]
  rw [Kint]
  refine Eq.trans ?_ ((volume_measurePreserving_piCongrLeft (fun _ => ℝ) χ).setIntegral_preimage_emb
    Φ.measurableEmbedding _ _)
  rw [hpre]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [hpt y, ← Equiv.prod_comp χ (Φ y)]
  simp only [hΦ]
  rfl

end Term2

/-! ## The combinatorics: oriented triples and matchings with orientations -/

section Comb

variable {n : ℕ}

lemma inv_of_mem {D : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : τ ∈ matchings D) :
    Function.Involutive τ := by
  have h1 := (Finset.mem_filter.1 h).2.1
  intro j
  simpa [Equiv.Perm.mul_apply] using congrArg (fun σ : Equiv.Perm (Fin n) => σ j) h1

lemma fix_of_mem {D : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : τ ∈ matchings D) :
    ∀ ℓ ∈ D, τ ℓ = ℓ :=
  (Finset.mem_filter.1 h).2.2

lemma mem_of_inv {D : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (hτ : Function.Involutive τ)
    (hfix : ∀ ℓ ∈ D, τ ℓ = ℓ) : τ ∈ matchings D := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hfix⟩
  ext j
  simp [Equiv.Perm.mul_apply, hτ j]

/-- `τ` exchanges `I` and `J` and fixes the other points. -/
def Qd (I J : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) : Prop :=
  Function.Involutive τ ∧ (∀ i ∈ I, τ i ∈ J) ∧ (∀ j ∈ J, τ j ∈ I) ∧
    ∀ ℓ, ℓ ∉ I → ℓ ∉ J → τ ℓ = ℓ

instance (I J : Finset (Fin n)) : DecidablePred (Qd I J) := fun τ => by
  unfold Qd Function.Involutive
  infer_instance

lemma eq_image_of_Qd {I J : Finset (Fin n)} {τ : Equiv.Perm (Fin n)} (h : Qd I J τ) :
    J = I.image τ := by
  ext j
  simp only [Finset.mem_image]
  constructor
  · intro hj
    exact ⟨τ j, h.2.2.1 j hj, h.1 j⟩
  · rintro ⟨i, hi, rfl⟩
    exact h.2.1 i hi

/-- The involution exchanging `i` and `e i`. -/
def tauF {I J : Finset (Fin n)} (e : I ≃ J) (ℓ : Fin n) : Fin n :=
  if h : ℓ ∈ I then (e ⟨ℓ, h⟩ : Fin n) else if h' : ℓ ∈ J then (e.symm ⟨ℓ, h'⟩ : Fin n) else ℓ

lemma tauF_inv {I J : Finset (Fin n)} (hIJ : Disjoint I J) (e : I ≃ J) :
    Function.Involutive (tauF e) := by
  intro ℓ
  unfold tauF
  by_cases h1 : ℓ ∈ I
  · rw [dite_eq_left h1]
    have h2 : (e ⟨ℓ, h1⟩ : Fin n) ∉ I := Finset.disjoint_right.1 hIJ (e ⟨ℓ, h1⟩).2
    rw [dite_eq_right h2, dite_eq_left (e ⟨ℓ, h1⟩).2]
    simp
  · rw [dite_eq_right h1]
    by_cases h2 : ℓ ∈ J
    · rw [dite_eq_left h2, dite_eq_left (e.symm ⟨ℓ, h2⟩).2]
      simp
    · rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h2]

/-- The bijection `I ≃ J` given by `τ`. -/
def eOf {I J : Finset (Fin n)} (τ : Equiv.Perm (Fin n)) (hτ : Function.Involutive τ)
    (hI : ∀ i ∈ I, τ i ∈ J) (hJ : ∀ j ∈ J, τ j ∈ I) : I ≃ J where
  toFun i := ⟨τ i, hI i i.2⟩
  invFun j := ⟨τ j, hJ j j.2⟩
  left_inv i := Subtype.ext (hτ i)
  right_inv j := Subtype.ext (hτ j)

variable (T : ℝ) (A B : Finset (Fin n)) (m : Fin n → ℕ) (ψ : (Fin n → ℝ) → ℂ)

/-- The sum over `e : I ≃ J` is the sum over the involutions exchanging `I` and `J`. -/
lemma sum_equiv_eq {I J : Finset (Fin n)} (hIJ : Disjoint I J) (hd : Disjoint (I ∪ J) (A ∪ B)) :
    ∑ e : I ≃ J, ∫ y in Set.Icc (0 : I → ℝ) 1,
        ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T (Sof A B I J) m e y) =
      ∑ τ : Equiv.Perm (Fin n),
        if Qd I J τ then Kint T A B m ψ τ (fun k => decide (k.1 ∈ I)) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun e _ => Function.Involutive.toPerm _ (tauF_inv hIJ e))
    (fun τ hτ => eOf τ (Finset.mem_filter.1 hτ).2.1 (Finset.mem_filter.1 hτ).2.2.1
      (Finset.mem_filter.1 hτ).2.2.2.1) ?_ ?_ ?_ ?_ ?_
  · intro e _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · rw [Function.Involutive.coe_toPerm]
      exact tauF_inv hIJ e
    · intro i hi
      rw [Function.Involutive.coe_toPerm]
      unfold tauF
      rw [dite_eq_left hi]
      exact (e _).2
    · intro j hj
      rw [Function.Involutive.coe_toPerm]
      unfold tauF
      rw [dite_eq_right (Finset.disjoint_right.1 hIJ hj), dite_eq_left hj]
      exact (e.symm _).2
    · intro ℓ h1 h2
      rw [Function.Involutive.coe_toPerm]
      unfold tauF
      rw [dite_eq_right h1, dite_eq_right h2]
  · intro τ _
    exact Finset.mem_univ _
  · intro e _
    ext i
    simp [eOf, tauF]
  · intro τ hτ
    have hQ := (Finset.mem_filter.1 hτ).2
    ext ℓ
    simp only [Function.Involutive.coe_toPerm, tauF, eOf, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases h1 : ℓ ∈ I
    · rw [dite_eq_left h1]
    · rw [dite_eq_right h1]
      by_cases h2 : ℓ ∈ J
      · rw [dite_eq_left h2]
      · rw [dite_eq_right h2, hQ.2.2.2 ℓ h1 h2]
  · intro e _
    refine (term_eq T A B m e (tauF_inv hIJ e) (fun i => ?_) (fun ℓ h1 h2 => ?_) hIJ hd)
    · rw [Function.Involutive.coe_toPerm]
      unfold tauF
      rw [dite_eq_left i.2]
    · rw [Function.Involutive.coe_toPerm]
      unfold tauF
      rw [dite_eq_right h1, dite_eq_right h2]


/-- Only `J = τ(I)` contributes to the sum over `J`. -/
lemma sum_J_eq {I : Finset (Fin n)} (τ : Equiv.Perm (Fin n)) (c : Finset (Fin n) → Prop)
    [DecidablePred c] (V : ℂ) :
    ∑ J : Finset (Fin n), (if c J ∧ Qd I J τ then V else 0) =
      if c (I.image τ) ∧ Qd I (I.image τ) τ then V else 0 := by
  rw [Finset.sum_eq_single_of_mem (I.image τ) (Finset.mem_univ _)]
  intro J _ hJ
  rw [ite_eq_right_iff]
  intro h
  exact absurd (eq_image_of_Qd h.2) hJ

/-- The set `𝓘` of the orientation `s`: `k` if `s k`, `τ k` otherwise. -/
def Iof (τ : Equiv.Perm (Fin n)) (s : {i // i < τ i} → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun ℓ =>
    (∃ h : ℓ < τ ℓ, s ⟨ℓ, h⟩ = true) ∨ (∃ h : τ ℓ < τ (τ ℓ), s ⟨τ ℓ, h⟩ = false)

section Iof

variable {τ : Equiv.Perm (Fin n)} (hτ : Function.Involutive τ) (s : {i // i < τ i} → Bool)
include hτ

lemma mem_Iof_pair (k : {i // i < τ i}) : k.1 ∈ Iof τ s ↔ s k = true := by
  simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
    · exact hs
    · rw [hτ] at h
      exact absurd (h.trans k.2) (lt_irrefl _)
  · intro hs
    exact Or.inl ⟨k.2, hs⟩

lemma mem_Iof_tau (k : {i // i < τ i}) : τ k.1 ∈ Iof τ s ↔ s k = false := by
  simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and]
  have hk : ∀ h : τ (τ k.1) < τ (τ (τ k.1)), (⟨τ (τ k.1), h⟩ : {i // i < τ i}) = k :=
    fun h => Subtype.ext (hτ k.1)
  constructor
  · rintro (⟨h, hs⟩ | ⟨h, hs⟩)
    · rw [hτ] at h
      exact absurd (h.trans k.2) (lt_irrefl _)
    · rwa [hk h] at hs
  · intro hs
    have h : τ (τ k.1) < τ (τ (τ k.1)) := by
      rw [hτ]
      exact k.2
    exact Or.inr ⟨h, by rwa [hk h]⟩

omit hτ in
lemma not_mem_Iof_fix {ℓ : Fin n} (h : τ ℓ = ℓ) : ℓ ∉ Iof τ s := by
  simp only [Iof, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · rw [h] at h1
    exact lt_irrefl _ h1
  · rw [h, h] at h1
    exact lt_irrefl _ h1

omit s in
lemma exists_pair {ℓ : Fin n} (h : τ ℓ ≠ ℓ) : ∃ k : {i // i < τ i}, k.1 = ℓ ∨ τ k.1 = ℓ := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · exact ⟨⟨τ ℓ, by rw [hτ]; exact h1⟩, Or.inr (hτ ℓ)⟩
  · exact ⟨⟨ℓ, h1⟩, Or.inl rfl⟩

lemma Iof_not_tau {ℓ : Fin n} (h : ℓ ∈ Iof τ s) : τ ℓ ∉ Iof τ s := by
  have hm : τ ℓ ≠ ℓ := fun h' => not_mem_Iof_fix s h' h
  obtain ⟨k, rfl | rfl⟩ := exists_pair hτ hm
  · rw [mem_Iof_pair hτ] at h
    rw [mem_Iof_tau hτ, h]
    decide
  · rw [mem_Iof_tau hτ] at h
    rw [hτ, mem_Iof_pair hτ, h]
    decide

lemma Iof_cover {ℓ : Fin n} (h : τ ℓ ≠ ℓ) : ℓ ∈ Iof τ s ∨ τ ℓ ∈ Iof τ s := by
  obtain ⟨k, rfl | rfl⟩ := exists_pair hτ h
  · rw [mem_Iof_pair hτ, mem_Iof_tau hτ]
    cases s k <;> simp
  · rw [mem_Iof_tau hτ, hτ, mem_Iof_pair hτ]
    cases s k <;> simp

end Iof

/-- The conditions on `(𝓘, τ(𝓘))`, for a set `𝓘` of representatives of the pairs of `τ`. -/
lemma cond_of_rep {τ : Equiv.Perm (Fin n)} (hτ : Function.Involutive τ)
    (hfix : ∀ ℓ ∈ A ∪ B, τ ℓ = ℓ) {I : Finset (Fin n)} (ha : ∀ ℓ ∈ I, τ ℓ ∉ I)
    (hb : ∀ ℓ, τ ℓ ≠ ℓ → ℓ ∈ I ∨ τ ℓ ∈ I) :
    (Disjoint I (I.image τ) ∧ Disjoint (I ∪ I.image τ) (A ∪ B) ∧ I.card = (I.image τ).card) ∧
      Qd I (I.image τ) τ := by
  have hmov : ∀ ℓ ∈ I, τ ℓ ≠ ℓ := fun ℓ hℓ h => ha ℓ hℓ (by rw [h]; exact hℓ)
  refine ⟨⟨?_, ?_, ?_⟩, hτ, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun ℓ hℓ h => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact ha _ hℓ (by rw [hτ]; exact hi)
  · refine Finset.disjoint_left.2 fun ℓ hℓ h => ?_
    rcases Finset.mem_union.1 hℓ with hℓ | hℓ
    · exact hmov ℓ hℓ (hfix ℓ h)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hℓ
      have := hfix _ h
      rw [hτ] at this
      exact hmov i hi this.symm
  · exact (Finset.card_image_of_injective _ τ.injective).symm
  · intro i hi
    exact Finset.mem_image_of_mem _ hi
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    rw [hτ]
    exact hi
  · intro ℓ h1 h2
    by_contra h
    rcases hb ℓ h with h' | h'
    · exact h1 h'
    · exact h2 (Finset.mem_image.2 ⟨τ ℓ, h', hτ ℓ⟩)

lemma rep_of_cond {τ : Equiv.Perm (Fin n)} {I : Finset (Fin n)}
    (h : (Disjoint I (I.image τ) ∧ Disjoint (I ∪ I.image τ) (A ∪ B) ∧
      I.card = (I.image τ).card) ∧ Qd I (I.image τ) τ) :
    (∀ ℓ ∈ I, τ ℓ ∉ I) ∧ (∀ ℓ, τ ℓ ≠ ℓ → ℓ ∈ I ∨ τ ℓ ∈ I) ∧ τ ∈ matchings (A ∪ B) := by
  obtain ⟨⟨h1, h2, -⟩, hτ, -, -, h4⟩ := h
  refine ⟨fun ℓ hℓ h => Finset.disjoint_left.1 h1 h (Finset.mem_image_of_mem _ hℓ), ?_, ?_⟩
  · intro ℓ hℓ
    by_contra h
    rw [not_or] at h
    refine hℓ (h4 ℓ h.1 fun h' => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h'
    rw [hτ] at h
    exact h.2 hi
  · refine mem_of_inv hτ fun ℓ hℓ => h4 ℓ (fun h => ?_) (fun h => ?_)
    · exact Finset.disjoint_left.1 h2 (Finset.mem_union_left _ h) hℓ
    · exact Finset.disjoint_left.1 h2 (Finset.mem_union_right _ h) hℓ

/-- The sum over `𝓘` for one `τ`: the sets of representatives are the orientations. -/
lemma sum_I_eq (τ : Equiv.Perm (Fin n)) :
    ∑ I : Finset (Fin n),
      (if (Disjoint I (I.image τ) ∧ Disjoint (I ∪ I.image τ) (A ∪ B) ∧
          I.card = (I.image τ).card) ∧ Qd I (I.image τ) τ then
        Kint T A B m ψ τ (fun k => decide (k.1 ∈ I)) else 0) =
      if τ ∈ matchings (A ∪ B) then ∑ s : {i // i < τ i} → Bool, Kint T A B m ψ τ s else 0 := by
  by_cases hM : τ ∈ matchings (A ∪ B)
  · have hτ := inv_of_mem hM
    have hfix := fix_of_mem hM
    simp only [hM, ↓reduceIte]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun I k => decide (k.1 ∈ I)) (fun s => Iof τ s) ?_ ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_univ _
    · intro s _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, cond_of_rep A B hτ hfix
        (fun ℓ hℓ => Iof_not_tau hτ s hℓ) (fun ℓ hℓ => Iof_cover hτ s hℓ)⟩
    · intro I hI
      obtain ⟨ha, hb, -⟩ := rep_of_cond A B (Finset.mem_filter.1 hI).2
      ext ℓ
      by_cases hℓ : τ ℓ = ℓ
      · exact iff_of_false (not_mem_Iof_fix _ hℓ) fun h => ha ℓ h (hℓ.symm ▸ h)
      obtain ⟨k, rfl | rfl⟩ := exists_pair hτ hℓ
      · rw [mem_Iof_pair hτ, decide_eq_true_iff]
      · rw [mem_Iof_tau hτ, decide_eq_false_iff_not]
        constructor
        · intro h
          rcases hb k.1 (ne_of_lt k.2).symm with h' | h'
          · exact absurd h' h
          · exact h'
        · intro h h'
          exact ha _ h (by rw [hτ]; exact h')
    · intro s _
      funext k
      simp only [mem_Iof_pair hτ, Bool.decide_eq_true]
    · intro I _
      rfl
  · simp only [hM, ↓reduceIte]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [ite_eq_right_iff]
    intro h
    exact absurd (rep_of_cond A B h).2.2 hM

end Comb

end OrientAux

open OrientAux in
/-- The sum over oriented pairs `(𝓘, 𝓙, σ)` outside `𝒜 ∪ ℬ` is the sum over matchings. -/
theorem orient {n : ℕ} (T : ℝ) {A B : Finset (Fin n)} (hAB : Disjoint A B) (m : Fin n → ℕ)
    {M σ : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hψ : Tame M ψ) (hs : SuppIn σ ψ) (hσ : σ < 2) :
    ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        (if Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card then
          ∑ e : I ≃ J, ∫ y in Set.Icc (0 : I → ℝ) 1,
            ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T (Sof A B I J) m e y)
        else 0) =
      ∑ τ ∈ matchings (A ∪ B),
        ∫ y : {i // i < τ i} → ℝ, ((∏ t, |y t| : ℝ) : ℂ) * ψ (Zpt T A B m τ y) := by
  have hψc : Continuous ψ :=
    (LipschitzWith.of_dist_le' (K := M) fun x y => by
      rw [dist_eq_norm]
      exact hψ.2 x y).continuous
  rw [Finset.sum_congr rfl fun τ hτ =>
    integral_zpt T A B m hψc hs hσ (inv_of_mem hτ) (fix_of_mem hτ)]
  calc _ = ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), ∑ τ : Equiv.Perm (Fin n),
          if (Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card) ∧ Qd I J τ then
            Kint T A B m ψ τ (fun k => decide (k.1 ∈ I)) else 0 := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        split_ifs with h
        · rw [sum_equiv_eq T A B m ψ h.1 h.2.1]
          simp only [h, true_and]
        · exact (Finset.sum_eq_zero fun τ _ => ite_eq_right_iff.2 fun h' => absurd h'.1 h).symm
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
          if (Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card) ∧ Qd I J τ then
            Kint T A B m ψ τ (fun k => decide (k.1 ∈ I)) else 0 :=
        (Finset.sum_congr rfl fun I _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ τ : Equiv.Perm (Fin n), ∑ I : Finset (Fin n),
          if (Disjoint I (I.image τ) ∧ Disjoint (I ∪ I.image τ) (A ∪ B) ∧
              I.card = (I.image τ).card) ∧ Qd I (I.image τ) τ then
            Kint T A B m ψ τ (fun k => decide (k.1 ∈ I)) else 0 :=
        Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun I _ =>
          sum_J_eq τ (fun J => Disjoint I J ∧ Disjoint (I ∪ J) (A ∪ B) ∧ I.card = J.card) _
    _ = ∑ τ : Equiv.Perm (Fin n),
          if τ ∈ matchings (A ∪ B) then
            ∑ s : {i // i < τ i} → Bool, Kint T A B m ψ τ s else 0 :=
        Finset.sum_congr rfl fun τ _ => sum_I_eq T A B m ψ τ
    _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]

end TwistedCorrelations.Proof.Sec5
