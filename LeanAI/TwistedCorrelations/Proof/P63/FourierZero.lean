/-
  Fourier inversion in the block variables, for `c = |𝒞| = 0`: the variable of the
  normalising block is fixed at `0` (`blockMeasure`), and integrating over the others
  produces the `δ`-factors of all blocks (the end of the proof of
  `f̃_c^{(q)} = f_c^{(q)}` in the paper).
-/
import LeanAI.TwistedCorrelations.Proof.P63.Defs

open scoped BigOperators ContDiff
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P63

open RS41 P52

variable {n : ℕ}

namespace FourierZero

/-! ## 1. The blocks when `𝒞 = ∅` -/

section Blocks

variable {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
  (hc : ((A ∪ B)ᶜ).card = 0)

/-- The coordinates of a block. -/
def kFin : Blocks FA FB → Finset (Fin n) := Sum.elim Subtype.val Subtype.val

variable {FA FB} in
lemma kFin_mem (P : Blocks FA FB) : kFin FA FB P ∈ FA.parts ∪ FB.parts := by
  rcases P with P | P
  · exact Finset.mem_union_left _ P.2
  · exact Finset.mem_union_right _ P.2

variable {FA FB} in
lemma kFin_nonempty (P : Blocks FA FB) : (kFin FA FB P).Nonempty := by
  rcases P with P | P
  · exact FA.nonempty_of_mem_parts P.2
  · exact FB.nonempty_of_mem_parts P.2

variable {FA FB} in
lemma exists_kFin_eq {Q : Finset (Fin n)} (hQ : Q ∈ FA.parts ∪ FB.parts) :
    ∃ P : Blocks FA FB, kFin FA FB P = Q := by
  rcases Finset.mem_union.1 hQ with h | h
  · exact ⟨Sum.inl ⟨Q, h⟩, rfl⟩
  · exact ⟨Sum.inr ⟨Q, h⟩, rfl⟩

include hc in
lemma mem_B_of_notMem_A {ℓ : Fin n} (h : ℓ ∉ A) : ℓ ∈ B := by
  have h0 : (A ∪ B)ᶜ = ∅ := Finset.card_eq_zero.1 hc
  by_contra hB
  have : ℓ ∈ (A ∪ B)ᶜ := by simp [h, hB]
  rw [h0] at this
  exact Finset.notMem_empty _ this

/-- The block containing `ℓ`. -/
def blk (ℓ : Fin n) : Blocks FA FB :=
  if h : ℓ ∈ A then Sum.inl ⟨FA.part ℓ, FA.part_mem.2 h⟩
  else Sum.inr ⟨FB.part ℓ, FB.part_mem.2 (mem_B_of_notMem_A hc h)⟩

lemma zPoint_eq (y : Blocks FA FB → ℝ) (x : Fin 0 → ℝ) (ℓ : Fin n) :
    zPoint FA FB hc y x ℓ = y (blk FA FB hc ℓ) := by
  unfold zPoint blk
  by_cases hA : ℓ ∈ A
  · rw [dite_eq_left hA, dite_eq_left hA]
  · rw [dite_eq_right hA, dite_eq_right hA, dite_eq_left (mem_B_of_notMem_A hc hA)]

variable {FA FB hc}

lemma mem_kFin_iff (hAB : Disjoint A B) {ℓ : Fin n} {P : Blocks FA FB} :
    ℓ ∈ kFin FA FB P ↔ blk FA FB hc ℓ = P := by
  rcases P with ⟨P, hP⟩ | ⟨P, hP⟩
  · simp only [kFin, Sum.elim_inl]
    constructor
    · intro h
      have hA : ℓ ∈ A := FA.le hP h
      rw [blk, dite_eq_left hA]
      exact congrArg Sum.inl (Subtype.ext (FA.part_eq_of_mem hP h))
    · intro h
      by_cases hA : ℓ ∈ A
      · rw [blk, dite_eq_left hA, Sum.inl.injEq, Subtype.mk.injEq] at h
        rw [← h]
        exact FA.mem_part hA
      · rw [blk, dite_eq_right hA] at h
        exact absurd h Sum.inr_ne_inl
  · simp only [kFin, Sum.elim_inr]
    constructor
    · intro h
      have hB : ℓ ∈ B := FB.le hP h
      have hA : ℓ ∉ A := Finset.disjoint_right.1 hAB hB
      rw [blk, dite_eq_right hA]
      exact congrArg Sum.inr (Subtype.ext (FB.part_eq_of_mem hP h))
    · intro h
      by_cases hA : ℓ ∈ A
      · rw [blk, dite_eq_left hA] at h
        exact absurd h Sum.inl_ne_inr
      · rw [blk, dite_eq_right hA, Sum.inr.injEq, Subtype.mk.injEq] at h
        rw [← h]
        exact FB.mem_part (mem_B_of_notMem_A hc hA)

lemma mem_kFin_blk (hAB : Disjoint A B) (ℓ : Fin n) : ℓ ∈ kFin FA FB (blk FA FB hc ℓ) :=
  (mem_kFin_iff (hc := hc) hAB).2 rfl

lemma tOf_kFin (hAB : Disjoint A B) (s : Blocks FA FB → ℝ) (P : Blocks FA FB) :
    tOf s (kFin FA FB P) = s P := by
  rcases P with ⟨P, hP⟩ | ⟨P, hP⟩
  · simp [tOf, kFin, hP]
  · have hPA : P ∉ FA.parts := fun h => by
      obtain ⟨ℓ, hℓ⟩ := FB.nonempty_of_mem_parts hP
      exact Finset.disjoint_left.1 hAB (FA.le h hℓ) (FB.le hP hℓ)
    simp [tOf, kFin, hP, hPA]

lemma filter_eq (hAB : Disjoint A B) (ℓ : Fin n) :
    (FA.parts ∪ FB.parts).filter (ℓ ∈ ·) = {kFin FA FB (blk FA FB hc ℓ)} := by
  ext Q
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hQ, hℓ⟩
    obtain ⟨P, rfl⟩ := exists_kFin_eq hQ
    rw [(mem_kFin_iff (hc := hc) hAB).1 hℓ]
  · rintro rfl
    exact ⟨kFin_mem _, mem_kFin_blk hAB ℓ⟩

lemma isFree_iff (hAB : Disjoint A B) (ℓ : Fin n) :
    IsFree (FA.parts ∪ FB.parts) ℓ ↔ ∃ ℓ', blk FA FB hc ℓ' = blk FA FB hc ℓ ∧ ℓ' < ℓ := by
  constructor
  · rintro ⟨Q, hQ, hℓQ, ℓ', hℓ', hlt⟩
    obtain ⟨P, rfl⟩ := exists_kFin_eq hQ
    rw [mem_kFin_iff (hc := hc) hAB] at hℓQ hℓ'
    exact ⟨ℓ', hℓ'.trans hℓQ.symm, hlt⟩
  · rintro ⟨ℓ', h, hlt⟩
    exact ⟨_, kFin_mem (blk FA FB hc ℓ), mem_kFin_blk hAB ℓ, ℓ', (mem_kFin_iff (hc := hc) hAB).2 h, hlt⟩

lemma eq_of_not_isFree (hAB : Disjoint A B) {ℓ ℓ' : Fin n}
    (h : ¬ IsFree (FA.parts ∪ FB.parts) ℓ) (h' : ¬ IsFree (FA.parts ∪ FB.parts) ℓ')
    (heq : blk FA FB hc ℓ = blk FA FB hc ℓ') : ℓ = ℓ' := by
  rw [isFree_iff (hc := hc) hAB] at h h'
  simp only [not_exists, not_and, not_lt] at h h'
  exact le_antisymm (h ℓ' heq.symm) (h' ℓ heq)

lemma exists_not_isFree (hAB : Disjoint A B) (P : Blocks FA FB) :
    ∃ ℓ, ¬ IsFree (FA.parts ∪ FB.parts) ℓ ∧ blk FA FB hc ℓ = P := by
  have hmem := Finset.min'_mem _ (kFin_nonempty P)
  refine ⟨(kFin FA FB P).min' (kFin_nonempty P), ?_, (mem_kFin_iff (hc := hc) hAB).1 hmem⟩
  rw [isFree_iff (hc := hc) hAB]
  rintro ⟨ℓ', h, hlt⟩
  rw [(mem_kFin_iff (hc := hc) hAB).1 hmem] at h
  exact absurd hlt (not_lt.2 (Finset.min'_le _ _ ((mem_kFin_iff (hc := hc) hAB).2 h)))

lemma fiberPt_not_isFree (hAB : Disjoint A B) (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (v : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) {ℓ : Fin n}
    (h : ¬ IsFree (FA.parts ∪ FB.parts) ℓ) :
    fiberPt (FA.parts ∪ FB.parts) t w v ℓ = t (kFin FA FB (blk FA FB hc ℓ)) -
      ∑ u : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ},
        if u.1 ∈ kFin FA FB (blk FA FB hc ℓ) then v u else 0 :=
  Fubini.fiberPt_of_filter_eq h (filter_eq hAB ℓ)

variable (FA FB hc) in
/-- `Y_P(w) = Σ_{ℓ ∈ P} w_ℓ`. -/
def bS (P : Blocks FA FB) (w : Fin n → ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ => blk FA FB hc ℓ = P), w ℓ

/-- The block sums of `fiberPt` are the prescribed values. -/
lemma bS_fiberPt (hAB : Disjoint A B) (t : Finset (Fin n) → ℝ) (w : Fin n → ℝ)
    (v : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ} → ℝ) (P : Blocks FA FB) :
    bS FA FB hc P (fiberPt (FA.parts ∪ FB.parts) t w v) = t (kFin FA FB P) := by
  obtain ⟨ℓ₀, h₀, rfl⟩ := exists_not_isFree (hc := hc) hAB P
  unfold bS
  rw [← Finset.sum_filter_add_sum_filter_not _ (IsFree (FA.parts ∪ FB.parts))]
  have h2 : (Finset.univ.filter (fun ℓ => blk FA FB hc ℓ = blk FA FB hc ℓ₀)).filter
      (fun ℓ => ¬ IsFree (FA.parts ∪ FB.parts) ℓ) = {ℓ₀} := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h, hf⟩
      exact eq_of_not_isFree hAB hf h₀ h
    · rintro rfl
      exact ⟨rfl, h₀⟩
  have h1 : ∑ ℓ ∈ (Finset.univ.filter (fun ℓ => blk FA FB hc ℓ = blk FA FB hc ℓ₀)).filter
      (IsFree (FA.parts ∪ FB.parts)), fiberPt (FA.parts ∪ FB.parts) t w v ℓ =
      ∑ u : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ},
        if u.1 ∈ kFin FA FB (blk FA FB hc ℓ₀) then v u else 0 := by
    calc _ = ∑ ℓ ∈ Finset.univ.filter (IsFree (FA.parts ∪ FB.parts)),
          if blk FA FB hc ℓ = blk FA FB hc ℓ₀ then fiberPt (FA.parts ∪ FB.parts) t w v ℓ
            else 0 := by
          rw [← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]
          congr 1
          ext ℓ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
      _ = ∑ u : {ℓ // IsFree (FA.parts ∪ FB.parts) ℓ},
          if blk FA FB hc u.1 = blk FA FB hc ℓ₀ then fiberPt (FA.parts ∪ FB.parts) t w v u.1
            else 0 :=
          Finset.sum_subtype _ (by simp) (fun ℓ => if blk FA FB hc ℓ = blk FA FB hc ℓ₀ then
            fiberPt (FA.parts ∪ FB.parts) t w v ℓ else 0)
      _ = _ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [Fubini.fiberPt_of_isFree u.2, mem_kFin_iff (hc := hc) hAB]
  rw [h1, h2, Finset.sum_singleton, fiberPt_not_isFree (hc := hc) hAB t w v h₀]
  ring

/-- `Σ_ℓ g(P(ℓ)) w_ℓ = Σ_P g(P) Y_P(w)`. -/
lemma sum_blk_mul (g : Blocks FA FB → ℝ) (w : Fin n → ℝ) :
    ∑ ℓ, g (blk FA FB hc ℓ) * w ℓ = ∑ P, g P * bS FA FB hc P w := by
  unfold bS
  rw [← Finset.sum_fiberwise Finset.univ (blk FA FB hc) (fun ℓ => g (blk FA FB hc ℓ) * w ℓ)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [(Finset.mem_filter.1 hℓ).2]

lemma sum_eq_sum_bS (w : Fin n → ℝ) : ∑ ℓ, w ℓ = ∑ P, bS FA FB hc P w := by
  have := sum_blk_mul (FA := FA) (FB := FB) (hc := hc) (fun _ => 1) w
  simpa using this

end Blocks

/-! ## 2. Splitting off one index; the measure with one variable fixed at `0` -/

section Split

variable {ι : Type*} [DecidableEq ι] (i₀ : ι) {k : ℕ} (κ : Fin k ≃ {i // i ≠ i₀})

/-- The point of `ℝ^ι` with the value `a` at `i₀` and `y (κ⁻¹ i)` at `i ≠ i₀`. -/
def extK (a : ℝ) (y : Fin k → ℝ) : ι → ℝ :=
  fun i => if h : i = i₀ then a else y (κ.symm ⟨i, h⟩)

lemma extK_self (a : ℝ) (y : Fin k → ℝ) : extK i₀ κ a y i₀ = a :=
  dite_eq_left rfl

lemma extK_κ (a : ℝ) (y : Fin k → ℝ) (j : Fin k) : extK i₀ κ a y (κ j) = y j := by
  rw [extK, dite_eq_right (κ j).2]
  simp

lemma sum_split [Fintype ι] {M : Type*} [AddCommMonoid M] (f : ι → M) :
    ∑ i, f i = f i₀ + ∑ j, f (κ j) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne f i₀, (κ.sum_comp fun i => f i.1)]

lemma continuous_extK (a : ℝ) : Continuous (extK i₀ κ a) := by
  refine continuous_pi fun i => ?_
  unfold extK
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

lemma isClosedEmbedding_extK [Fintype ι] (a : ℝ) : Topology.IsClosedEmbedding (extK i₀ κ a) :=
  Function.LeftInverse.isClosedEmbedding (f := fun y j => y (κ j))
    (fun y => funext fun _ => extK_κ i₀ κ a y _) (continuous_pi fun _ => continuous_apply _)
    (continuous_extK i₀ κ a)

/-- A product measure with a Dirac factor at `i₀` is the image of Lebesgue measure on the other
variables. -/
lemma pi_eq_map_extK [Fintype ι] (μ : ι → Measure ℝ) (h₀ : μ i₀ = Measure.dirac 0)
    (h₁ : ∀ i, i ≠ i₀ → μ i = volume) :
    Measure.pi μ = Measure.map (extK i₀ κ 0) volume := by
  have : ∀ i, SigmaFinite (μ i) := fun i => by
    by_cases h : i = i₀
    · rw [h, h₀]; infer_instance
    · rw [h₁ i h]; infer_instance
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (continuous_extK i₀ κ 0).measurable (MeasurableSet.univ_pi hs),
    Fintype.prod_eq_mul_prod_subtype_ne _ i₀, h₀, Measure.dirac_apply' _ (hs i₀)]
  by_cases h0 : (0 : ℝ) ∈ s i₀
  · have hpre : extK i₀ κ 0 ⁻¹' Set.univ.pi s = Set.univ.pi fun j => s (κ j) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h j
        have := h (κ j)
        rwa [extK_κ] at this
      · intro h i
        by_cases hi : i = i₀
        · subst hi
          rw [extK_self]
          exact h0
        · obtain ⟨j, hj⟩ : ∃ j, (κ j).1 = i := ⟨κ.symm ⟨i, hi⟩, by simp⟩
          subst hj
          rw [extK_κ]
          exact h j
    rw [hpre, volume_pi_pi, Set.indicator_of_mem h0, Pi.one_apply, one_mul,
      ← (κ.prod_comp fun i => μ i.1 (s i.1))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [h₁ _ (κ j).2]
  · have hpre : extK i₀ κ 0 ⁻¹' Set.univ.pi s = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_empty_iff_false, iff_false,
        not_forall]
      exact ⟨i₀, by rw [extK_self]; exact h0⟩
    rw [hpre, measure_empty, Set.indicator_of_notMem h0, zero_mul]

lemma integral_pi_eq [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ι → Measure ℝ) (h₀ : μ i₀ = Measure.dirac 0) (h₁ : ∀ i, i ≠ i₀ → μ i = volume)
    (F : (ι → ℝ) → E) :
    ∫ y, F y ∂(Measure.pi μ) = ∫ y, F (extK i₀ κ 0 y) := by
  rw [pi_eq_map_extK i₀ κ μ h₀ h₁,
    (isClosedEmbedding_extK i₀ κ 0).measurableEmbedding.integral_map]

lemma integrable_pi_iff [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    (μ : ι → Measure ℝ) (h₀ : μ i₀ = Measure.dirac 0) (h₁ : ∀ i, i ≠ i₀ → μ i = volume)
    (F : (ι → ℝ) → E) :
    Integrable F (Measure.pi μ) ↔ Integrable (fun y => F (extK i₀ κ 0 y)) := by
  rw [pi_eq_map_extK i₀ κ μ h₀ h₁,
    (isClosedEmbedding_extK i₀ κ 0).measurableEmbedding.integrable_map_iff]
  rfl

end Split

/-! ## 3. The hyperplane `Σ w = -L`, parametrised by eliminating any coordinate -/

section Hyperplane

/-- `(a, b) ↦ (-L - a - Σ b, b)`, an involution. -/
def reflE (L : ℝ) (m : ℕ) : (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × (Fin m → ℝ)) where
  toFun p := (-L - p.1 - ∑ i, p.2 i, p.2)
  invFun p := (-L - p.1 - ∑ i, p.2 i, p.2)
  left_inv p := by ext <;> simp; ring
  right_inv p := by ext <;> simp; ring
  measurable_toFun := by
    change Measurable fun p : ℝ × (Fin m → ℝ) => (-L - p.1 - ∑ i, p.2 i, p.2)
    fun_prop
  measurable_invFun := by
    change Measurable fun p : ℝ × (Fin m → ℝ) => (-L - p.1 - ∑ i, p.2 i, p.2)
    fun_prop

lemma reflE_apply (L : ℝ) {m : ℕ} (p : ℝ × (Fin m → ℝ)) :
    reflE L m p = (-L - p.1 - ∑ i, p.2 i, p.2) := rfl

lemma measurePreserving_reflE (L : ℝ) (m : ℕ) : MeasurePreserving (reflE L m) := by
  show MeasurePreserving (reflE L m) (volume.prod volume) (volume.prod volume)
  have h := MeasurePreserving.skew_product (μa := (volume : Measure (Fin m → ℝ)))
    (μb := (volume : Measure (Fin m → ℝ))) (μc := (volume : Measure ℝ))
    (μd := (volume : Measure ℝ)) (f := id) (MeasurePreserving.id _)
    (g := fun u a => (-L - ∑ i, u i) - a) (by fun_prop)
    (Filter.Eventually.of_forall fun u => (Measure.measurePreserving_sub_left volume _).map_eq)
  have hs := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
    (ν := (volume : Measure ℝ))).comp (h.comp Measure.measurePreserving_swap)
  convert hs using 1
  funext p
  simp only [reflE_apply, Function.comp_apply, Prod.swap_prod_mk, id_eq, Prod.fst_swap,
    Prod.snd_swap, Prod.mk.injEq, and_true]
  ring

/-- The hyperplane integral of `intDelta` may eliminate any coordinate `j` instead of the
first one. -/
theorem integral_cons_eq_insertNth {m : ℕ} (G : (Fin (m + 1) → ℝ) → ℂ) (L : ℝ)
    (j : Fin (m + 1)) :
    ∫ u : Fin m → ℝ, G (Fin.cons (-L - ∑ i, u i) u) =
      ∫ u : Fin m → ℝ, G (j.insertNth (-L - ∑ i, u i) u) := by
  induction j using Fin.cases with
  | zero => simp only [Fin.insertNth_zero']
  | succ k =>
    cases m with
    | zero => exact k.elim0
    | succ m =>
      have e₁ := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) k).symm
      have e₀ := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      have hR := measurePreserving_reflE L m
      rw [← e₁.integral_comp', ← e₀.integral_comp']
      rw [← hR.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        reflE_apply, Fin.sum_insertNth, Fin.insertNth_zero', Fin.sum_cons]
      have h1 : -L - (-L - p.1 - ∑ i, p.2 i + ∑ i, p.2 i) = p.1 := by ring
      have h2 : -L - (p.1 + ∑ i, p.2 i) = -L - p.1 - ∑ i, p.2 i := by ring
      rw [h1, h2]
      change G (Fin.cons p.1 (k.insertNth (-L - p.1 - ∑ i, p.2 i) p.2)) =
        G (k.succ.insertNth (-L - p.1 - ∑ i, p.2 i) ((0 : Fin (m + 1)).insertNth p.1 p.2))
      rw [Fin.insertNth_zero', Fin.insertNth_succ_cons]

end Hyperplane

/-! ## 4. The change of variables `u ↦ (s', p)` on the hyperplane -/

/-- The free coordinates of `F_𝒜 ∪ F_ℬ`. -/
abbrev Fr {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) : Type :=
  {ℓ : Fin n // IsFree (FA.parts ∪ FB.parts) ℓ}

section Change

variable {m : ℕ} {A B : Finset (Fin (m + 1))} {FA : Finpartition A} {FB : Finpartition B}
  {hc : ((A ∪ B)ᶜ).card = 0} (hAB : Disjoint A B) {j₁ : Fin (m + 1)}
  (hj₁ : ¬ IsFree (FA.parts ∪ FB.parts) j₁) {k : ℕ}
  (κ : Fin k ≃ {P : Blocks FA FB // P ≠ blk FA FB hc j₁})

include hAB hj₁ in
lemma blk_succAbove_ne (i : Fin m) (h : ¬ IsFree (FA.parts ∪ FB.parts) (j₁.succAbove i)) :
    blk FA FB hc (j₁.succAbove i) ≠ blk FA FB hc j₁ := fun heq =>
  Fin.succAbove_ne j₁ i (eq_of_not_isFree hAB h hj₁ heq)

/-- The coordinates `u_i = w_{j₁.succAbove i}` of the hyperplane, sorted into the free ones and
the smallest elements of the blocks other than the normalising one. -/
def eFun (i : Fin m) : Fr FA FB ⊕ Fin k :=
  if h : IsFree (FA.parts ∪ FB.parts) (j₁.succAbove i) then Sum.inl ⟨_, h⟩
  else Sum.inr (κ.symm ⟨blk FA FB hc (j₁.succAbove i), blk_succAbove_ne hAB hj₁ i h⟩)

lemma eFun_bijective : Function.Bijective (eFun hAB hj₁ κ) := by
  constructor
  · intro i i' h
    unfold eFun at h
    by_cases h1 : IsFree (FA.parts ∪ FB.parts) (j₁.succAbove i) <;>
      by_cases h2 : IsFree (FA.parts ∪ FB.parts) (j₁.succAbove i')
    · rw [dite_eq_left h1, dite_eq_left h2, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact Fin.succAbove_right_injective h
    · rw [dite_eq_left h1, dite_eq_right h2] at h
      exact absurd h Sum.inl_ne_inr
    · rw [dite_eq_right h1, dite_eq_left h2] at h
      exact absurd h Sum.inr_ne_inl
    · rw [dite_eq_right h1, dite_eq_right h2, Sum.inr.injEq, κ.symm.apply_eq_iff_eq,
        Subtype.mk.injEq] at h
      exact Fin.succAbove_right_injective (eq_of_not_isFree hAB h1 h2 h)
  · rintro (⟨ℓ, hℓ⟩ | j)
    · have hne : ℓ ≠ j₁ := fun h => hj₁ (h ▸ hℓ)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      refine ⟨i, ?_⟩
      subst hi
      rw [eFun, dite_eq_left hℓ]
    · obtain ⟨ℓ, hℓ, hblk⟩ := exists_not_isFree (hc := hc) hAB (κ j).1
      have hne : ℓ ≠ j₁ := fun h => (κ j).2 (hblk ▸ h ▸ rfl)
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      refine ⟨i, ?_⟩
      subst hi
      rw [eFun, dite_eq_right hℓ, Sum.inr.injEq, Equiv.symm_apply_eq]
      exact Subtype.ext hblk

/-- `Fin m ≃ Fr ⊕ Fin k`. -/
def eqv : Fin m ≃ Fr FA FB ⊕ Fin k := Equiv.ofBijective _ (eFun_bijective hAB hj₁ κ)

/-- Assembling `u` from the free coordinates and the smallest elements of the blocks. -/
def joinE : ((Fr FA FB → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin m → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (eqv hAB hj₁ κ).symm)

lemma measurePreserving_joinE : MeasurePreserving (joinE hAB hj₁ κ) :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ)

lemma joinE_apply (v : Fr FA FB → ℝ) (μ : Fin k → ℝ) (i : Fin m) :
    joinE hAB hj₁ κ (v, μ) i = Sum.elim v μ (eFun hAB hj₁ κ i) := by
  obtain ⟨x, rfl⟩ := (eqv hAB hj₁ κ).symm.surjective i
  rw [joinE, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  have : eFun hAB hj₁ κ ((eqv hAB hj₁ κ).symm x) = x := (eqv hAB hj₁ κ).apply_symm_apply x
  rw [this]
  cases x <;> rfl

/-- `Σ_{ℓ ∈ P, ℓ free} v_ℓ` for the block `P = κ j`. -/
def fsum (v : Fr FA FB → ℝ) (j : Fin k) : ℝ :=
  ∑ u : Fr FA FB, if u.1 ∈ kFin FA FB (κ j).1 then v u else 0

lemma continuous_fsum : Continuous (fsum κ) := by
  refine continuous_pi fun j => continuous_finsetSum _ fun u _ => ?_
  split_ifs
  · exact continuous_apply u
  · exact continuous_const

/-- The shear `(v, s') ↦ (v, s' - fsum v)`. -/
def shearE : ((Fr FA FB → ℝ) × (Fin k → ℝ)) ≃ᵐ ((Fr FA FB → ℝ) × (Fin k → ℝ)) where
  toFun p := (p.1, p.2 - fsum κ p.1)
  invFun p := (p.1, p.2 + fsum κ p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk
    (measurable_snd.sub ((continuous_fsum κ).measurable.comp measurable_fst))
  measurable_invFun := measurable_fst.prodMk
    (measurable_snd.add ((continuous_fsum κ).measurable.comp measurable_fst))

lemma shearE_apply (p : (Fr FA FB → ℝ) × (Fin k → ℝ)) :
    shearE κ p = (p.1, p.2 - fsum κ p.1) := rfl

lemma measurePreserving_shearE : MeasurePreserving (shearE κ) := by
  have h := (MeasurePreserving.id (volume : Measure (Fr FA FB → ℝ))).skew_product
    (g := fun v μ => μ - fsum κ v)
    (measurable_snd.sub ((continuous_fsum κ).measurable.comp measurable_fst))
    (Filter.Eventually.of_forall fun v => (measurePreserving_sub_right volume _).map_eq)
  exact h

/-- The point of the hyperplane `Σ w = -L` with block sums `s'` on the blocks `κ j` and free
coordinates `v`. -/
def Ψ (L : ℝ) (s' : Fin k → ℝ) (v : Fr FA FB → ℝ) : Fin (m + 1) → ℝ :=
  fiberPt (FA.parts ∪ FB.parts) (tOf (extK (blk FA FB hc j₁) κ (-L - ∑ j, s' j) s'))
    (embedC _ hc Fin.elim0) v

/-- The composite change of variables. -/
def Ξ : ((Fr FA FB → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin m → ℝ) :=
  (shearE κ).trans (joinE hAB hj₁ κ)

lemma measurePreserving_Ξ : MeasurePreserving (Ξ hAB hj₁ κ) :=
  (measurePreserving_joinE hAB hj₁ κ).comp (measurePreserving_shearE κ)

lemma Ξ_apply (L : ℝ) (v : Fr FA FB → ℝ) (s' : Fin k → ℝ) (i : Fin m) :
    Ξ hAB hj₁ κ (v, s') i = Ψ κ L s' v (j₁.succAbove i) := by
  rw [Ξ, MeasurableEquiv.trans_apply, shearE_apply, joinE_apply, Ψ]
  unfold eFun
  by_cases h : IsFree (FA.parts ∪ FB.parts) (j₁.succAbove i)
  · rw [dite_eq_left h, Sum.elim_inl, Fubini.fiberPt_of_isFree h]
  · rw [dite_eq_right h, Sum.elim_inr, fiberPt_not_isFree hAB _ _ _ h, tOf_kFin hAB, extK,
      dite_eq_right (blk_succAbove_ne hAB hj₁ i h), Pi.sub_apply, fsum,
      Equiv.apply_symm_apply]

include hAB in
lemma sum_Ψ (L : ℝ) (s' : Fin k → ℝ) (v : Fr FA FB → ℝ) : ∑ ℓ, Ψ κ L s' v ℓ = -L := by
  rw [sum_eq_sum_bS (FA := FA) (FB := FB) (hc := hc)]
  simp only [Ψ, bS_fiberPt hAB, tOf_kFin hAB]
  rw [sum_split (blk FA FB hc j₁) κ, extK_self]
  simp only [extK_κ]
  ring

lemma insertNth_Ξ (L : ℝ) (p : (Fr FA FB → ℝ) × (Fin k → ℝ)) :
    j₁.insertNth (-L - ∑ i, Ξ hAB hj₁ κ p i) (Ξ hAB hj₁ κ p) = Ψ κ L p.2 p.1 := by
  have h1 : Ξ hAB hj₁ κ p = j₁.removeNth (Ψ κ L p.2 p.1) :=
    funext fun i => Ξ_apply hAB hj₁ κ L p.1 p.2 i
  have h2 := Fin.add_sum_removeNth j₁ (Ψ κ L p.2 p.1)
  rw [sum_Ψ hAB κ] at h2
  have h3 : -L - ∑ i, Ξ hAB hj₁ κ p i = Ψ κ L p.2 p.1 j₁ := by
    rw [h1]
    linarith
  rw [h3, h1, Fin.insertNth_self_removeNth]

include hAB hj₁ in
/-- **The change of variables**: the integral over the hyperplane `Σ w = -L` is the integral
over the block sums `s'` of the blocks other than the normalising one and the free
coordinates `v`. -/
theorem intDelta_eq (L : ℝ) (G : (Fin (m + 1) → ℝ) → ℂ) :
    intDelta (m + 1) L G = ∫ p : (Fin k → ℝ) × (Fr FA FB → ℝ), G (Ψ κ L p.1 p.2) := by
  change ∫ u : Fin m → ℝ, G (Fin.cons (-L - ∑ i, u i) u) = _
  rw [integral_cons_eq_insertNth G L j₁, ← (measurePreserving_Ξ hAB hj₁ κ).integral_comp']
  simp only [insertNth_Ξ hAB hj₁ κ L]
  exact integral_prod_swap (fun p : (Fin k → ℝ) × (Fr FA FB → ℝ) => G (Ψ κ L p.1 p.2))

end Change

/-! ## 5. `D'` and the Fourier transform -/

section Dfun

variable {m : ℕ} {A B : Finset (Fin (m + 1))} {FA : Finpartition A} {FB : Finpartition B}
  {hc : ((A ∪ B)ᶜ).card = 0} (hAB : Disjoint A B) {j₁ : Fin (m + 1)}
  (hj₁ : ¬ IsFree (FA.parts ∪ FB.parts) j₁) {k : ℕ}
  (κ : Fin k ≃ {P : Blocks FA FB // P ≠ blk FA FB hc j₁})

/-- `D'(s') = ∫ ψ(Ψ(s', v)) dv`: the integral of `ψ` over `{w : Σ w = -L, Y_P(w) = s'_P}`. -/
def Dp (ψ : (Fin (m + 1) → ℝ) → ℂ) (L : ℝ) (s' : Fin k → ℝ) : ℂ :=
  ∫ v : Fr FA FB → ℝ, ψ (Ψ κ L s' v)

lemma contDiff_Ψ (L : ℝ) :
    ContDiff ℝ ∞ fun q : (Fin k → ℝ) × (Fr FA FB → ℝ) => Ψ κ L q.1 q.2 := by
  refine contDiff_pi.2 fun ℓ => ?_
  simp only [Ψ, fiberPt]
  split_ifs with h1 h2
  · exact (contDiff_apply ℝ ℝ _).comp contDiff_snd
  · refine ContDiff.sum fun P _ => ContDiff.sub ?_ (ContDiff.sum fun u _ => ?_)
    · simp only [tOf, extK]
      split_ifs
      all_goals first
        | exact contDiff_const
        | exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
        | exact contDiff_const.sub (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).comp contDiff_fst)
    · split_ifs
      · exact (contDiff_apply ℝ ℝ u).comp contDiff_snd
      · exact contDiff_const
  · exact contDiff_const

include hAB in
lemma isClosedEmbedding_Ψ (L : ℝ) :
    Topology.IsClosedEmbedding fun q : (Fin k → ℝ) × (Fr FA FB → ℝ) => Ψ κ L q.1 q.2 := by
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun w => (fun j => bS FA FB hc (κ j).1 w, fun u : Fr FA FB => w u.1)) ?_ ?_
    (contDiff_Ψ κ L).continuous
  · intro q
    refine Prod.ext (funext fun j => ?_) (funext fun u => ?_)
    · simp only [Ψ, bS_fiberPt hAB, tOf_kFin hAB, extK_κ]
    · exact Fubini.fiberPt_of_isFree u.2
  · refine Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun u => continuous_apply _)
    exact continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ

include hAB in
lemma isTest_Dp {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ) :
    ContDiff ℝ ∞ (Dp κ ψ L) ∧ HasCompactSupport (Dp κ ψ L) :=
  Smooth.contDiff_integral_of_hasCompactSupport
    (Φ := fun q : (Fin k → ℝ) × (Fr FA FB → ℝ) => ψ (Ψ κ L q.1 q.2))
    (hψ.1.comp (contDiff_Ψ κ L)) (hψ.2.comp_isClosedEmbedding (isClosedEmbedding_Ψ hAB κ L))

include hAB in
/-- The phase: with `y_{P₁} = 0`, `⟨z(y), Ψ(s', v)⟩ = ⟨y', s'⟩`. -/
lemma phase_Ψ (L : ℝ) (x : Fin 0 → ℝ) (y' s' : Fin k → ℝ) (v : Fr FA FB → ℝ) :
    ∑ ℓ, (zPoint FA FB hc (extK (blk FA FB hc j₁) κ 0 y') x ℓ : ℂ) * (Ψ κ L s' v ℓ : ℂ) =
      ∑ j, (y' j : ℂ) * (s' j : ℂ) := by
  have hreal : ∑ ℓ, zPoint FA FB hc (extK (blk FA FB hc j₁) κ 0 y') x ℓ * Ψ κ L s' v ℓ =
      ∑ j, y' j * s' j := by
    simp only [zPoint_eq]
    rw [sum_blk_mul]
    simp only [Ψ, bS_fiberPt hAB, tOf_kFin hAB]
    rw [sum_split (blk FA FB hc j₁) κ, extK_self, zero_mul, zero_add]
    simp only [extK_κ]
  have := congrArg (fun r : ℝ => (r : ℂ)) hreal
  push_cast at this
  exact this

include hAB hj₁ in
/-- **Step (a)**: with `y_{P₁} = 0`, `F_q(y)` is the Fourier transform of `D'` at `y'`. -/
lemma Fq_extK {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ) (x : Fin 0 → ℝ)
    (y' : Fin k → ℝ) :
    Fq FA FB hc x ψ L (extK (blk FA FB hc j₁) κ 0 y') = hatPi (Dp κ ψ L) y' := by
  rw [Fq, intDelta_eq hAB hj₁ κ L]
  simp only [phase_Ψ hAB κ L x y']
  have hint : Integrable (fun p : (Fin k → ℝ) × (Fr FA FB → ℝ) => ψ (Ψ κ L p.1 p.2) *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, (y' j : ℂ) * (p.1 j : ℂ))))
      (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hψ.1.continuous.comp (contDiff_Ψ κ L).continuous).mul (by fun_prop)
    · exact (hψ.2.comp_isClosedEmbedding (isClosedEmbedding_Ψ hAB κ L)).mul_right
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  unfold hatPi Dp
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
  dsimp only
  exact integral_mul_const _ _

end Dfun

/-! ## 6. The normalising block -/

lemma exists_normBlock {m : ℕ} {A B : Finset (Fin (m + 1))} (FA : Finpartition A)
    (FB : Finpartition B) (hc : ((A ∪ B)ᶜ).card = 0) (hAB : Disjoint A B) :
    ∃ j₁, ¬ IsFree (FA.parts ∪ FB.parts) j₁ ∧ normBlock 0 FA FB = some (blk FA FB hc j₁) := by
  by_cases hA : A.Nonempty
  · refine ⟨A.min' hA, ?_, ?_⟩
    · rw [isFree_iff (hc := hc) hAB]
      rintro ⟨ℓ', h, hlt⟩
      have h1 := mem_kFin_blk (FA := FA) (FB := FB) (hc := hc) hAB ℓ'
      rw [h, blk, dite_eq_left (A.min'_mem hA)] at h1
      exact absurd hlt (not_lt.2 (A.min'_le _ (FA.le (FA.part_mem.2 (A.min'_mem hA)) h1)))
    · simp [normBlock, hA, blk, A.min'_mem hA]
  · have hB : B.Nonempty := ⟨0, mem_B_of_notMem_A hc fun h => hA ⟨0, h⟩⟩
    have hBA : B.min' hB ∉ A := fun h => hA ⟨_, h⟩
    refine ⟨B.min' hB, ?_, ?_⟩
    · rw [isFree_iff (hc := hc) hAB]
      rintro ⟨ℓ', h, hlt⟩
      have h1 := mem_kFin_blk (FA := FA) (FB := FB) (hc := hc) hAB ℓ'
      rw [h, blk, dite_eq_right hBA] at h1
      exact absurd hlt (not_lt.2 (B.min'_le _ (FB.le (FB.part_mem.2 (B.min'_mem hB)) h1)))
    · simp [normBlock, hA, hB, blk, hBA]

end FourierZero

open FourierZero

/-- For `c = 0`, `y ↦ ∫_{Σ w = -L} ψ(w) e(-⟨z(y), w⟩) dw` is integrable for the measure with the
normalising block variable fixed at `0`. -/
theorem integrable_Fq_zero (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) (hc : ((A ∪ B)ᶜ).card = 0)
    (x : Fin 0 → ℝ) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ) :
    Integrable (Fq FA FB hc x ψ L) (blockMeasure 0 FA FB) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j₁, hj₁, hnorm⟩ := exists_normBlock FA FB hc hAB
  let κ := (Fintype.equivFin {P : Blocks FA FB // P ≠ blk FA FB hc j₁}).symm
  have h₀ : (if normBlock 0 FA FB = some (blk FA FB hc j₁) then Measure.dirac (0 : ℝ)
      else volume) = Measure.dirac 0 := by rw [hnorm, ite_eq_left rfl]
  have h₁ : ∀ P, P ≠ blk FA FB hc j₁ →
      (if normBlock 0 FA FB = some P then Measure.dirac (0 : ℝ) else volume) = volume :=
    fun P hP => by rw [hnorm, ite_eq_right fun h => hP (Option.some_injective _ h).symm]
  unfold blockMeasure
  rw [integrable_pi_iff (blk FA FB hc j₁) κ _ h₀ h₁]
  simp only [Fq_extK hAB hj₁ κ hψ L x]
  have hD := isTest_Dp hAB κ hψ L
  exact integrable_hatPi hD.1 hD.2

/-- For `c = 0` and block sums `s` with `Σ_P s_P = -L`: integrating
`e(⟨y, s⟩) ∫_{Σ w = -L} ψ(w) e(-⟨z(y), w⟩) dw` over the block variables, the normalising
one fixed at `0`, gives the integral of `ψ` over `{Σ_{ℓ ∈ P} w_ℓ = s_P for every block P}`. -/
theorem blockFourier_zero (hn : 0 < n) {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (FA : Finpartition A) (FB : Finpartition B) (hc : ((A ∪ B)ᶜ).card = 0)
    (x : Fin 0 → ℝ) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (L : ℝ)
    (s : Blocks FA FB → ℝ) (hs : ∑ P, s P = -L) :
    ∫ y, Complex.exp (2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (s P : ℂ)) *
        Fq FA FB hc x ψ L y ∂(blockMeasure 0 FA FB) =
      fiberInt (FA.parts ∪ FB.parts) (tOf s) ψ (embedC _ hc Fin.elim0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j₁, hj₁, hnorm⟩ := exists_normBlock FA FB hc hAB
  let κ := (Fintype.equivFin {P : Blocks FA FB // P ≠ blk FA FB hc j₁}).symm
  have h₀ : (if normBlock 0 FA FB = some (blk FA FB hc j₁) then Measure.dirac (0 : ℝ)
      else volume) = Measure.dirac 0 := by rw [hnorm, ite_eq_left rfl]
  have h₁ : ∀ P, P ≠ blk FA FB hc j₁ →
      (if normBlock 0 FA FB = some P then Measure.dirac (0 : ℝ) else volume) = volume :=
    fun P hP => by rw [hnorm, ite_eq_right fun h => hP (Option.some_injective _ h).symm]
  unfold blockMeasure
  rw [integral_pi_eq (blk FA FB hc j₁) κ _ h₀ h₁]
  -- the phase only sees the blocks other than the normalising one
  have hph : ∀ y' : Fin (Fintype.card {P : Blocks FA FB // P ≠ blk FA FB hc j₁}) → ℝ,
      ∑ P, ((extK (blk FA FB hc j₁) κ 0 y' P : ℝ) : ℂ) * (s P : ℂ) =
      ∑ j, (y' j : ℂ) * (s (κ j) : ℂ) := by
    intro y'
    rw [sum_split (blk FA FB hc j₁) κ, extK_self]
    simp only [extK_κ, Complex.ofReal_zero, zero_mul, zero_add]
  simp only [hph, Fq_extK hAB hj₁ κ hψ L x]
  have hD := isTest_Dp hAB κ hψ L
  refine (fourier_inversion_pi hD.1 hD.2 (fun j => s (κ j))).trans ?_
  -- `D'(s|_{K'})` is the fibre integral, since the block sum of `P₁` is forced to be `s_{P₁}`
  have hext : extK (blk FA FB hc j₁) κ (-L - ∑ j, s (κ j)) (fun j => s (κ j)) = s := by
    funext P
    by_cases hP : P = blk FA FB hc j₁
    · subst hP
      rw [extK_self]
      have := sum_split (blk FA FB hc j₁) κ s
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, (κ j).1 = P := ⟨κ.symm ⟨P, hP⟩, by simp⟩
      subst hj
      rw [extK_κ]
  simp only [Dp, Ψ, hext, fiberInt]

end TwistedCorrelations.Proof.P63
