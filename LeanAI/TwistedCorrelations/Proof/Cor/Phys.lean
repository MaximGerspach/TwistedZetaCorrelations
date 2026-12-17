/-
  Corollaries 1.3, 1.4: back to `x`-space for the standard blocks.  With `𝒜` the first `n - c`
  coordinates, `F_𝒜` the standard blocks of `ns`, `ℬ = ∅` and block sums all equal to `τ`
  (`Σ_P s_P = r τ = -L`), Fourier inversion in the block variables (`P63.blockFourier_pos`,
  `P63.blockFourier_zero`) turns `f_χ(x)` for `χ = chiS …` into the integral over the block
  variables `y` of `e(⟨y, s⟩) ∫_{Σ w = -L} ψ(w) e(-⟨z(y,x), w⟩) dw`, which is integrable
  (`P63.integrable_Fq_pos`, `P63.integrable_Fq_zero`).  The block variables are numbered by
  `Fin ns.length` (block `i` of `F_𝒜` is `stdBlock ns i`), `zPoint` becomes `compPoint` and
  `blockMeasure` becomes `compMeasure` (for `c = 0` the normalising block is the one containing
  the smallest coordinate `0`, i.e. block `0`).
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Defs
import LeanAI.TwistedCorrelations.Proof.Cor.Sym

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor.PhysAux

variable {n c : ℕ}

lemma mem_stdBlock {ns : Composition (n - c)} {i : Fin ns.length} {l : Fin n} :
    l ∈ stdBlock ns i ↔ ∃ h : (l : ℕ) < n - c, ns.index ⟨l, h⟩ = i := by
  simp [stdBlock]

lemma mem_stdBlock_index (ns : Composition (n - c)) {l : Fin n} (h : (l : ℕ) < n - c) :
    l ∈ stdBlock ns (ns.index ⟨l, h⟩) :=
  mem_stdBlock.2 ⟨h, rfl⟩

lemma stdBlock_nonempty (ns : Composition (n - c)) (i : Fin ns.length) :
    (stdBlock ns i).Nonempty := by
  rw [← Finset.card_pos, SymAux.card_stdBlock]
  exact ns.one_le_blocksFun i

lemma stdBlock_disjoint (ns : Composition (n - c)) {i j : Fin ns.length} (hij : i ≠ j) :
    Disjoint (stdBlock ns i) (stdBlock ns j) := by
  rw [Finset.disjoint_left]
  intro l hi hj
  obtain ⟨h, rfl⟩ := mem_stdBlock.1 hi
  obtain ⟨h', hj⟩ := mem_stdBlock.1 hj
  exact hij hj

lemma stdBlock_injective (ns : Composition (n - c)) :
    Function.Injective (stdBlock (n := n) (c := c) ns) := by
  intro i j hij
  by_contra hne
  obtain ⟨l, hl⟩ := stdBlock_nonempty ns i
  exact Finset.disjoint_left.1 (stdBlock_disjoint ns hne) hl (hij ▸ hl)

lemma mem_compl_stdC {l : Fin n} : l ∈ (stdC n c)ᶜ ↔ (l : ℕ) < n - c := by
  simp [stdC]
  omega

lemma mem_image_stdBlock (ns : Composition (n - c)) (i : Fin ns.length) :
    stdBlock ns i ∈ Finset.univ.image (stdBlock ns) :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- The standard blocks, as a partition of the first `n - c` coordinates. -/
def FA (ns : Composition (n - c)) : Finpartition (stdC n c)ᶜ where
  parts := Finset.univ.image (stdBlock ns)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    rintro _ hP _ hQ hPQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    exact stdBlock_disjoint ns fun h => hPQ (h ▸ rfl)
  sup_parts := by
    ext l
    rw [Finset.sup_image, Finset.mem_sup, mem_compl_stdC]
    constructor
    · rintro ⟨i, -, hi⟩
      exact (mem_stdBlock.1 hi).1
    · intro h
      exact ⟨_, Finset.mem_univ _, mem_stdBlock_index ns h⟩
  bot_notMem := by
    intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    exact (stdBlock_nonempty ns i).ne_empty hi

/-- The unique partition of `∅`. -/
def FB : Finpartition (∅ : Finset (Fin n)) := Finpartition.empty _

lemma FA_parts (ns : Composition (n - c)) : (FA ns).parts = Finset.univ.image (stdBlock ns) := rfl

lemma FB_parts : (FB (n := n)).parts = ∅ := rfl

/-- Block `i` of the standard tuple. -/
def eFun (ns : Composition (n - c)) (i : Fin ns.length) : Blocks (FA ns) (FB (n := n)) :=
  Sum.inl ⟨stdBlock ns i, mem_image_stdBlock ns i⟩

lemma eFun_bijective (ns : Composition (n - c)) : Function.Bijective (eFun ns) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · simp only [eFun, Sum.inl.injEq] at hij
    exact stdBlock_injective ns (congrArg Subtype.val hij)
  · rintro (⟨P, hP⟩ | ⟨P, hP⟩)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hP
      exact ⟨i, rfl⟩
    · exact absurd hP (by rw [FB_parts]; exact Finset.notMem_empty _)

def eB (ns : Composition (n - c)) : Fin ns.length ≃ Blocks (FA ns) (FB (n := n)) :=
  Equiv.ofBijective _ (eFun_bijective ns)

lemma eB_apply (ns : Composition (n - c)) (i : Fin ns.length) :
    eB ns i = Sum.inl ⟨stdBlock ns i, mem_image_stdBlock ns i⟩ := rfl

lemma compl_union_empty : ((stdC n c)ᶜ ∪ (∅ : Finset (Fin n)))ᶜ = stdC n c := by
  simp

lemma card_C (hc : (stdC n c).card = c) : (((stdC n c)ᶜ ∪ (∅ : Finset (Fin n)))ᶜ).card = c := by
  rw [compl_union_empty]; exact hc

lemma orderEmbOfFin_stdC {C : Finset (Fin n)} (hC : C = stdC n c) (hc : C.card = c)
    (j : Fin c) : ((C.orderEmbOfFin hc j : Fin n) : ℕ) = n - c + j := by
  subst hC
  have hcn : c ≤ n := by
    have := Finset.card_le_univ (stdC n c)
    rw [hc, Fintype.card_fin] at this
    exact this
  let f : Fin c → Fin n := fun j => ⟨n - c + j, by omega⟩
  have hf : f = (stdC n c).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun j => by simp [stdC, f]; omega)
      (fun a b hab => by simp only [f, Fin.mk_lt_mk]; exact Nat.add_lt_add_left hab _)
  rw [← hf]

lemma zPoint_std (ns : Composition (n - c))
    (hc : (((stdC n c)ᶜ ∪ (∅ : Finset (Fin n)))ᶜ).card = c)
    (y : Blocks (FA ns) (FB (n := n)) → ℝ) (x : Fin c → ℝ) :
    zPoint (FA ns) FB hc y x = compPoint ns (fun i => y (eB ns i)) x := by
  funext l
  unfold zPoint compPoint
  by_cases hl : (l : ℕ) < n - c
  · have hA : l ∈ (stdC n c)ᶜ := mem_compl_stdC.2 hl
    rw [dite_eq_left hA, dite_eq_left hl]
    show _ = y (eB ns _)
    rw [eB_apply]
    congr 3
    exact (FA ns).part_eq_of_mem (mem_image_stdBlock ns _) (mem_stdBlock_index ns hl)
  · have hA : l ∉ (stdC n c)ᶜ := fun h => hl (mem_compl_stdC.1 h)
    rw [dite_eq_right hA, dite_eq_right (Finset.notMem_empty l), dite_eq_right hl]
    congr 1
    rw [OrderIso.symm_apply_eq]
    apply Subtype.ext
    apply Fin.ext
    rw [Finset.coe_orderIsoOfFin_apply, orderEmbOfFin_stdC compl_union_empty]
    simp only
    omega

lemma index_zero (ns : Composition (n - c)) (h : 0 < n - c) (h' : 0 < ns.length) :
    ns.index ⟨0, h⟩ = ⟨0, h'⟩ := by
  have := ns.index_embedding ⟨0, h'⟩ ⟨0, ns.one_le_blocksFun _⟩
  rw [← this]
  congr 1

/-- The factors of `blockMeasure c (FA ns) FB`. -/
def μB (c : ℕ) (ns : Composition (n - c)) (P : Blocks (FA ns) (FB (n := n))) : Measure ℝ :=
  if normBlock c (FA ns) FB = some P then Measure.dirac 0 else volume

instance (ns : Composition (n - c)) (P : Blocks (FA ns) (FB (n := n))) :
    SigmaFinite (μB c ns P) := by
  unfold μB
  split_ifs <;> infer_instance

lemma blockMeasure_eq (ns : Composition (n - c)) :
    blockMeasure c (FA ns) (FB (n := n)) = Measure.pi (μB c ns) := rfl

lemma normBlock_zero (hn : 0 < n) (ns : Composition (n - 0)) (hpos : 0 < ns.length) :
    normBlock 0 (FA ns) (FB (n := n)) = some (eB ns ⟨0, hpos⟩) := by
  have h0 : (⟨0, hn⟩ : Fin n) ∈ (stdC n 0)ᶜ := mem_compl_stdC.2 (by simpa using hn)
  have hA : ((stdC n 0)ᶜ).Nonempty := ⟨_, h0⟩
  have hmin : ((stdC n 0)ᶜ).min' hA = ⟨0, hn⟩ :=
    le_antisymm (Finset.min'_le _ _ h0) (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
  simp only [normBlock, ne_eq, not_true_eq_false, ite_false]
  rw [dite_eq_left hA, eB_apply]
  congr 3
  rw [hmin]
  refine (FA ns).part_eq_of_mem (mem_image_stdBlock ns _) (mem_stdBlock.2 ⟨by simpa using hn, ?_⟩)
  exact index_zero ns _ hpos

lemma μB_eB (hn : 0 < n) (ns : Composition (n - c)) (i : Fin ns.length) :
    μB c ns (eB ns i) = if c = 0 ∧ (i : ℕ) = 0 then Measure.dirac 0 else volume := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hpos : 0 < ns.length := ns.length_pos_iff.2 (by simpa using hn)
    unfold μB
    rw [normBlock_zero hn ns hpos]
    simp only [Option.some.injEq, (eB ns).injective.eq_iff, true_and]
    congr 1
    exact propext ⟨fun h => h ▸ rfl, fun h => Fin.ext h.symm⟩
  · have : normBlock c (FA ns) (FB (n := n)) = none := by simp [normBlock, hc.ne']
    simp [μB, this, hc.ne']

lemma compMeasure_eq (hn : 0 < n) (ns : Composition (n - c)) :
    compMeasure c ns.length = Measure.pi fun i => μB c ns (eB ns i) := by
  unfold compMeasure
  congr 1
  funext i
  rw [μB_eB hn]

/-- The relabelling `Fin ns.length → Blocks`. -/
def Φ (ns : Composition (n - c)) :
    (Fin ns.length → ℝ) ≃ᵐ (Blocks (FA ns) (FB (n := n)) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (eB ns)

lemma Φ_eB (ns : Composition (n - c)) (y : Fin ns.length → ℝ) (i : Fin ns.length) :
    Φ ns y (eB ns i) = y i :=
  Equiv.piCongrLeft_apply_apply (fun _ => ℝ) (eB ns) y i

lemma measurePreserving_Φ (hn : 0 < n) (ns : Composition (n - c)) :
    MeasurePreserving (Φ ns) (compMeasure c ns.length) (blockMeasure c (FA ns) (FB (n := n))) := by
  rw [compMeasure_eq hn, blockMeasure_eq]
  exact measurePreserving_piCongrLeft (μB c ns) (eB ns)

lemma zPoint_Φ (ns : Composition (n - c))
    (hc : (((stdC n c)ᶜ ∪ (∅ : Finset (Fin n)))ᶜ).card = c) (y : Fin ns.length → ℝ)
    (x : Fin c → ℝ) : zPoint (FA ns) FB hc (Φ ns y) x = compPoint ns y x := by
  rw [zPoint_std]
  congr 1
  funext i
  exact Φ_eB ns y i

lemma sum_Φ (ns : Composition (n - c)) (y : Fin ns.length → ℝ) (τ : ℝ) :
    ∑ P, ((Φ ns y P : ℝ) : ℂ) * ((τ : ℝ) : ℂ) = (((τ * ∑ i, y i : ℝ)) : ℂ) := by
  rw [← (eB ns).sum_comp]
  simp only [Φ_eB]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma card_blocks (ns : Composition (n - c)) :
    Fintype.card (Blocks (FA ns) (FB (n := n))) = ns.length := by
  rw [← Fintype.card_congr (eB ns), Fintype.card_fin]

lemma tOf_const (ns : Composition (n - c)) (τ : ℝ) :
    P63.tOf (FA := FA ns) (FB := FB (n := n)) (fun _ => τ) =
      tConst (Finset.univ.image (stdBlock ns)) τ := by
  funext P
  by_cases h : P ∈ Finset.univ.image (stdBlock ns) <;>
    simp [P63.tOf, tConst, FA_parts, FB_parts, h]

lemma parts_union (ns : Composition (n - c)) :
    (FA ns).parts ∪ (FB (n := n)).parts = Finset.univ.image (stdBlock ns) := by
  rw [FA_parts, FB_parts, Finset.union_empty]

lemma embedC_congr {C C' : Finset (Fin n)} (h : C = C') (hc : C.card = c) (hc' : C'.card = c) :
    embedC C hc = embedC C' hc' := by
  subst h
  rfl

lemma chiS_eq {ψ : (Fin n → ℝ) → ℂ} (ns : Composition (n - c)) (hc : (stdC n c).card = c)
    (τ : ℝ) (v : Fin c → ℝ) :
    chiS (Finset.univ.image (stdBlock ns)) (tConst (Finset.univ.image (stdBlock ns)) τ) ψ
      (stdC n c) hc v =
    fiberInt ((FA ns).parts ∪ (FB (n := n)).parts) (P63.tOf (FA := FA ns) (FB := FB) fun _ => τ)
      ψ (embedC _ (card_C hc) v) := by
  rw [parts_union, tOf_const, embedC_congr compl_union_empty (card_C hc) hc]
  rfl

end TwistedCorrelations.Proof.Cor.PhysAux

namespace TwistedCorrelations.Proof.Cor

open PhysAux

/-- The function `chiS` of the standard blocks is a test function on `ℝᶜ`. -/
theorem isTest_chiS_std {n : ℕ} {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) {c : ℕ}
    (ns : Composition (n - c)) (hc : (stdC n c).card = c) (τ : ℝ) :
    IsTest (chiS (Finset.univ.image (stdBlock ns)) (tConst (Finset.univ.image (stdBlock ns)) τ) ψ
      (stdC n c) hc) := by
  have h := P52.isTest_fiberInt (Finset.disjoint_empty_right _) (FA ns) (FB (n := n))
    (P63.tOf (FA := FA ns) (FB := FB) fun _ => τ) hψ (card_C hc)
  have he : chiS (Finset.univ.image (stdBlock ns)) (tConst (Finset.univ.image (stdBlock ns)) τ) ψ
      (stdC n c) hc = fun v => fiberInt ((FA ns).parts ∪ (FB (n := n)).parts)
        (P63.tOf (FA := FA ns) (FB := FB) fun _ => τ) ψ (embedC _ (card_C hc) v) :=
    funext fun v => chiS_eq ns hc τ v
  rw [he]
  exact h

/-- The integrand over the block variables in `Jgen`. -/
theorem integrable_std {n : ℕ} (hn : 0 < n) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) {c : ℕ}
    (ns : Composition (n - c)) (hc : (stdC n c).card = c) (τ L : ℝ) (x : Fin c → ℝ) :
    Integrable (fun y : Fin ns.length → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((τ * ∑ i, y i : ℝ) : ℂ)) *
        intDelta n L (fun w => ψ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint ns y x l : ℂ) * (w l : ℂ))))) (compMeasure c ns.length) := by
  have hc' := card_C hc
  have hint : Integrable (P63.Fq (FA ns) (FB (n := n)) hc' x ψ L)
      (blockMeasure c (FA ns) (FB (n := n))) := by
    rcases Nat.eq_zero_or_pos c with h0 | hc1
    · subst h0
      exact P63.integrable_Fq_zero hn (Finset.disjoint_empty_right _) _ _ hc' x hψ L
    · exact P63.integrable_Fq_pos hn (Finset.disjoint_empty_right _) _ _ hc' hc1 x hψ L
  have h2 := ((measurePreserving_Φ hn ns).integrable_comp_emb
    (Φ ns).measurableEmbedding).2 hint
  have h3 : (P63.Fq (FA ns) (FB (n := n)) hc' x ψ L ∘ Φ ns) = fun y =>
      intDelta n L (fun w => ψ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint ns y x l : ℂ) * (w l : ℂ)))) := by
    funext y
    simp only [Function.comp_apply, P63.Fq, zPoint_Φ]
  rw [h3] at h2
  refine h2.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact (by fun_prop : Continuous fun y : Fin ns.length → ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((τ * ∑ i, y i : ℝ) : ℂ))).aestronglyMeasurable
  · rw [Complex.norm_exp]
    simp

/-- Fourier inversion in the block variables, pointwise in `x`. -/
theorem fOf_chiS_std {n : ℕ} (hn : 0 < n) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) {c : ℕ}
    (ns : Composition (n - c)) (hc : (stdC n c).card = c) (τ L : ℝ)
    (hτ : (ns.length : ℝ) * τ = -L) (x : Fin c → ℝ) :
    fOf (chiS (Finset.univ.image (stdBlock ns)) (tConst (Finset.univ.image (stdBlock ns)) τ) ψ
        (stdC n c) hc) (fun i => (x i : ℂ)) =
      ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((τ * ∑ i, y i : ℝ) : ℂ)) *
        intDelta n L (fun w => ψ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint ns y x l : ℂ) * (w l : ℂ)))) ∂(compMeasure c ns.length) := by
  have hc' := card_C hc
  have hs : ∑ P : Blocks (FA ns) (FB (n := n)), (fun _ => τ) P = -L := by
    rw [Finset.sum_const, Finset.card_univ, card_blocks, nsmul_eq_mul]
    exact hτ
  have htr : ∫ y, Complex.exp (2 * Real.pi * Complex.I *
        ∑ P, (y P : ℂ) * (((fun _ => τ) P : ℝ) : ℂ)) *
        P63.Fq (FA ns) (FB (n := n)) hc' x ψ L y ∂(blockMeasure c (FA ns) (FB (n := n))) =
      ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((τ * ∑ i, y i : ℝ) : ℂ)) *
        intDelta n L (fun w => ψ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint ns y x l : ℂ) * (w l : ℂ)))) ∂(compMeasure c ns.length) := by
    rw [← (measurePreserving_Φ hn ns).integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [sum_Φ, P63.Fq, zPoint_Φ]
  rw [← htr]
  rcases Nat.eq_zero_or_pos c with h0 | hc1
  · subst h0
    rw [P63.blockFourier_zero hn (Finset.disjoint_empty_right _) _ _ hc' x hψ L _ hs]
    simp only [fOf, integralDeltaSum, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      neg_zero, Complex.exp_zero, mul_one]
    exact chiS_eq ns hc τ _
  · rw [P63.blockFourier_pos hn (Finset.disjoint_empty_right _) _ _ hc' hc1 x hψ L _ hs]
    unfold fOf
    congr 1
    funext v
    rw [chiS_eq ns hc τ v]

theorem phi_std {n : ℕ} (hn : 0 < n) {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) {c : ℕ}
    (ns : Composition (n - c)) (hc : (stdC n c).card = c) (τ L : ℝ)
    (hτ : (ns.length : ℝ) * τ = -L) :
    Phi c (chiS (Finset.univ.image (stdBlock ns)) (tConst (Finset.univ.image (stdBlock ns)) τ) ψ
      (stdC n c) hc) = Jgen c ns τ L ψ := by
  unfold Phi Jgen
  congr 1
  funext x
  rw [fOf_chiS_std hn hψ ns hc τ L hτ x]

end TwistedCorrelations.Proof.Cor
