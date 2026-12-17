/-
  Section 6 of the paper: (19nov.1), `C_F^{(q)}(f,T) = C_ν^{(q)}(f_F,T)`, in the form (30mar.3).

  The proof follows the paper (proof of Proposition 6.1).  With `c_j = |F_j|/n - 1/ν` and
  `φ_F' = φ_F(· + L c)` (`CFproof.phiF`):
  1. `fOf_pushF`: `f` of `φ_F` is `f ∘ ι_F`.  This is the change of variables of
     `P63.FourierZero.intDelta_eq` (for the partition `F` together with the empty partition of
     `∅`): `{Σ w = 0}` is parametrised by the block sums and the free coordinates.
  2. `fOf_translate`: translating by `L c` (with `Σ c = 0`) multiplies `f` by `e(L x·c)`.
  3. `corrTerm_blocks`: the summands of `C_F` and of `C_ν(f_F)` agree (`hOf_gF`, and the twists
     combine since `2π · (log T/2π) · L = log q`); `CF_eq_Cunr` reindexes the sum.
  4. `Cunr_eq_Cpsi` for `φ_F'`, whose shift is `φ_F^{(q)}` (`pushF_phiShift`).
-/
import LeanAI.TwistedCorrelations.Proof.Sec2.Unr
import LeanAI.TwistedCorrelations.Proof.Sec6.Weights
import LeanAI.TwistedCorrelations.Proof.Sec6.PushF
import LeanAI.TwistedCorrelations.Proof.P63.FourierPos
import LeanAI.TwistedCorrelations.Proof.P63.FourierZero

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace CFproof

open RS41.Pairs (blk idx mem_blk_iff)

variable {n : ℕ}

/-! ## 1. The blocks of `F` -/

lemma blk_eq_filter (F : Partn n) (j : Fin F.parts.card) :
    blk F j = Finset.univ.filter (fun ℓ => idx F ℓ = j) := by
  ext ℓ
  simp [mem_blk_iff]

@[to_additive]
lemma prod_blk {M : Type*} [CommMonoid M] (F : Partn n) (f : Fin n → M) :
    ∏ j, ∏ ℓ ∈ blk F j, f ℓ = ∏ ℓ, f ℓ := by
  simp_rw [blk_eq_filter]
  exact Finset.prod_fiberwise _ _ _

lemma sum_card_blk (F : Partn n) : ∑ j, ((blk F j).card : ℝ) = n := by
  have := sum_blk F (fun _ => (1 : ℝ))
  simpa using this

/-- `Σ_ℓ γ_{P(ℓ)} = Σ_j |F_j| γ_j`. -/
lemma sum_comp_idx (F : Partn n) (γ : Fin F.parts.card → ℂ) :
    ∑ ℓ, γ (idx F ℓ) = ∑ j, ((blk F j).card : ℂ) * γ j := by
  rw [← sum_blk F (fun ℓ => γ (idx F ℓ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [mem_blk_iff.1 hℓ], Finset.sum_const, nsmul_eq_mul]

/-- `Σ_j x_j Y_j(w) = Σ_ℓ x_{P(ℓ)} w_ℓ`. -/
lemma sum_mul_blk (F : Partn n) (x : Fin F.parts.card → ℂ) (w : Fin n → ℝ) :
    ∑ j, x j * ((∑ ℓ ∈ blk F j, w ℓ : ℝ) : ℂ) = ∑ ℓ, x (idx F ℓ) * (w ℓ : ℂ) := by
  rw [← sum_blk F (fun ℓ => x (idx F ℓ) * (w ℓ : ℂ))]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [mem_blk_iff.1 hℓ]

/-! ## 2. The integral over `Σ w = 0` in terms of the block sums

The change of variables of `P63.FourierZero` (for `F_𝒜 = F`, `F_ℬ` the empty partition of `∅`):
`{Σ w = 0}` is parametrised by the block sums of all blocks but the block of `0` and by the free
coordinates. -/

/-- The empty partition of `∅`. -/
def FB0 (n : ℕ) : Finpartition (∅ : Finset (Fin n)) := Finpartition.empty _

lemma FB0_parts (n : ℕ) : (FB0 n).parts = ∅ := rfl

lemma hc0 (n : ℕ) : ((Finset.univ ∪ (∅ : Finset (Fin n)))ᶜ).card = 0 := by simp

lemma hAB0 (n : ℕ) : Disjoint (Finset.univ : Finset (Fin n)) ∅ := Finset.disjoint_empty_right _

lemma union_FB0 (F : Partn n) : F.parts ∪ (FB0 n).parts = F.parts := by
  rw [FB0_parts, Finset.union_empty]

lemma embedC0 (n : ℕ) : embedC _ (hc0 n) (Fin.elim0 : Fin 0 → ℝ) = 0 := by
  funext ℓ
  simp [embedC]

lemma not_isFree_zero {m : ℕ} (F : Partn (m + 1)) :
    ¬ IsFree (F.parts ∪ (FB0 (m + 1)).parts) 0 := by
  rintro ⟨P, -, -, ℓ', -, h⟩
  exact Fin.not_lt_zero ℓ' h

/-- The block sums of `fiberPt`, for blocks numbered by `σ`. -/
lemma sum_fiberPt {ν : ℕ} (F : Partn n) (σ : F.parts ≃ Fin ν) (ξ : Fin ν → ℝ)
    (v : {ℓ // IsFree F.parts ℓ} → ℝ) (j : Fin ν) :
    ∑ ℓ ∈ (σ.symm j).1,
      fiberPt F.parts (fun P => if h : P ∈ F.parts then ξ (σ ⟨P, h⟩) else 0) 0 v ℓ = ξ j := by
  have := RS41.Pairs.bsum_fiberPt F (fun P => if h : P ∈ F.parts then ξ (σ ⟨P, h⟩) else 0) 0 v
    (σ.symm j).2
  rw [RS41.bsum] at this
  rw [this, dite_eq_left (σ.symm j).2]
  simp

section Change

variable {m k : ℕ} (F : Partn (m + 1)) (σ : F.parts ≃ Fin (k + 1))

local notation "B₀" => P63.FourierZero.blk F (FB0 (m + 1)) (hc0 (m + 1)) 0

lemma blk0_eq : B₀ = Sum.inl ⟨F.part 0, F.part_mem.2 (Finset.mem_univ 0)⟩ := by
  rw [P63.FourierZero.blk, dite_eq_left (Finset.mem_univ _)]

/-- The number of the block containing `0`. -/
def j0 : Fin (k + 1) := σ ⟨F.part 0, F.part_mem.2 (Finset.mem_univ 0)⟩

lemma ne_blk0 (i : Fin k) :
    (Sum.inl (σ.symm ((j0 F σ).succAbove i)) : Blocks F (FB0 (m + 1))) ≠ B₀ := by
  rw [blk0_eq]
  intro h
  apply Fin.succAbove_ne (j0 F σ) i
  rw [← σ.apply_symm_apply ((j0 F σ).succAbove i), Sum.inl_injective h]
  rfl

/-- The blocks other than the block of `0`, numbered by `Fin k` through `σ` and `succAbove`. -/
def κfun (i : Fin k) : {P : Blocks F (FB0 (m + 1)) // P ≠ B₀} :=
  ⟨Sum.inl (σ.symm ((j0 F σ).succAbove i)), ne_blk0 F σ i⟩

lemma κfun_bijective : Function.Bijective (κfun F σ) := by
  constructor
  · intro i i' h
    simp only [κfun, Subtype.mk.injEq, Sum.inl.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Fin.succAbove_right_injective h
  · rintro ⟨P | P, hP⟩
    · have hne : σ P ≠ j0 F σ := by
        intro h
        apply hP
        rw [blk0_eq, σ.injective h]
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
      refine ⟨i, ?_⟩
      simp [κfun, hi]
    · exact (Finset.notMem_empty _ P.2).elim

def κ : Fin k ≃ {P : Blocks F (FB0 (m + 1)) // P ≠ B₀} :=
  Equiv.ofBijective _ (κfun_bijective F σ)

lemma extK_inl (a : ℝ) (s' : Fin k → ℝ) (Q : F.parts) :
    P63.FourierZero.extK B₀ (κ F σ) a s' (Sum.inl Q) =
      ((j0 F σ).insertNth a s' : Fin (k + 1) → ℝ) (σ Q) := by
  unfold P63.FourierZero.extK
  by_cases h : (Sum.inl Q : Blocks F (FB0 (m + 1))) = B₀
  · rw [dite_eq_left h]
    rw [blk0_eq, Sum.inl.injEq] at h
    rw [h]
    exact (Fin.insertNth_apply_same (α := fun _ => ℝ) (j0 F σ) a s').symm
  · rw [dite_eq_right h]
    have hi : κ F σ ((κ F σ).symm ⟨Sum.inl Q, h⟩) = ⟨Sum.inl Q, h⟩ :=
      (κ F σ).apply_symm_apply _
    have : (j0 F σ).succAbove ((κ F σ).symm ⟨Sum.inl Q, h⟩) = σ Q := by
      simp only [κ, Equiv.ofBijective_apply, κfun, Subtype.mk.injEq, Sum.inl.injEq] at hi
      exact σ.symm_apply_eq.1 hi
    rw [← this, Fin.insertNth_apply_succAbove]

lemma tOf_extK (a : ℝ) (s' : Fin k → ℝ) :
    P63.tOf (P63.FourierZero.extK B₀ (κ F σ) a s') =
      fun P => if h : P ∈ F.parts then ((j0 F σ).insertNth a s' : Fin (k + 1) → ℝ) (σ ⟨P, h⟩)
        else 0 := by
  funext P
  unfold P63.tOf
  by_cases h : P ∈ F.parts
  · rw [dite_eq_left h, dite_eq_left h, extK_inl]
  · have h' : P ∉ (FB0 (m + 1)).parts := by rw [FB0_parts]; exact Finset.notMem_empty _
    rw [dite_eq_right h, dite_eq_right h, dite_eq_right h']

/-- **The change of variables** `w ↦ (block sums, free coordinates)` on `{Σ w = 0}`. -/
theorem intDelta_blocks_succ {ψ : (Fin (m + 1) → ℝ) → ℂ} (hψ : IsTest ψ)
    {E : (Fin (k + 1) → ℝ) → ℂ} (hE : Continuous E) :
    intDelta (m + 1) 0 (fun w => ψ w * E (fun j => ∑ ℓ ∈ (σ.symm j).1, w ℓ)) =
      intDelta (k + 1) 0 (fun ξ =>
        fiberInt F.parts (fun P => if h : P ∈ F.parts then ξ (σ ⟨P, h⟩) else 0) ψ 0 * E ξ) := by
  rw [P63.FourierZero.intDelta_eq (hAB0 (m + 1)) (not_isFree_zero F) (κ F σ) 0]
  refine Eq.trans ?_ (P63.FourierZero.integral_cons_eq_insertNth (fun ξ : Fin (k + 1) → ℝ =>
    fiberInt F.parts (fun P => if h : P ∈ F.parts then ξ (σ ⟨P, h⟩) else 0) ψ 0 * E ξ)
      0 (j0 F σ)).symm
  have hY : Continuous fun w : Fin (m + 1) → ℝ => fun j => ∑ ℓ ∈ (σ.symm j).1, w ℓ :=
    continuous_pi fun j => continuous_finsetSum _ fun ℓ _ => continuous_apply ℓ
  have hΨ := (P63.FourierZero.contDiff_Ψ (κ F σ) 0).continuous
  have hint : Integrable (fun p : (Fin k → ℝ) × (P63.FourierZero.Fr F (FB0 (m + 1)) → ℝ) =>
      ψ (P63.FourierZero.Ψ (κ F σ) 0 p.1 p.2) *
        E (fun j => ∑ ℓ ∈ (σ.symm j).1, P63.FourierZero.Ψ (κ F σ) 0 p.1 p.2 ℓ))
      (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hψ.1.continuous.comp hΨ).mul (hE.comp (hY.comp hΨ))
    · exact (hψ.2.comp_isClosedEmbedding
        (P63.FourierZero.isClosedEmbedding_Ψ (hAB0 (m + 1)) (κ F σ) 0)).mul_right
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
  change fiberInt (F.parts ∪ (FB0 (m + 1)).parts)
      (P63.tOf (P63.FourierZero.extK B₀ (κ F σ) (-0 - ∑ j, s' j) s'))
      (fun w => ψ w * E (fun j => ∑ ℓ ∈ (σ.symm j).1, w ℓ))
      (embedC _ (hc0 (m + 1)) Fin.elim0) = _
  rw [tOf_extK, embedC0, union_FB0]
  simp only [fiberInt, sum_fiberPt]
  exact integral_mul_const _ _

end Change

/-- The change of variables, for any numbering `σ` of the blocks. -/
theorem intDelta_blocks {ν : ℕ} (hn : 0 < n) (F : Partn n) (σ : F.parts ≃ Fin ν)
    {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) {E : (Fin ν → ℝ) → ℂ} (hE : Continuous E) :
    intDelta n 0 (fun w => ψ w * E (fun j => ∑ ℓ ∈ (σ.symm j).1, w ℓ)) =
      intDelta ν 0 (fun ξ =>
        fiberInt F.parts (fun P => if h : P ∈ F.parts then ξ (σ ⟨P, h⟩) else 0) ψ 0 * E ξ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases ν with
  | zero =>
    obtain ⟨P, hP⟩ := Finset.card_pos.1 (card_parts_pos hn F)
    exact (σ ⟨P, hP⟩).elim0
  | succ k => exact intDelta_blocks_succ F σ hψ hE

lemma integralDeltaSum_eq_intDelta : ∀ (n : ℕ) (G : (Fin n → ℝ) → ℂ),
    integralDeltaSum n G = intDelta n 0 G
  | 0, _ => rfl
  | m + 1, G => by simp only [integralDeltaSum, intDelta, neg_zero, zero_sub]

/-- `f_F(x) = f(ι_F x)` (before the translation by `L c`). -/
theorem fOf_pushF (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (F : Partn n)
    (x : Fin F.parts.card → ℂ) :
    fOf (pushF F φ) x = fOf φ (fun ℓ => x (idx F ℓ)) := by
  have hE : Continuous fun ξ : Fin F.parts.card → ℝ =>
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, x j * (ξ j : ℂ))) := by
    fun_prop
  have h := intDelta_blocks hn F F.parts.equivFin hφ hE
  unfold fOf
  rw [integralDeltaSum_eq_intDelta, integralDeltaSum_eq_intDelta]
  refine h.symm.trans (congrArg (intDelta n 0) (funext fun w => ?_))
  dsimp only
  rw [← sum_mul_blk F x w]
  rfl

/-! ## 3. Translating `φ` along `{Σ ξ = 0}` -/

/-- `f` of a translate of `ψ` by a vector `a` with `Σ a = 0`. -/
theorem fOf_translate {ν : ℕ} (ψ : (Fin ν → ℝ) → ℂ) (a : Fin ν → ℝ) (ha : ∑ j, a j = 0)
    (x : Fin ν → ℂ) :
    fOf (fun ξ => ψ (fun j => ξ j + a j)) x =
      fOf ψ x * Complex.exp (2 * Real.pi * Complex.I * ∑ j, x j * (a j : ℂ)) := by
  have hexp : ∀ c : Fin ν → ℝ,
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, x j * (c j : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ j, x j * ((c j + a j : ℝ) : ℂ))) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ j, x j * (a j : ℂ)) := by
    intro c
    rw [← Complex.exp_add]
    congr 1
    push_cast
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  cases ν with
  | zero =>
    simp only [fOf, integralDeltaSum, Finset.univ_eq_empty, Finset.sum_empty, mul_zero,
      neg_zero, Complex.exp_zero, mul_one]
    congr 1
    funext j
    exact j.elim0
  | succ k =>
    have ha0 : a 0 = -∑ i : Fin k, a i.succ := by
      rw [Fin.sum_univ_succ] at ha
      linarith
    have hshift : ∀ u : Fin k → ℝ,
        (Fin.cons (-∑ i, (u + Fin.tail a) i) (u + Fin.tail a) : Fin (k + 1) → ℝ) =
          fun j => (Fin.cons (-∑ i, u i) u : Fin (k + 1) → ℝ) j + a j := by
      intro u
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib, Fin.tail, ha0]
        ring
      · simp only [Fin.cons_succ, Pi.add_apply, Fin.tail]
    simp only [fOf, integralDeltaSum]
    rw [← integral_mul_const]
    conv_rhs => rw [← integral_add_right_eq_self _ (Fin.tail a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [hshift u, hexp (Fin.cons (-∑ i, u i) u)]
    beta_reduce
    ring

/-! ## 4. `φ_F(· + L c)` and the summands -/

/-- `c_j = |F_j|/n - 1/ν`. -/
def cF (F : Partn n) (j : Fin F.parts.card) : ℝ :=
  ((blk F j).card : ℝ) / n - 1 / F.parts.card

/-- `φ_F(ξ + L c)`, the function that plays the role of `φ` for `f_F`. -/
def phiF (T q : ℝ) (φ : (Fin n → ℝ) → ℂ) (F : Partn n) : (Fin F.parts.card → ℝ) → ℂ :=
  fun ξ => pushF F φ (fun j => ξ j + L T q * cF F j)

lemma sum_cF (hn : 0 < n) (F : Partn n) : ∑ j, cF F j = 0 := by
  have hν : (F.parts.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_parts_pos hn F).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [cF, Finset.sum_sub_distrib, ← Finset.sum_div, sum_card_blk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma isTest_phiF {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (F : Partn n) (T q : ℝ) :
    IsTest (phiF T q φ F) := by
  have h := isTest_pushF hφ F
  exact ⟨h.1.comp (contDiff_id.add contDiff_const),
    h.2.comp_homeomorph (Homeomorph.addRight fun j => L T q * cF F j)⟩

/-- `φ_F(ξ + L c + (L/ν) 1) = φ_F^{(q)}(ξ)`. -/
lemma phiShift_phiF (F : Partn n) (φ : (Fin n → ℝ) → ℂ) (T q : ℝ) :
    phiShift T q (phiF T q φ F) = pushF F (phiShift T q φ) := by
  funext ξ
  rw [pushF_phiShift]
  simp only [phiShift, phiF, cF, blk]
  congr 1
  funext j
  ring

/-- **The summands agree**: `h`-factors, twist and `f`. -/
theorem corrTerm_blocks (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {T q : ℝ} (hT : 1 < T) (F : Partn n)
    (γ : Fin F.parts.card → ℂ) :
    corrTerm T q φ g (fun ℓ => γ (idx F ℓ)) = corrTerm T q (phiF T q φ F) (gF F g) γ := by
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have ha : ∑ j, L T q * cF F j = 0 := by rw [← Finset.mul_sum, sum_cF hn F, mul_zero]
  have hprod : ∏ j, hOf (gF F g j) (γ j / T) = ∏ ℓ, hOf (g ℓ) (γ (idx F ℓ) / T) := by
    rw [← prod_blk F (fun ℓ => hOf (g ℓ) (γ (idx F ℓ) / T))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hOf_gF hg F j]
    exact Finset.prod_congr rfl fun ℓ hℓ => by rw [mem_blk_iff.1 hℓ]
  have hkey : (2 * Real.pi : ℂ) * ((Real.log T / (2 * Real.pi) : ℝ) : ℂ) * ((L T q : ℝ) : ℂ) =
      (Real.log q : ℂ) := by
    have : 2 * Real.pi * (Real.log T / (2 * Real.pi)) * L T q = Real.log q := by
      unfold L
      field_simp
    exact_mod_cast this
  set B := ∑ j, ((blk F j).card : ℂ) * γ j with hB
  set S := ∑ j, γ j with hS
  have hlin : ∑ j, ((Real.log T / (2 * Real.pi) : ℝ) : ℂ) * γ j * ((L T q * cF F j : ℝ) : ℂ) =
      ((Real.log T / (2 * Real.pi) : ℝ) : ℂ) * (L T q : ℂ) *
        (B / n - S / (F.parts.card : ℂ)) := by
    simp only [cF]
    push_cast
    rw [hB, hS, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hexp : Complex.exp (Real.log q * (Complex.I * (∑ ℓ, γ (idx F ℓ)) / n)) =
      Complex.exp (Real.log q * (Complex.I * S / (F.parts.card : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ j, ((Real.log T / (2 * Real.pi) : ℝ) : ℂ) *
          γ j * ((L T q * cF F j : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, sum_comp_idx F γ, ← hB, hlin]
    congr 1
    linear_combination (-(Complex.I * (B / n - S / (F.parts.card : ℂ)))) * hkey
  unfold corrTerm phiF
  rw [fOf_translate _ _ ha, fOf_pushF hn hφ F, hprod, hexp]
  ring

/-! ## 5. Reindexing the sum over the zeros -/

/-- `(F.parts → Z) ≃ (Fin ν → Z)` through the numbering of the blocks. -/
def zEquiv (F : Partn n) : (Fin F.parts.card → ZeroIndex) ≃ (F.parts → ZeroIndex) where
  toFun z P := z (F.parts.equivFin P)
  invFun z j := z (F.parts.equivFin.symm j)
  left_inv z := funext fun j => by simp
  right_inv z := funext fun P => by simp

/-- `C_F^{(q)}(f,T) = C_ν^{(q)}(f_F,T)`, with `f_F` given by `φ_F(· + L c)` and the merged
weights. -/
theorem CF_eq_Cunr (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {T q : ℝ} (hT : 1 < T) (F : Partn n) :
    CF T q φ g F = Cunr T q (phiF T q φ F) (gF F g) := by
  unfold CF Cunr
  rw [← (zEquiv F).tsum_eq]
  exact tsum_congr fun z => corrTerm_blocks hn hφ hg hT F (fun j => (z j).γ)

end CFproof

/-- **(19nov.1)**: `C_F^{(q)}(f,T) = C_ν^{(q)}(f_F,T)`, written in the form (30mar.3): the
function is `φ_F^{(q)}` and the weights are the products `∏_{ℓ ∈ F_j} h_ℓ`. -/
theorem CF_eq_Cpsi {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {T q : ℝ} (hT : 1 < T) (hq : 0 < q) (F : Partn n) :
    CF T q φ g F = Cpsi T q (pushF F (phiShift T q φ)) (gF F g) := by
  rw [CFproof.CF_eq_Cunr hn hφ hg hT F, ← CFproof.phiShift_phiF F φ T q]
  exact Cunr_eq_Cpsi (card_parts_pos hn F) (CFproof.isTest_phiF hφ F T q) (areWeights_gF hg F)
    hT hq

end TwistedCorrelations.Proof
