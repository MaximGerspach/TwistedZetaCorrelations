/-
  [RS1, Lemmas 4.2 and 4.3]: the term of a permutation `σ` on the right side is an integral
  over `U_{orb σ}`, with the density `∏_{cycles Q} max(0, 1 - V_Q)`.

  Proof: the linear change of variables `η ↦ (z, h)`, `z = (D_σ η)` on the free coordinates
  and `h = η` on the smallest element `m` of each cycle, preserves Lebesgue measure (its matrix
  is triangular with respect to the position on the cycle, with diagonal entries `±1`).
  Since `D_σ η ∈ U_{orb σ}`, `D_σ η = embG z`, and `η(σ^d m) = h_m + ζ_m - Σ_{i ≤ d} ζ(σ^i m)`
  with `ζ = embG z`.  So `η ∈ [-1/2, 1/2]^c` says that each `h_m` lies in an intersection of
  intervals of length `1`, whose length is `max(0, 1 - V)`.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Defs

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

/-! The helper lemmas live in the namespace `Cycles`, to keep them apart from those of the
other files of the proof. -/

namespace Cycles

/-! ## Points of `U_G` -/

/-- A point of `U_G` is `embG G` of its free coordinates. -/
theorem embG_restrict (G : Partn c) (u : Fin c → ℝ) (hu : ∀ Q ∈ G.parts, bsum Q u = 0) :
    embG G (fun ℓ : Free G => u ℓ) = u := by
  funext ℓ
  have hℓP : G.part ℓ ∈ G.parts := G.part_mem.2 (Finset.mem_univ ℓ)
  have hℓℓ : ℓ ∈ G.part ℓ := G.mem_part (Finset.mem_univ ℓ)
  unfold embG fiberPt
  by_cases hℓ : IsFree G.parts ℓ
  · rw [dite_eq_left hℓ]
  rw [dite_eq_right hℓ, ite_eq_left ⟨G.part ℓ, hℓP, hℓℓ⟩]
  have hfilt : G.parts.filter (ℓ ∈ ·) = {G.part ℓ} := by
    ext P
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hP, hℓP'⟩
      exact (G.part_eq_of_mem hP hℓP').symm
    · rintro rfl
      exact ⟨hℓP, hℓℓ⟩
  rw [hfilt, Finset.sum_singleton, Pi.zero_apply, zero_sub]
  have hsum := hu _ hℓP
  unfold bsum at hsum
  rw [← Finset.add_sum_erase _ _ hℓℓ] at hsum
  have hfree : ∑ v : Free G, (if (v : Fin c) ∈ G.part ℓ then u v else 0) =
      ∑ v ∈ (G.part ℓ).erase ℓ, u v := by
    rw [← Finset.sum_subtype (Finset.univ.filter (IsFree G.parts)) (by simp)
      (fun x => if x ∈ G.part ℓ then u x else 0), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hxQ⟩
      exact ⟨fun h => hℓ (h ▸ hx), hxQ⟩
    · rintro ⟨hne, hxQ⟩
      refine ⟨⟨G.part ℓ, hℓP, hxQ, ℓ, hℓℓ, lt_of_le_of_ne ?_ (Ne.symm hne)⟩, hxQ⟩
      by_contra hlt
      exact hℓ ⟨G.part ℓ, hℓP, hℓℓ, x, hxQ, lt_of_not_ge hlt⟩
  rw [hfree]
  linarith

/-! ## The cycles of `σ` as the blocks of `orb σ` -/

section Orbits

variable (σ : Equiv.Perm (Fin c))

/-- The block of `orb σ` containing `a` is the cycle of `σ` through `a`. -/
theorem mem_part_orb {a b : Fin c} : b ∈ (orb σ).part a ↔ σ.SameCycle a b := by
  unfold orb
  classical exact Finpartition.mem_part_ofSetoid_iff_rel

theorem self_mem_part_orb (a : Fin c) : a ∈ (orb σ).part a :=
  (orb σ).mem_part (Finset.mem_univ a)

theorem part_orb_nonempty (a : Fin c) : ((orb σ).part a).Nonempty :=
  ⟨a, self_mem_part_orb σ a⟩

theorem part_orb_mem (a : Fin c) : (orb σ).part a ∈ (orb σ).parts :=
  (orb σ).part_mem.2 (Finset.mem_univ a)

theorem part_orb_eq {a b : Fin c} (h : σ.SameCycle a b) : (orb σ).part b = (orb σ).part a :=
  (orb σ).part_eq_of_mem (part_orb_mem σ a) ((mem_part_orb σ).2 h)

/-- The blocks of `orb σ` are stable under `σ⁻¹`. -/
theorem inv_mem_of_mem {Q : Finset (Fin c)} (hQ : Q ∈ (orb σ).parts) {a : Fin c} (ha : a ∈ Q) :
    σ⁻¹ a ∈ Q := by
  rw [← (orb σ).part_eq_of_mem hQ ha, mem_part_orb]
  exact Equiv.Perm.SameCycle.symm ⟨1, by simp⟩

/-- The blocks of `orb σ` are stable under `σ`. -/
theorem apply_mem_of_mem {Q : Finset (Fin c)} (hQ : Q ∈ (orb σ).parts) {a : Fin c}
    (ha : a ∈ Q) : σ a ∈ Q := by
  rw [← (orb σ).part_eq_of_mem hQ ha, mem_part_orb]
  exact ⟨1, by simp⟩

/-- The smallest element of the cycle of `σ` through `a`. -/
def mn (a : Fin c) : Fin c :=
  ((orb σ).part a).min' (part_orb_nonempty σ a)

theorem mn_le (a : Fin c) : mn σ a ≤ a :=
  Finset.min'_le _ _ (self_mem_part_orb σ a)

theorem sameCycle_mn (a : Fin c) : σ.SameCycle a (mn σ a) :=
  (mem_part_orb σ).1 (Finset.min'_mem _ _)

theorem mn_eq {a b : Fin c} (h : σ.SameCycle a b) : mn σ b = mn σ a := by
  unfold mn
  congr 1
  exact part_orb_eq σ h

theorem mn_mn (a : Fin c) : mn σ (mn σ a) = mn σ a :=
  mn_eq σ (sameCycle_mn σ a)

theorem part_mn (a : Fin c) : (orb σ).part (mn σ a) = (orb σ).part a :=
  part_orb_eq σ (sameCycle_mn σ a)

theorem isFree_iff (a : Fin c) : IsFree (orb σ).parts a ↔ mn σ a < a := by
  constructor
  · rintro ⟨P, hP, haP, b, hbP, hba⟩
    have hPa : (orb σ).part a = P := (orb σ).part_eq_of_mem hP haP
    have : mn σ a ≤ b := by
      unfold mn
      exact Finset.min'_le _ _ (hPa ▸ hbP)
    exact lt_of_le_of_lt this hba
  · intro h
    exact ⟨_, part_orb_mem σ a, self_mem_part_orb σ a, mn σ a, Finset.min'_mem _ _, h⟩

theorem not_isFree_iff (a : Fin c) : ¬ IsFree (orb σ).parts a ↔ mn σ a = a := by
  rw [isFree_iff]
  constructor
  · intro h
    exact le_antisymm (mn_le σ a) (not_lt.1 h)
  · intro h
    rw [h]
    exact lt_irrefl a

theorem not_isFree_mn (a : Fin c) : ¬ IsFree (orb σ).parts (mn σ a) :=
  (not_isFree_iff σ _).2 (mn_mn σ a)

/-- Every `a` is `σ^d (mn σ a)` for some `d` smaller than the length of its cycle. -/
theorem exists_pow_mn (a : Fin c) : ∃ d < ((orb σ).part a).card, (σ ^ d) (mn σ a) = a := by
  have h : σ.SameCycle (mn σ a) a := (sameCycle_mn σ a).symm
  by_cases hm : σ (mn σ a) = mn σ a
  · refine ⟨0, Finset.card_pos.2 (part_orb_nonempty σ a), ?_⟩
    simpa using h.eq_of_left hm
  · obtain ⟨d, hd, hda⟩ := h.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.2 hm)
    refine ⟨d, ?_, hda⟩
    convert hd using 2
    ext y
    rw [Equiv.Perm.mem_support_cycleOf_iff' hm, mem_part_orb]
    exact ⟨fun hy => h.trans hy, fun hy => (sameCycle_mn σ a).trans hy⟩

theorem exists_pow_mn' (a : Fin c) : ∃ d, (σ ^ d) (mn σ a) = a :=
  let ⟨d, _, h⟩ := exists_pow_mn σ a
  ⟨d, h⟩

/-- The position of `a` on its cycle, counted from `mn σ a`. -/
def depth (a : Fin c) : ℕ :=
  Nat.find (exists_pow_mn' σ a)

theorem pow_depth (a : Fin c) : (σ ^ depth σ a) (mn σ a) = a :=
  Nat.find_spec (exists_pow_mn' σ a)

theorem depth_le {a : Fin c} {d : ℕ} (h : (σ ^ d) (mn σ a) = a) : depth σ a ≤ d :=
  Nat.find_min' _ h

/-- On a free coordinate `a`, `σ⁻¹ a` comes earlier on the cycle. -/
theorem depth_inv_lt {a : Fin c} (ha : IsFree (orb σ).parts a) :
    depth σ (σ⁻¹ a) < depth σ a := by
  have h0 : depth σ a ≠ 0 := by
    intro h
    have h1 := pow_depth σ a
    rw [h, pow_zero, Equiv.Perm.one_apply] at h1
    exact ((isFree_iff σ a).1 ha).ne h1
  obtain ⟨d, hd⟩ : ∃ d, depth σ a = d + 1 := ⟨depth σ a - 1, by omega⟩
  have hm : mn σ (σ⁻¹ a) = mn σ a := mn_eq σ (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
  have h1 := pow_depth σ a
  rw [hd, pow_succ', Equiv.Perm.mul_apply] at h1
  have h2 : (σ ^ d) (mn σ (σ⁻¹ a)) = σ⁻¹ a := by
    rw [hm, Equiv.Perm.eq_inv_iff_eq]
    exact h1
  have := depth_le σ h2
  omega

end Orbits

/-! ## The walk along a cycle -/

section Walk

variable (σ : Equiv.Perm (Fin c))

/-- `pathSum` of `D_σ η` telescopes: `Σ_{i ≤ d} (D_σ η)(σ^i x) = (D_σ η)(x) + η(x) - η(σ^d x)`. -/
theorem pathSum_Dσ (η : Fin c → ℝ) (x : Fin c) (d : ℕ) :
    pathSum σ (Dσ σ η) x (d + 1) = Dσ σ η x + η x - η ((σ ^ d) x) := by
  induction d with
  | zero => simp [pathSum]
  | succ d ih =>
    simp only [pathSum] at ih ⊢
    rw [Finset.sum_range_succ, ih]
    simp only [Dσ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    ring

/-- `η(σ^d x) = η(x) + (D_σ η)(x) - Σ_{i ≤ d} (D_σ η)(σ^i x)`. -/
theorem apply_pow_eq (η : Fin c → ℝ) (x : Fin c) (d : ℕ) :
    η ((σ ^ d) x) = η x + Dσ σ η x - pathSum σ (Dσ σ η) x (d + 1) := by
  rw [pathSum_Dσ]
  ring

/-- `D_σ η ∈ U_{orb σ}`. -/
theorem bsum_Dσ (η : Fin c → ℝ) {Q : Finset (Fin c)} (hQ : Q ∈ (orb σ).parts) :
    bsum Q (Dσ σ η) = 0 := by
  unfold bsum Dσ
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Finset.sum_nbij' (fun a => σ⁻¹ a) (fun a => σ a) (fun a ha => inv_mem_of_mem σ hQ ha)
    (fun a ha => apply_mem_of_mem σ hQ ha) (fun a _ => by simp) (fun a _ => by simp)
    (fun a _ => rfl)

/-- `D_σ η = embG z` for its free coordinates `z`. -/
theorem embG_Dσ (η : Fin c → ℝ) :
    embG (orb σ) (fun ℓ : Free (orb σ) => Dσ σ η ℓ) = Dσ σ η :=
  embG_restrict _ _ fun _ hQ => bsum_Dσ σ η hQ

end Walk

/-! ## The change of variables `η ↦ (z, h)` preserves Lebesgue measure -/

section Change

variable (σ : Equiv.Perm (Fin c))

/-- The smallest elements of the cycles of `σ`. -/
abbrev Mn : Type := {ℓ : Fin c // ¬ IsFree (orb σ).parts ℓ}

/-- The change of variables `η ↦ (z, h)`: `z = D_σ η` on the free coordinates, and `h = η` on
the smallest elements of the cycles. -/
def cycCoord (η : Fin c → ℝ) : (Free (orb σ) → ℝ) × (Mn σ → ℝ) :=
  (fun ℓ => Dσ σ η ℓ, fun m => η m)

theorem embG_cycCoord (η : Fin c → ℝ) : embG (orb σ) (cycCoord σ η).1 = Dσ σ η :=
  embG_Dσ σ η

/-- The matrix of `cycCoord`, with the target identified with `Fin c → ℝ`. -/
def cycMat : Matrix (Fin c) (Fin c) ℝ :=
  Matrix.of fun i j => if IsFree (orb σ).parts i then
    (if j = σ⁻¹ i then 1 else 0) - (if j = i then 1 else 0) else (if j = i then 1 else 0)

theorem toLin'_cycMat (η : Fin c → ℝ) (i : Fin c) :
    Matrix.toLin' (cycMat σ) η i = if IsFree (orb σ).parts i then Dσ σ η i else η i := by
  rw [Matrix.toLin'_apply]
  by_cases h : IsFree (orb σ).parts i
  · simp [Matrix.mulVec, dotProduct, cycMat, h, sub_mul, Finset.sum_sub_distrib, Dσ]
  · simp [Matrix.mulVec, dotProduct, cycMat, h]

/-- `cycMat` is triangular with respect to the position on the cycle. -/
theorem cycMat_blockTriangular :
    (cycMat σ).BlockTriangular fun i => OrderDual.toDual (depth σ i) := by
  intro i j hij
  rw [OrderDual.toDual_lt_toDual] at hij
  have hji : j ≠ i := by
    rintro rfl
    exact lt_irrefl _ hij
  by_cases h1 : IsFree (orb σ).parts i
  · have : j ≠ σ⁻¹ i := by
      rintro rfl
      have := depth_inv_lt σ h1
      omega
    simp [cycMat, h1, show ¬j = σ.symm i from this, hji]
  · simp [cycMat, h1, hji]

theorem abs_cycMat_diag (i : Fin c) : |cycMat σ i i| = 1 := by
  by_cases h1 : IsFree (orb σ).parts i
  · have : i ≠ σ⁻¹ i := by
      intro h
      have := depth_inv_lt σ h1
      rw [← h] at this
      exact lt_irrefl _ this
    simp [cycMat, h1, show ¬i = σ.symm i from this]
  · simp [cycMat, h1]

theorem abs_det_cycMat : |(cycMat σ).det| = 1 := by
  rw [(cycMat_blockTriangular σ).det, Finset.abs_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  have hdiag : (cycMat σ).toSquareBlock (fun i => OrderDual.toDual (depth σ i)) k =
      Matrix.diagonal fun i => cycMat σ i.1 i.1 := by
    ext i j
    rw [Matrix.toSquareBlock_def, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp
    rw [Matrix.diagonal_apply_ne _ hij]
    have hd : depth σ i.1 = depth σ j.1 := by
      have := i.2.trans j.2.symm
      simpa using this
    have hij' : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
    by_cases h1 : IsFree (orb σ).parts i.1
    · have : j.1 ≠ σ⁻¹ i.1 := by
        intro h
        have := depth_inv_lt σ h1
        rw [← h] at this
        omega
      simp [cycMat, h1, show ¬j.1 = σ.symm i.1 from this, hij']
    · simp [cycMat, h1, hij']
  rw [hdiag, Matrix.det_diagonal, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => abs_cycMat_diag σ i.1

theorem measurePreserving_toLin'_cycMat : MeasurePreserving (Matrix.toLin' (cycMat σ)) := by
  have hdet : (cycMat σ).det ≠ 0 := by
    intro h
    have := abs_det_cycMat σ
    rw [h, abs_zero] at this
    exact zero_ne_one this
  refine ⟨(Matrix.toLin' (cycMat σ)).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_inv, abs_det_cycMat, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- The change of variables preserves Lebesgue measure. -/
theorem measurePreserving_cycCoord : MeasurePreserving (cycCoord σ) := by
  have h := (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin c => ℝ)
    (IsFree (orb σ).parts)).comp (measurePreserving_toLin'_cycMat σ)
  convert h using 1
  funext η
  refine Prod.ext (funext fun ℓ => ?_) (funext fun m => ?_)
  · show Dσ σ η ℓ = Matrix.toLin' (cycMat σ) η ℓ
    rw [toLin'_cycMat, ite_eq_left ℓ.2]
  · show η m = Matrix.toLin' (cycMat σ) η m
    rw [toLin'_cycMat, ite_eq_right m.2]

theorem continuous_cycCoord : Continuous (cycCoord σ) := by
  unfold cycCoord Dσ
  fun_prop

theorem cycCoord_injective : Function.Injective (cycCoord σ) := by
  intro η η' h
  have h1 : (fun ℓ : Free (orb σ) => Dσ σ η ℓ) = fun ℓ : Free (orb σ) => Dσ σ η' ℓ :=
    congrArg Prod.fst h
  have h2 : ∀ m : Mn σ, η m = η' m := fun m => congr_fun (congrArg Prod.snd h) m
  have hD : Dσ σ η = Dσ σ η' :=
    calc Dσ σ η = embG (orb σ) (fun ℓ : Free (orb σ) => Dσ σ η ℓ) := (embG_Dσ σ η).symm
      _ = embG (orb σ) (fun ℓ : Free (orb σ) => Dσ σ η' ℓ) := congrArg (embG (orb σ)) h1
      _ = Dσ σ η' := embG_Dσ σ η'
  funext ℓ
  obtain ⟨d, -, hd⟩ := exists_pow_mn σ ℓ
  rw [← hd, apply_pow_eq σ η, apply_pow_eq σ η', hD, h2 ⟨_, not_isFree_mn σ ℓ⟩]

theorem measurableEmbedding_cycCoord : MeasurableEmbedding (cycCoord σ) :=
  (continuous_cycCoord σ).measurableEmbedding (cycCoord_injective σ)

end Change

/-! ## The length of an intersection of unit intervals -/

theorem walkSet_eq (f : ℕ → ℝ) (K : ℕ) (c₀ : ℝ) :
    {x : ℝ | ∀ d ∈ Finset.range (K + 1), |x + c₀ - f (d + 1)| ≤ 1 / 2} =
      Set.Icc
        ((Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun i => f (i + 1)) - c₀ - 1 / 2)
        ((Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (fun i => f (i + 1)) - c₀ + 1 / 2)
        := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · intro H
    constructor
    · have : (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun i => f (i + 1)) ≤
          x + c₀ + 1 / 2 := by
        refine Finset.sup'_le _ _ fun d hd => ?_
        have := abs_le.1 (H d hd)
        linarith
      linarith
    · have : x + c₀ - 1 / 2 ≤
          (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (fun i => f (i + 1)) := by
        refine Finset.le_inf' _ _ fun d hd => ?_
        have := abs_le.1 (H d hd)
        linarith
      linarith
  · rintro ⟨h1, h2⟩ d hd
    have h3 : f (d + 1) ≤
        (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun i => f (i + 1)) :=
      Finset.le_sup' (fun i => f (i + 1)) hd
    have h4 : (Finset.range (K + 1)).inf' Finset.nonempty_range_add_one (fun i => f (i + 1)) ≤
        f (d + 1) :=
      Finset.inf'_le (fun i => f (i + 1)) hd
    rw [abs_le]
    constructor <;> linarith

/-- The set of `x` with `|x + c₀ - f j| ≤ 1/2` for `1 ≤ j ≤ K + 1` has length
`max(0, 1 - walkRange f K)`. -/
theorem volume_real_walkSet (f : ℕ → ℝ) (K : ℕ) (c₀ : ℝ) :
    volume.real {x : ℝ | ∀ d ∈ Finset.range (K + 1), |x + c₀ - f (d + 1)| ≤ 1 / 2} =
      max 0 (1 - walkRange f K) := by
  rw [walkSet_eq, Real.volume_real_Icc, max_comm]
  unfold walkRange
  congr 1
  ring

/-! ## The integral over the coordinates `h` -/

section Fiber

variable (σ : Equiv.Perm (Fin c))

/-- The allowed values of `h_m = η_m` at the smallest element `m` of a cycle, given the free
coordinates `z`: `|η(σ^d m)| ≤ 1/2` for all `d` smaller than the length of the cycle. -/
def cycSet (z : Free (orb σ) → ℝ) (m : Mn σ) : Set ℝ :=
  {x | ∀ d ∈ Finset.range (((orb σ).part m).card - 1 + 1),
    |x + embG (orb σ) z m - pathSum σ (embG (orb σ) z) m (d + 1)| ≤ 1 / 2}

theorem measurableSet_cycSet (z : Free (orb σ) → ℝ) (m : Mn σ) :
    MeasurableSet (cycSet σ z m) := by
  unfold cycSet
  rw [walkSet_eq]
  exact measurableSet_Icc

theorem volume_real_cycSet (z : Free (orb σ) → ℝ) (m : Mn σ) :
    volume.real (cycSet σ z m) = cycW σ ((orb σ).part m) (embG (orb σ) z) := by
  unfold cycSet
  rw [volume_real_walkSet]
  have hm : ((orb σ).part m).min' (part_orb_nonempty σ m) = m := (not_isFree_iff σ m).1 m.2
  simp only [cycW, part_orb_nonempty σ m, dite_true, hm]

/-- Products over the minima of the cycles are products over the cycles. -/
theorem prod_Mn (F : Finset (Fin c) → ℝ) :
    ∏ m : Mn σ, F ((orb σ).part m) = ∏ Q ∈ (orb σ).parts, F Q := by
  refine Finset.prod_bij' (fun m _ => (orb σ).part m)
    (fun Q hQ => ⟨Q.min' ((orb σ).nonempty_of_mem_parts hQ), ?_⟩)
    (fun m _ => part_orb_mem σ m) (fun _ _ => Finset.mem_univ _) (fun m _ => ?_)
    (fun Q hQ => ?_) (fun _ _ => rfl)
  · rw [not_isFree_iff]
    unfold mn
    congr 1
    exact (orb σ).part_eq_of_mem hQ (Finset.min'_mem _ _)
  · exact Subtype.ext ((not_isFree_iff σ m).1 m.2)
  · exact (orb σ).part_eq_of_mem hQ (Finset.min'_mem Q ((orb σ).nonempty_of_mem_parts hQ))

theorem measurableSet_pi_cycSet (z : Free (orb σ) → ℝ) :
    MeasurableSet (Set.pi Set.univ (cycSet σ z)) :=
  MeasurableSet.univ_pi fun m => measurableSet_cycSet σ z m

/-- The volume of the allowed `h` is `ρ_σ(embG z)` [RS1, Lemma 4.3]. -/
theorem volume_real_pi_cycSet (z : Free (orb σ) → ℝ) :
    volume.real (Set.pi Set.univ (cycSet σ z)) = rho σ (embG (orb σ) z) := by
  rw [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, volume_real_cycSet]
  exact prod_Mn σ fun Q => cycW σ Q (embG (orb σ) z)

/-- `η ∈ [-1/2, 1/2]^c` in terms of the new coordinates. -/
theorem mem_pi_cycSet_iff (η : Fin c → ℝ) :
    (cycCoord σ η).2 ∈ Set.pi Set.univ (cycSet σ (cycCoord σ η).1) ↔ η ∈ box := by
  simp only [Set.mem_univ_pi, cycSet, Set.mem_ofPred_eq]
  simp only [embG_cycCoord]
  simp only [cycCoord, box, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · intro H ℓ
    obtain ⟨d, hd, hdℓ⟩ := exists_pow_mn σ ℓ
    have hK := Finset.card_pos.2 (part_orb_nonempty σ ℓ)
    have := H ⟨mn σ ℓ, not_isFree_mn σ ℓ⟩ d (by
      show d ∈ Finset.range (((orb σ).part (mn σ ℓ)).card - 1 + 1)
      rw [Finset.mem_range, part_mn]
      omega)
    rw [← apply_pow_eq, hdℓ] at this
    have := abs_le.1 this
    constructor <;> linarith
  · intro H m d _
    rw [← apply_pow_eq]
    have := H ((σ ^ d) m)
    rw [abs_le]
    constructor <;> linarith

/-- The integrand in the new variables. -/
def gInt (χ : (Fin c → ℝ) → ℂ) (p : (Free (orb σ) → ℝ) × (Mn σ → ℝ)) : ℂ :=
  (Set.pi Set.univ (cycSet σ p.1)).indicator (fun _ => χ (embG (orb σ) p.1)) p.2

theorem gInt_cycCoord (χ : (Fin c → ℝ) → ℂ) (η : Fin c → ℝ) :
    gInt σ χ (cycCoord σ η) = box.indicator (fun η => χ (Dσ σ η)) η := by
  unfold gInt
  rw [embG_cycCoord]
  by_cases hη : η ∈ box
  · rw [Set.indicator_of_mem hη, Set.indicator_of_mem ((mem_pi_cycSet_iff σ η).2 hη)]
  · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem (mt (mem_pi_cycSet_iff σ η).1 hη)]

theorem integral_gInt (χ : (Fin c → ℝ) → ℂ) (z : Free (orb σ) → ℝ) :
    ∫ h, gInt σ χ (z, h) = (rho σ (embG (orb σ) z) : ℂ) * χ (embG (orb σ) z) := by
  simp only [gInt]
  rw [integral_indicator_const _ (measurableSet_pi_cycSet σ z), volume_real_pi_cycSet,
    Complex.real_smul]

end Fiber

/-! ## The theorem -/

theorem measurableSet_box : MeasurableSet (box : Set (Fin c → ℝ)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem integrable_box (σ : Equiv.Perm (Fin c)) {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) :
    Integrable (box.indicator fun η => χ (Dσ σ η)) := by
  have hcont : Continuous fun η => χ (Dσ σ η) :=
    hχ.1.continuous.comp (by unfold Dσ; fun_prop)
  have hK : IsCompact (box : Set (Fin c → ℝ)) := isCompact_univ_pi fun _ => isCompact_Icc
  exact (integrable_indicator_iff measurableSet_box).2
    (hcont.continuousOn.integrableOn_compact hK)

end Cycles

open Cycles

/-- `∫_{[-1/2,1/2]^c} χ(D_σ η) dη = ∫_{U_{orb σ}} ρ_σ χ`. -/
theorem J_eq_subInt {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) (σ : Equiv.Perm (Fin c)) :
    Jσ σ χ = subInt (orb σ) (fun u => (rho σ u : ℂ)) χ := by
  have hmp := measurePreserving_cycCoord σ
  have hemb := measurableEmbedding_cycCoord σ
  have hcomp : (fun η => gInt σ χ (cycCoord σ η)) = box.indicator fun η => χ (Dσ σ η) :=
    funext (gInt_cycCoord σ χ)
  have hint : Integrable (gInt σ χ) := by
    rw [← hmp.integrable_comp_emb hemb]
    have := integrable_box σ hχ
    rw [← hcomp] at this
    exact this
  calc Jσ σ χ = ∫ η, box.indicator (fun η => χ (Dσ σ η)) η :=
        (integral_indicator measurableSet_box).symm
    _ = ∫ η, gInt σ χ (cycCoord σ η) := by rw [hcomp]
    _ = ∫ p, gInt σ χ p := hmp.integral_comp hemb _
    _ = ∫ z, ∫ h, gInt σ χ (z, h) := integral_prod _ hint
    _ = ∫ z, (rho σ (embG (orb σ) z) : ℂ) * χ (embG (orb σ) z) := by
        congr 1
        funext z
        exact integral_gInt σ χ z
    _ = subInt (orb σ) (fun u => (rho σ u : ℂ)) χ := rfl

end TwistedCorrelations.Proof.RS41
