/-
  Sanity checks for `Corollaries.lean`.

  Each theorem below proves that a definition used in the statements of Corollaries 1.3 and 1.4
  has a property which the paper asserts or implies.  Nothing here is needed for the proofs;
  the purpose is to certify that the definitions say what they are meant to say.
-/
import LeanAI.TwistedCorrelations.Corollaries

open scoped ContDiff BigOperators
open MeasureTheory

namespace TwistedCorrelations.CorChecks

/-! ## A. The point `(y₁^{(n₁)}, …, y_r^{(n_r)}, x)` -/

/-- The `i`-th coordinate of the `j`-th block, i.e. the coordinate `n₁ + ⋯ + n_j + i`
(0-based), is `y_j`. -/
theorem compPoint_block {n c : ℕ} (ns : Composition (n - c)) (y : Fin ns.length → ℝ)
    (x : Fin c → ℝ) (j : Fin ns.length) (i : Fin (ns.blocksFun j))
    (h : ns.sizeUpTo j + i < n) :
    compPoint ns y x ⟨ns.sizeUpTo j + i, h⟩ = y j := by
  have h' : ns.sizeUpTo j + i < n - c := by simpa using (ns.embedding j i).isLt
  have he : (⟨ns.sizeUpTo j + i, h'⟩ : Fin (n - c)) = ns.embedding j i := Fin.ext (by simp)
  unfold compPoint
  rw [dite_eq_left h', he, Composition.index_embedding]

/-- The `j`-th block starts at `n₁ + ⋯ + n_j` and has length `n_{j+1}` (0-based `j`): the
blocks come in order. -/
theorem sizeUpTo_succ {m : ℕ} (ns : Composition m) (j : Fin ns.length) :
    ns.sizeUpTo (j + 1) = ns.sizeUpTo j + ns.blocksFun j :=
  ns.sizeUpTo_succ' j

/-- The last `c` coordinates are those of `x`. -/
theorem compPoint_tail {n c : ℕ} (hc : c ≤ n) (ns : Composition (n - c)) (y : Fin ns.length → ℝ)
    (x : Fin c → ℝ) (i : Fin c) :
    compPoint ns y x ⟨n - c + i, by omega⟩ = x i := by
  unfold compPoint
  rw [dite_eq_right (by simp)]
  congr 1; ext; simp

/-- For one block (`r = 1`) the point is the point `(y^{(n-c)}, x)` of Corollary 1.4. -/
theorem compPoint_single {n c : ℕ} (h : 0 < n - c) (y : ℝ) (x : Fin c → ℝ) :
    compPoint (n := n) (Composition.single (n - c) h) (fun _ => y) x = repPoint y x := by
  funext l
  rfl

/-- The same, for a variable `y`. -/
theorem compPoint_single' {n c : ℕ} (h : 0 < n - c)
    (y : Fin (Composition.single (n - c) h).length → ℝ) (x : Fin c → ℝ) :
    compPoint (n := n) (Composition.single (n - c) h) y x = repPoint (y ⟨0, by simp⟩) x := by
  funext l
  unfold compPoint repPoint
  split_ifs
  · congr 1
    exact Fin.ext (by
      have := ((Composition.single (n - c) h).index ⟨l, by omega⟩).isLt
      simp only [Composition.single_length, Nat.lt_one_iff] at this
      exact this)
  · rfl

/-! ## B. The measures `dy` -/

theorem pi_dirac_zero {ι : Type} [Fintype ι] :
    Measure.pi (fun _ : ι => Measure.dirac (0 : ℝ)) = Measure.dirac 0 := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · simp [Measure.dirac_apply' _ (hs _), Set.indicator, h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Measure.dirac_apply' _ (hs i), hi])]
    simp only [Set.indicator_apply_eq_zero, Set.mem_pi, Set.mem_univ, true_implies]
    exact fun h' => absurd (h' i) hi

/-- For `c ≥ 1`, `dy` is Lebesgue measure on `ℝ^r`. -/
theorem compMeasure_of_ne {c : ℕ} (hc : c ≠ 0) (r : ℕ) : compMeasure c r = volume := by
  unfold compMeasure
  rw [volume_pi]
  congr 1; funext i; simp [hc]

/-- For `c = 0` and `r = 1`, the only variable is fixed at `0`. -/
theorem compMeasure_zero_one : compMeasure 0 1 = Measure.dirac 0 := by
  unfold compMeasure
  rw [← pi_dirac_zero]
  congr 1; funext i; simp [Fin.fin_one_eq_zero i]

/-- For `c = 0`, `dy` is Lebesgue measure on the hyperplane `y₁ = 0`: the first variable is
fixed at `0`, the others are free.  Here for `r = 2`. -/
theorem integral_compMeasure_zero_two (G : (Fin 2 → ℝ) → ℂ) :
    ∫ y, G y ∂(compMeasure 0 2) = ∫ t : ℝ, G ![0, t] := by
  have hμ : (fun i : Fin 2 => if 0 = 0 ∧ (i : ℕ) = 0 then Measure.dirac (0 : ℝ) else volume)
      = ![Measure.dirac 0, volume] := by
    funext i; fin_cases i <;> simp
  unfold compMeasure
  rw [hμ]
  have : ∀ i, SigmaFinite (![Measure.dirac (0 : ℝ), volume] i) := by
    intro i; fin_cases i <;> simp <;> infer_instance
  have e := measurePreserving_piFinTwo (α := fun _ => ℝ) ![Measure.dirac (0 : ℝ), volume]
  rw [← e.symm.integral_comp' G]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Measure.dirac_prod]
  rw [(measurableEmbedding_prodMk_left (0 : ℝ)).integral_map]
  congr 1

/-- One block: the integral over `y ∈ ℝ¹`. -/
theorem integral_compMeasure_one {c k : ℕ} (hk : k = 1) (G : ℝ → ℂ) :
    ∫ y : Fin k → ℝ, G (y ⟨0, by omega⟩) ∂(compMeasure c k)
      = if c = 0 then G 0 else ∫ t, G t := by
  subst hk
  split_ifs with hc
  · subst hc
    rw [compMeasure_zero_one, integral_dirac]
    rfl
  · rw [compMeasure_of_ne hc]
    exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' G

/-! ## C. The compositions -/

theorem filter_length_one {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter fun ns : Composition m => ns.length = 1)
      = {Composition.single m hm} := by
  ext ns
  simp [Composition.eq_single_iff_length hm]

theorem filter_length_zero_of_pos {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter fun ns : Composition m => ns.length = 0) = ∅ := by
  ext ns
  simp [hm.ne']

/-! ## D. `I_n^{(0)}`: for `q = 1` the main term is that of Rudnick--Sarnak -/

theorem W_zero (x : Fin 0 → ℝ) : W 0 x = 1 := by simp [W]

/-- `I_n^{(0)}(f) = ∫ f(x) W_n(x) δ((x₁+⋯+xₙ)/n) dx`.  Compare `mainTerm_one` in `Checks.lean`
(and `cor13_mainTerm_one` below): for `q = 1` the main term of Corollary 1.3 is that of
Theorem 1.2. -/
theorem Iterm_zero {n : ℕ} (φ : (Fin n → ℝ) → ℂ) :
    Iterm 0 φ = integralDeltaMean n fun x => fOf φ (fun l => (x l : ℂ)) * (W n x : ℂ) := by
  unfold Iterm
  rw [Nat.sub_zero, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · have hsub : ∀ a b : Composition (n - n), a = b := fun a b =>
      Composition.ext (by rw [a.blocks_eq_nil.2 (Nat.sub_self n), b.blocks_eq_nil.2 (Nat.sub_self n)])
    have hfilter : (Finset.univ.filter fun ns : Composition (n - n) => ns.length = 0)
        = {default} := by
      ext ns
      simp [hsub ns default]
    rw [hfilter, Finset.sum_singleton]
    set ns := (default : Composition (n - n))
    have hlen : ns.length = 0 := (Composition.length_eq_zero ns).2 (Nat.sub_self n)
    have : IsEmpty (Fin ns.length) := by rw [hlen]; infer_instance
    have hcp : ∀ (y : Fin ns.length → ℝ) (x : Fin n → ℝ) (l : Fin n), compPoint ns y x l = x l := by
      intro y x l
      unfold compPoint
      rw [dite_eq_right (by simp)]
      congr 1; ext; simp
    unfold compMeasure
    rw [Measure.pi_of_empty]
    simp only [integral_dirac, hcp, Finset.univ_eq_empty, Finset.prod_empty, Nat.sub_self,
      pow_zero]
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  · intro c hc
    have hm : 0 < n - c := by have := Finset.mem_range.1 hc; omega
    rw [filter_length_zero_of_pos hm, Finset.sum_empty, mul_zero]

/-! ## E. Corollary 1.4 is the case `r = 1` of Corollary 1.3, with the phase -/

/-- At `T = 1` (where `L = log p / log 1 = 0` in Lean) the phase `e(-cLy/n)` disappears, and
the sum of Corollary 1.4 is `I_n^{(1)}(f)` of Corollary 1.3.  This ties the two definitions
together: in particular the summand for `c = 0`, `(-1)ⁿ (n-1)! f(0,…,0)`, is the
corresponding term of `I_n^{(1)}`. -/
theorem cor14Sum_eq_Iterm {n : ℕ} (hn : 0 < n) (p : ℕ) (φ : (Fin n → ℝ) → ℂ) :
    cor14Sum 1 p φ = Iterm 1 φ := by
  unfold cor14Sum Iterm
  rw [Nat.sub_add_cancel hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c < n := Finset.mem_range.1 hc
  have hm : 0 < n - c := by omega
  rw [filter_length_one hm, Finset.sum_singleton]
  have hprod : ∏ i, ((Composition.single (n - c) hm).blocksFun i : ℂ) = ((n - c : ℕ) : ℂ) := by
    show ∏ i : Fin 1, ((Composition.single (n - c) hm).blocksFun i : ℂ) = _
    rw [Fin.prod_univ_one]
    rfl
  have hint : ∀ x : Fin c → ℝ,
      ∫ y, fOf φ (fun l => (compPoint (Composition.single (n - c) hm) y x l : ℂ))
          ∂(compMeasure c (Composition.single (n - c) hm).length)
        = if c = 0 then fOf φ (fun l => (repPoint 0 x l : ℂ))
          else ∫ t, fOf φ (fun l => (repPoint t x l : ℂ)) := by
    intro x
    simp only [compPoint_single' hm]
    exact integral_compMeasure_one (Composition.single_length hm)
      (fun t => fOf φ (fun l => (repPoint t x l : ℂ)))
  rw [hprod]
  simp only [hint]
  have hfac : (c.factorial : ℂ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
  have hnc : ((n - c : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases h0 : c = 0
  · subst h0
    have hr : ∀ (x : Fin 0 → ℝ) (l : Fin n), repPoint 0 x l = 0 := by
      intro x l; unfold repPoint; rw [dite_eq_left (by omega)]
    simp only [ite_true, integralDeltaMean, hr, W_zero, Complex.ofReal_zero, Complex.ofReal_one,
      mul_one, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← Nat.mul_factorial_pred hn.ne']
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  · simp only [h0, ite_false, L, Real.log_one, div_zero, mul_zero, zero_mul, zero_div, neg_zero,
      Complex.ofReal_zero, Complex.exp_zero, mul_one]
    ring

/-! ## F. The case `n = 1` (Landau--Gonek) -/

/-- For `n = 1`, `f` is the constant `φ(0)` (copied from `Checks.lean`). -/
theorem fOf_one (φ : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℂ) : fOf φ x = φ 0 := by
  have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    simp [volume_pi]
  have h0 : ∀ u : Fin 0 → ℝ, (Fin.cons (-∑ i, u i) u : Fin 1 → ℝ) = 0 := by
    intro u; ext i; fin_cases i; simp
  simp only [fOf, integralDeltaSum, h0]
  simp [Measure.real, hv]

/-- For `n = 1` the sum of Corollary 1.4 is `-φ(0)`: the main term is
`-N(T) k(𝐡)/√p · log p/log T · φ(0) = -(T/2π) (log p/√p) k(𝐡) φ(0)` (Landau--Gonek). -/
theorem cor14Sum_one (T : ℝ) (p : ℕ) (φ : (Fin 1 → ℝ) → ℂ) : cor14Sum T p φ = -φ 0 := by
  simp [cor14Sum, fOf_one]

/-- For `n = 1`, `I_1^{(1)}(f) = -φ(0)` (paper, "Special cases of Theorem 1.2"). -/
theorem Iterm_one_one (φ : (Fin 1 → ℝ) → ℂ) : Iterm 1 φ = -φ 0 := by
  rw [← cor14Sum_eq_Iterm one_pos 2, cor14Sum_one]

/-- For `n = 1`, `I_1^{(0)}(f) = φ(0)`. -/
theorem Iterm_zero_one (φ : (Fin 1 → ℝ) → ℂ) : Iterm 0 φ = φ 0 := by
  rw [Iterm_zero]
  simp [integralDeltaMean, integralDeltaSum, fOf_one, W, Measure.real, volume_pi]

/-- For `r > n` the term `I_n^{(r)}` vanishes (there are no compositions). -/
theorem Iterm_of_lt {n r : ℕ} (h : n < r) (φ : (Fin n → ℝ) → ℂ) : Iterm r φ = 0 := by
  unfold Iterm
  rw [Nat.sub_eq_zero_of_le h.le, zero_add, Finset.sum_range_one]
  have : (Finset.univ.filter fun ns : Composition (n - 0) => ns.length = r) = ∅ := by
    ext ns
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := ns.length_le
    omega
  rw [this, Finset.sum_empty, mul_zero, mul_zero]

/-! ## F'. The case `n = r = 2` (two blocks, `c = 0`) -/

/-- The integral over the hyperplane `y₁ = 0`, for a variable indexed by `Fin k`, `k = 2`. -/
theorem integral_compMeasure_zero_two' {k : ℕ} (hk : k = 2) (G : (Fin 2 → ℝ) → ℂ) :
    ∫ y : Fin k → ℝ, G (fun l => y ⟨l, by omega⟩) ∂(compMeasure 0 k) = ∫ t : ℝ, G ![0, t] := by
  subst hk
  exact integral_compMeasure_zero_two G

/-- For `n = r = 2` (e.g. `q = 6`): `I_2^{(2)}(f) = 2 ∫_ℝ f(0, t) dt`.  This checks the
convention for `c = 0` (integral over `y₁ = 0`) with two blocks.  (By Theorem 1.2: for
`q = 6`, `n = 2`, only `c = 0` and `F_𝒜 = [{1},{2}]` survive, and the convolution
`Λ_{y₁} * Λ_{y₂}(6) ≈ 2 log 2 log 3/log² T`.) -/
theorem Iterm_two_two (φ : (Fin 2 → ℝ) → ℂ) :
    Iterm 2 φ = 2 * ∫ t : ℝ, fOf φ (fun l => ((![0, t] : Fin 2 → ℝ) l : ℂ)) := by
  unfold Iterm
  rw [show 2 - 2 + 1 = 1 from rfl, Finset.sum_range_one]
  have hf : (Finset.univ.filter fun ns : Composition (2 - 0) => ns.length = 2)
      = {Composition.ones (2 - 0)} := by
    ext ns; simp [Composition.eq_ones_iff_length]
  rw [hf, Finset.sum_singleton]
  have hlt : ∀ l : Fin 2, (l : ℕ) < (Composition.ones (2 - 0)).length := fun l => l.isLt
  have hcp : ∀ (y : Fin (Composition.ones (2 - 0)).length → ℝ) (l : Fin 2),
      compPoint (n := 2) (c := 0) (Composition.ones (2 - 0)) y Fin.elim0 l = y ⟨l, hlt l⟩ := by
    intro y l
    have hb : 0 < (Composition.ones (2 - 0)).blocksFun ⟨l, hlt l⟩ := by
      rw [Composition.ones_blocksFun]; exact one_pos
    have hl : (Composition.ones (2 - 0)).sizeUpTo (⟨l, hlt l⟩ : Fin _)
        + (⟨0, hb⟩ : Fin _).val < 2 := by
      simp only [Composition.ones_sizeUpTo, add_zero]; omega
    have := compPoint_block (n := 2) (c := 0) (Composition.ones (2 - 0)) y Fin.elim0
      ⟨l, hlt l⟩ ⟨0, hb⟩ hl
    convert this using 2
    ext; simp [Composition.ones_sizeUpTo]
  simp only [hcp, Composition.ones_blocksFun, Nat.cast_one, Finset.prod_const_one, div_one,
    one_mul, integralDeltaMean, W_zero, Complex.ofReal_one, mul_one]
  rw [integral_compMeasure_zero_two' (by simp) (fun y => fOf φ (fun l => (y l : ℂ)))]
  norm_num

/-! ## G. Comparison with the main term of Theorem 1.2

The following are copied from `Checks.lean`. -/

/-- The empty convolution is `1` at `1` and `0` elsewhere. -/
theorem convLambda_empty {ι : Type} [Fintype ι] [DecidableEq ι] [IsEmpty ι] (T : ℝ) (y : ι → ℝ)
    (a : ℕ) : convLambda T y a = if a = 1 then 1 else 0 := by
  unfold convLambda
  by_cases h : a = 1 <;> simp [h, eq_comm]

/-- A convolution of one function is the function itself. -/
theorem convLambda_unique {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] (T : ℝ) (y : ι → ℝ)
    {a : ℕ} (ha : a ≠ 0) : convLambda T y a = LambdaY T (y default) a := by
  unfold convLambda
  have : (Fintype.piFinset fun _ : ι => a.divisors).filter (fun m => ∏ i, m i = a)
      = {fun _ => a} := by
    ext m
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton, Fintype.prod_unique]
    constructor
    · rintro ⟨-, h⟩; funext i; rw [Unique.eq_default i, h]
    · rintro rfl; simp [ha]
  rw [this]; simp

/-- A non-empty convolution vanishes at `1`, since `Λ(1) = 0`. -/
theorem convLambda_one_of_nonempty {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (T : ℝ)
    (y : ι → ℝ) : convLambda T y 1 = 0 := by
  unfold convLambda
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have : m i = 1 := by
    have := (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hm).1) i
    simpa using this
  simp [LambdaY, this]

/-- For `q = 1` only the triple `(∅, ∅, {1,…,n})` contributes, and `f_n^{(1)} = f`. -/
theorem fc_one_top {n : ℕ} (hn : 0 < n) (T : ℝ) (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    fc T 1 1 φ n x = fOf φ fun j => (x j : ℂ) := by
  unfold fc
  rw [Finset.sum_eq_single ∅, Finset.sum_eq_single ∅]
  · rw [dite_eq_left (by simp)]
    have hu : ∀ F : Finpartition (∅ : Finset (Fin n)), F.parts = ∅ := fun F =>
      Finpartition.parts_eq_empty_iff.2 rfl
    have : Unique (Finpartition (∅ : Finset (Fin n))) :=
      inferInstanceAs (Unique (Finpartition (⊥ : Finset (Fin n))))
    rw [Fintype.sum_unique, Fintype.sum_unique]
    set F0 := (default : Finpartition (∅ : Finset (Fin n)))
    have : IsEmpty {P // P ∈ F0.parts} := ⟨fun P => by have := P.2; simp [hu] at this⟩
    have hmu : muPart F0 = 1 := by simp [muPart, hu]
    have hm : blockMeasure n F0 F0 = Measure.dirac (fun P => isEmptyElim P) := by
      unfold blockMeasure; rw [Measure.pi_of_empty]
    rw [hm, integral_dirac, hmu]
    have hz : ∀ (h : ((∅ ∪ ∅ : Finset (Fin n))ᶜ).card = n) y,
        zPoint F0 F0 h y x = x := by
      intro h y; funext l
      simp only [zPoint, Finset.notMem_empty, dite_eq_right, not_false_eq_true]
      congr 1
      let e : Fin n ≃o Fin n := ((Finset.orderIsoOfFin _ h).trans
        (OrderIso.setCongr _ Set.univ (by ext; simp))).trans OrderIso.Set.univ
      have he : e = OrderIso.refl _ := Subsingleton.elim _ _
      rw [OrderIso.symm_apply_eq]
      apply Subtype.ext
      have h3 : e l = l := by rw [he]; rfl
      exact h3.symm
    simp [fcIntegrand, hz, convLambda_empty, qPow]
  · intro B _ hB
    split_ifs with h
    · exact absurd h.2 (by
        rw [Finset.card_compl, Fintype.card_fin]
        have : 0 < (∅ ∪ B).card := by simpa [Finset.card_pos] using Finset.nonempty_iff_ne_empty.2 hB
        omega)
    · rfl
  · simp
  · intro A _ hA
    refine Finset.sum_eq_zero fun B _ => ?_
    split_ifs with h
    · exact absurd h.2 (by
        rw [Finset.card_compl, Fintype.card_fin]
        have : 0 < (A ∪ B).card :=
          Finset.card_pos.2 ((Finset.nonempty_iff_ne_empty.2 hA).mono Finset.subset_union_left)
        omega)
    · rfl
  · simp

/-- For `q = 1` and `c < n` the transform `f_c^{(1)}` vanishes. -/
theorem fc_one_of_lt {n c : ℕ} (hc : c < n) (T : ℝ) (φ : (Fin n → ℝ) → ℂ) (x : Fin c → ℝ) :
    fc T 1 1 φ c x = 0 := by
  unfold fc
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with h
  · refine Finset.sum_eq_zero fun FA _ => Finset.sum_eq_zero fun FB _ => ?_
    have hz : ∀ y, fcIntegrand T 1 1 φ FA FB h.2 x y = 0 := by
      intro y
      unfold fcIntegrand
      by_cases hA : A = ∅
      · have hB : B ≠ ∅ := by
          rintro rfl
          have := h.2
          simp [hA] at this
          omega
        obtain ⟨P, hP⟩ := FB.parts_nonempty hB
        have : Nonempty {P // P ∈ FB.parts} := ⟨⟨P, hP⟩⟩
        simp [convLambda_one_of_nonempty]
      · obtain ⟨P, hP⟩ := FA.parts_nonempty hA
        have : Nonempty {P // P ∈ FA.parts} := ⟨⟨P, hP⟩⟩
        simp [convLambda_one_of_nonempty]
    simp [hz]
  · rfl

/-- For `q = 1` the main term is the one of Rudnick--Sarnak:
`N(T) k(𝐡) ∫ f(x) W_n(x) δ((x₁+⋯+xₙ)/n) dx`. -/
theorem mainTerm_one {n : ℕ} (hn : 0 < n) (T : ℝ) (φ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) :
    mainTerm T 1 1 φ g
      = N T * kOf g * integralDeltaMean n fun x => fOf φ (fun j => (x j : ℂ)) * (W n x : ℂ) := by
  unfold mainTerm
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · simp [fc_one_top hn]
  · intro c hc
    have : ∀ x, fc T 1 1 φ c x = 0 := fc_one_of_lt (Finset.mem_range.1 hc) T φ
    cases c <;> simp [integralDeltaMean, integralDeltaSum, this]

theorem finpartition_singleton (F : Finpartition ({0} : Finset (Fin 1))) :
    F = Finpartition.indiscrete (Finset.singleton_ne_empty 0) := by
  apply Finpartition.ext
  rw [Finpartition.indiscrete_parts]
  have hsub : ∀ P ∈ F.parts, P = {0} := fun P hP =>
    (Finset.subset_singleton_iff.1 (F.le hP)).resolve_left (F.ne_bot hP)
  obtain ⟨P, hP⟩ := F.parts_nonempty (Finset.singleton_ne_empty 0)
  have hP0 := hsub P hP
  subst hP0
  ext Q
  rw [Finset.mem_singleton]
  exact ⟨hsub Q, fun h => by subst h; exact hP⟩

/-- For `n = 1`: `f_0^{(a)} = -(Λ(a)/log T) φ(0)`, as stated after the main theorem.
(The paper states it for prime powers; both sides vanish for other `a`.) -/
theorem fc_zero_of_one (T : ℝ) {a : ℕ} (ha : a ≠ 0) (φ : (Fin 1 → ℝ) → ℂ) (x : Fin 0 → ℝ) :
    fc T a 1 φ 0 x = -((ArithmeticFunction.vonMangoldt a / Real.log T : ℝ) : ℂ) * φ 0 := by
  have hU : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  have hne : (∅ : Finset (Fin 1)) ≠ {0} := by decide
  unfold fc
  rw [hU, Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
  have c1 : ¬ (Disjoint (∅ : Finset (Fin 1)) ∅ ∧ ((∅ ∪ ∅ : Finset (Fin 1))ᶜ).card = 0) := by decide
  have c2 : Disjoint (∅ : Finset (Fin 1)) {0} ∧ ((∅ ∪ {0} : Finset (Fin 1))ᶜ).card = 0 := by decide
  have c3 : Disjoint ({0} : Finset (Fin 1)) ∅ ∧ (({0} ∪ ∅ : Finset (Fin 1))ᶜ).card = 0 := by decide
  have c4 : ¬ (Disjoint ({0} : Finset (Fin 1)) {0} ∧
      (({0} ∪ {0} : Finset (Fin 1))ᶜ).card = 0) := by decide
  rw [dite_eq_right c1, dite_eq_left c2, dite_eq_left c3, dite_eq_right c4, zero_add, add_zero]
  rw [Finset.sum_eq_zero, zero_add]
  · -- the triple ({1}, ∅, ∅)
    have : Unique (Finpartition ({0} : Finset (Fin 1))) :=
      ⟨⟨Finpartition.indiscrete (Finset.singleton_ne_empty 0)⟩, finpartition_singleton⟩
    let _ : Unique (Finpartition ({0} : Finset (Fin 1))) :=
      ⟨⟨Finpartition.indiscrete (Finset.singleton_ne_empty 0)⟩, finpartition_singleton⟩
    let _ : Unique (Finpartition (∅ : Finset (Fin 1))) :=
      inferInstanceAs (Unique (Finpartition (⊥ : Finset (Fin 1))))
    rw [Fintype.sum_unique, Fintype.sum_unique]
    set FA := (default : Finpartition ({0} : Finset (Fin 1))) with hFA
    set FB := (default : Finpartition (∅ : Finset (Fin 1))) with hFB
    have hA : FA.parts = {{0}} := by
      rw [finpartition_singleton FA, Finpartition.indiscrete_parts]
    have hB : FB.parts = ∅ := Finpartition.parts_eq_empty_iff.2 rfl
    let _ : Unique {P // P ∈ FA.parts} :=
      ⟨⟨⟨{0}, by simp [hA]⟩⟩, fun P => Subtype.ext (by have := P.2; simpa [hA] using this)⟩
    have : IsEmpty {P // P ∈ FB.parts} := ⟨fun P => by have := P.2; simp [hB] at this⟩
    have hmuA : muPart FA = 1 := by simp [muPart, hA]
    have hmuB : muPart FB = 1 := by simp [muPart, hB]
    have hnorm : ∀ P : Blocks FA FB, normBlock 0 FA FB = some P := by
      intro P
      unfold normBlock
      rw [ite_eq_right (by simp), dite_eq_left (Finset.singleton_nonempty 0)]
      congr 1
      rcases P with P | P
      · exact congrArg Sum.inl (Subsingleton.elim _ _)
      · exact isEmptyElim P
    have hm : blockMeasure 0 FA FB = Measure.dirac 0 := by
      unfold blockMeasure
      rw [← pi_dirac_zero]
      exact congrArg Measure.pi (funext fun P => ite_eq_left (hnorm P))
    rw [hm, integral_dirac, hmuA, hmuB]
    simp only [fcIntegrand, Pi.zero_apply]
    rw [convLambda_unique T _ ha, convLambda_empty, fOf_one]
    have hz : zPoint FA FB c3.2 (0 : Blocks FA FB → ℝ) x = 0 := by
      funext l; fin_cases l; simp [zPoint]
    rw [hz]
    simp [LambdaY, qPow]
  · -- the triple (∅, {1}, ∅) does not contribute, since b = 1
    intro FA _
    refine Finset.sum_eq_zero fun FB _ => ?_
    obtain ⟨P, hP⟩ := FB.parts_nonempty (Finset.singleton_ne_empty 0)
    have : Nonempty {P // P ∈ FB.parts} := ⟨⟨P, hP⟩⟩
    simp [fcIntegrand, convLambda_one_of_nonempty]

/-- If `a ≠ 1`, the transform `f_n^{(a/b)}` vanishes: only the triple `(∅, ∅, {1,…,n})` has
`|𝒞| = n`, and its empty convolution vanishes at `a`. -/
theorem fc_top_of_ne_one {n : ℕ} (T : ℝ) {a b : ℕ} (ha : a ≠ 1) (φ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) : fc T a b φ n x = 0 := by
  unfold fc
  refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
  split_ifs with h
  · have hA : A = ∅ := by
      have h2 := h.2
      rw [Finset.card_compl, Fintype.card_fin] at h2
      have h3 := Finset.card_le_univ (A ∪ B)
      rw [Fintype.card_fin] at h3
      have : (A ∪ B).card = 0 := by omega
      exact (Finset.union_eq_empty.1 (Finset.card_eq_zero.1 this)).1
    subst hA
    refine Finset.sum_eq_zero fun FA _ => Finset.sum_eq_zero fun FB _ => ?_
    have : IsEmpty {P // P ∈ FA.parts} :=
      ⟨fun P => by have := P.2; simp [Finpartition.parts_eq_empty_iff.2 rfl] at this⟩
    simp [fcIntegrand, convLambda_empty, ha]
  · rfl

/-- For `q = 1` (`a = b = 1`, `r = 0`) the main term of Corollary 1.3 is exactly the main term
of Theorem 1.2 (Rudnick--Sarnak). -/
theorem cor13_mainTerm_one {n : ℕ} (hn : 0 < n) (T : ℝ) (φ : (Fin n → ℝ) → ℂ)
    (g : Fin n → ℝ → ℂ) :
    ((N T / Real.sqrt (((1 : ℕ) : ℝ) * (1 : ℕ)) * primeWeight T 1 1 : ℝ) : ℂ)
        * (kOf g * Iterm (numPrimeFactors (1 * 1)) φ)
      = mainTerm T 1 1 φ g := by
  have h0 : numPrimeFactors (1 * 1) = 0 := by simp [numPrimeFactors]
  rw [h0, Iterm_zero, mainTerm_one hn]
  simp [primeWeight]
  ring

/-- For `n = 1` the main term of Theorem 1.2 is `-N(T) k(𝐡)/√a · Λ(a)/log T · φ(0)`, `a ≥ 2`. -/
theorem mainTerm_n_one {a : ℕ} (ha : a ≠ 0) (ha1 : a ≠ 1) (T : ℝ) (φ : (Fin 1 → ℝ) → ℂ)
    (g : Fin 1 → ℝ → ℂ) :
    mainTerm T a 1 φ g = N T * kOf g / (Real.sqrt a : ℂ)
      * (-((ArithmeticFunction.vonMangoldt a / Real.log T : ℝ) : ℂ) * φ 0) := by
  unfold mainTerm
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : ∀ x, fc T a 1 φ 1 x = 0 := fc_top_of_ne_one T ha1 φ
  simp only [integralDeltaMean, integralDeltaSum, h1, zero_mul, integral_zero, mul_zero,
    add_zero, fc_zero_of_one T ha φ, W_zero, Complex.ofReal_one, mul_one, Nat.cast_one]

/-- For `n = 1` and `q = p^k` (`r = 1`) the main term of Corollary 1.3 is exactly the main term
of Theorem 1.2 (Landau--Gonek). -/
theorem cor13_mainTerm_n_one {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) (T : ℝ)
    (φ : (Fin 1 → ℝ) → ℂ) (g : Fin 1 → ℝ → ℂ) :
    ((N T / Real.sqrt (((p ^ k : ℕ) : ℝ) * (1 : ℕ)) * primeWeight T (p ^ k) 1 : ℝ) : ℂ)
        * (kOf g * Iterm (numPrimeFactors (p ^ k * 1)) φ)
      = mainTerm T (p ^ k) 1 φ g := by
  have hpk : (p ^ k * 1).primeFactors = {p} := by rw [mul_one, Nat.primeFactors_prime_pow hk hp]
  have h1 : numPrimeFactors (p ^ k * 1) = 1 := by
    unfold numPrimeFactors; rw [hpk, Finset.card_singleton]
  have hne : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hne1 : p ^ k ≠ 1 := by
    intro h; rw [pow_eq_one_iff] at h
    rcases h with h | h
    · exact hp.one_lt.ne' h
    · exact hk h
  rw [h1, Iterm_one_one, mainTerm_n_one hne hne1, ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  simp only [primeWeight]
  rw [hpk, Finset.prod_singleton]
  simp only [Nat.cast_one, mul_one]
  push_cast
  ring

/-- For `n = 1` the main term of Corollary 1.4 is exactly the main term of Theorem 1.2. -/
theorem cor14_mainTerm_n_one {p : ℕ} (hp : p.Prime) (T : ℝ) (φ : (Fin 1 → ℝ) → ℂ)
    (g : Fin 1 → ℝ → ℂ) :
    (N T : ℂ) * kOf g / (Real.sqrt p : ℂ) * ((Real.log p / Real.log T : ℝ) : ℂ) * cor14Sum T p φ
      = mainTerm T p 1 φ g := by
  rw [cor14Sum_one, mainTerm_n_one hp.ne_zero hp.one_lt.ne' T φ g,
    ArithmeticFunction.vonMangoldt_apply_prime hp]
  ring

/-! ## H. The phase `e(-cLy/n)` of Corollary 1.4 -/

/-- `z₁ + ⋯ + zₙ = (n - c) y + x₁ + ⋯ + x_c` for `z = (y^{(n-c)}, x)`. -/
theorem sum_repPoint {n c : ℕ} (hc : c ≤ n) (y : ℝ) (x : Fin c → ℝ) :
    ∑ l, repPoint (n := n) y x l = (n - c : ℕ) * y + ∑ i, x i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + c := ⟨n - c, by omega⟩
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin m, repPoint (n := m + c) y x (Fin.castAdd c i) = y := by
    intro i; unfold repPoint
    rw [dite_eq_left (by simp only [Fin.val_castAdd, Nat.add_sub_cancel]; exact i.isLt)]
  have h2 : ∀ i : Fin c, repPoint (n := m + c) y x (Fin.natAdd m i) = x i := by
    intro i; unfold repPoint
    rw [dite_eq_right (by simp)]
    congr 1; ext; simp
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.add_sub_cancel]

/-- The phase in Corollary 1.4 (paper, proof of the corollary): on `x₁ + ⋯ + x_c = 0`,
`Λ_y(p) q^{(z(y,x))} = -(log p/log T) e(-cLy/n)` for `z = (y^{(n-c)}, x)` and
`q = p = p/1`, with `Λ_y` and `q^{(z)}` as in `Statement.lean` (`LambdaY`, `qPow`; this is the
factor `fcIntegrand` puts in front of `f(z)` for the triple `(𝒜, ∅, 𝒞)`, `𝒜` one block). -/
theorem phase {n c : ℕ} (hn : 0 < n) (hc : c ≤ n) (T : ℝ) {p : ℕ} (hp : p.Prime) (y : ℝ)
    (x : Fin c → ℝ) (hx : ∑ i, x i = 0) :
    LambdaY T y p * qPow T ((p : ℝ) / (1 : ℕ)) (repPoint (n := n) y x)
      = -((Real.log p / Real.log T : ℝ) : ℂ)
        * Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * y / n) : ℝ) : ℂ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hs : ∑ l, ((repPoint (n := n) y x l : ℝ) : ℂ) = ((n : ℂ) - c) * y := by
    rw [← Complex.ofReal_sum, sum_repPoint hc, hx]
    push_cast [Nat.cast_sub hc]
    ring
  unfold LambdaY qPow
  rw [ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.cpow_def_of_ne_zero hp0,
    ← Complex.natCast_log, hs, Nat.cast_one, div_one]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  unfold L
  push_cast
  by_cases hT : (Real.log T : ℂ) = 0
  · simp [hT]
  · have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring

/-- The combinatorial factor in the proof of Corollary 1.4:
`(-1)^{n-c-1} (n-c-1)! · (-1) · binom(n,c) = (-1)^{n-c} n!/(c! (n-c))`. -/
theorem cor14_factor {n c : ℕ} (hc : c < n) :
    ((-1) ^ (n - c - 1) * ((n - c - 1).factorial : ℂ)) * (-1) * (n.choose c : ℂ)
      = (-1) ^ (n - c) * ((n.factorial : ℂ) / ((c.factorial : ℂ) * ((n - c : ℕ) : ℂ))) := by
  have h1 : n - c = (n - c - 1) + 1 := by omega
  have hch : (n.choose c : ℂ) = n.factorial / (c.factorial * (n - c).factorial) := by
    rw [Nat.choose_eq_factorial_div_factorial hc.le, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hc.le)]
    · push_cast; ring
    · exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [hch]
  conv_rhs => rw [h1]
  conv_lhs => rw [h1, Nat.factorial_succ]
  have : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : ((n - c - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

/-! ## I. The hypotheses can be satisfied by a symmetric test function, for all large `T`

So neither corollary is vacuous.  Symmetrising preserves the hypotheses of Theorem 1.2. -/

/-- The symmetrisation `ξ ↦ ∑_π φ(ξ ∘ π)`. -/
def symmetrize {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), φ (ξ ∘ π)

theorem isSymmetric_symmetrize {n : ℕ} (φ : (Fin n → ℝ) → ℂ) : IsSymmetric (symmetrize φ) := by
  intro σ ξ
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun π => rfl)

/-- Permuting the coordinates, as a homeomorphism. -/
def permHomeo {n : ℕ} (π : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun ξ := ξ ∘ π
  invFun ξ := ξ ∘ π.symm
  left_inv ξ := by funext i; simp
  right_inv ξ := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

theorem isTest_symmetrize {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (h : IsTest φ) :
    IsTest (symmetrize φ) := by
  obtain ⟨h1, h2⟩ := h
  have hperm : ∀ π : Equiv.Perm (Fin n), ContDiff ℝ ∞ (fun ξ : Fin n → ℝ => ξ ∘ π) := fun π =>
    contDiff_pi.2 fun i => contDiff_apply ℝ ℝ (π i)
  refine ⟨ContDiff.sum fun π _ => h1.comp (hperm π), ?_⟩
  have : symmetrize φ = ∑ π : Equiv.Perm (Fin n), (φ ∘ permHomeo π) := by
    funext ξ; simp [symmetrize, Finset.sum_apply, permHomeo]
  rw [this]
  exact Finset.sum_induction _ HasCompactSupport (fun _ _ ha hb => ha.add hb)
    HasCompactSupport.zero fun π _ => h2.comp_homeomorph (permHomeo π)

theorem K1_symmetrize {n : ℕ} {T q σ : ℝ} {φ : (Fin n → ℝ) → ℂ} (h : K1 T q φ σ) :
    K1 T q (symmetrize φ) σ := by
  refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
  intro ξ hξ
  rw [Function.mem_support] at hξ
  simp only [phiShift, symmetrize] at hξ
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  have hmem := h (subset_tsupport _ (show phiShift T q φ (ξ ∘ π) ≠ 0 from hπ))
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hmem ⊢
  rwa [Equiv.sum_comp π (fun j => |ξ j|)] at hmem

theorem exists_test {n : ℕ} (hn : 0 < n) :
    ∃ φ : (Fin n → ℝ) → ℂ, IsTest φ ∧ φ 0 ≠ 0 ∧
      ∀ T q : ℝ, 0 ≤ L T q → L T q ≤ 1 / 2 → K1 T q φ 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let B : ContDiffBump (0 : Fin n → ℝ) := ⟨1 / (4 * n), 1 / (2 * n), by positivity, by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith⟩
  refine ⟨fun ξ => ((B ξ : ℝ) : ℂ), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp B.contDiff
  · exact B.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  · have : B 0 = 1 := B.one_of_mem_closedBall (by simp; positivity)
    simp [this]
  · intro T q h0 h1
    refine closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const)
    intro ξ hξ
    have hB : B (fun j => ξ j + L T q / n) ≠ 0 := by
      simpa [phiShift] using hξ
    have hmem : (fun j => ξ j + L T q / n) ∈ Metric.ball (0 : Fin n → ℝ) (1 / (2 * n)) := by
      rw [← B.support_eq]; exact hB
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by positivity)] at hmem
    have hj : ∀ j, |ξ j| ≤ 1 / n := by
      intro j
      have h2 := hmem j
      rw [Real.norm_eq_abs] at h2
      have h3 : |L T q / n| ≤ 1 / (2 * n) := by
        rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hn' (by positivity)]
        nlinarith
      calc |ξ j| = |(ξ j + L T q / n) - L T q / n| := by ring_nf
        _ ≤ |ξ j + L T q / n| + |L T q / n| := abs_sub _ _
        _ ≤ 1 / (2 * n) + 1 / (2 * n) := add_le_add h2.le h3
        _ = 1 / n := by field_simp; norm_num
    calc ∑ j, |ξ j| ≤ ∑ _j : Fin n, (1 / n : ℝ) := Finset.sum_le_sum fun j _ => hj j
      _ = 1 := by simp; field_simp

/-- Corollaries 1.3 and 1.4: for every `q = a/b ≥ 1` the assumptions (K1), (K2) and
`ab ≤ κ T^σ` hold together, with `σ = κ = 1`, for all large `T`, for a symmetric `φ` with
`φ(0) ≠ 0`. -/
theorem satisfiable_symmetric {n : ℕ} (hn : 0 < n) :
    ∃ φ : (Fin n → ℝ) → ℂ, IsTest φ ∧ IsSymmetric φ ∧ φ 0 ≠ 0 ∧
      ∀ (a b : ℕ), 0 < b → b ≤ a → ∀ δ : ℝ, δ ≤ 1 / 2 → ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        K1 T ((a : ℝ) / b) φ 1 ∧ K2 T a b δ 1 ∧ (a : ℝ) * b ≤ 1 * T ^ (1 : ℝ) := by
  obtain ⟨φ₀, h1, h2, h3⟩ := exists_test hn
  refine ⟨symmetrize φ₀, isTest_symmetrize h1, isSymmetric_symmetrize φ₀, ?_,
    fun a b hb hab δ hδ => ⟨max 2 (((a : ℝ) * b) ^ 2), fun T hT => ?_⟩⟩
  · have h0 : ∀ π : Equiv.Perm (Fin n), ((0 : Fin n → ℝ) ∘ π) = 0 := fun π => rfl
    simp [symmetrize, h0, h2]
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  have hP : (1 : ℝ) ≤ a * b := by nlinarith
  have hT2 : 2 ≤ T := le_trans (le_max_left _ _) hT
  have hTP : ((a : ℝ) * b) ^ 2 ≤ T := le_trans (le_max_right _ _) hT
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog : 2 * Real.log ((a : ℝ) * b) ≤ Real.log T := by
    have := Real.log_le_log (by positivity) hTP
    rwa [Real.log_pow] at this
  have hq1 : (1 : ℝ) ≤ a / b := by rw [le_div_iff₀ (by linarith)]; linarith
  have hqP : (a : ℝ) / b ≤ a * b := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [mul_le_mul hb1 hb1 zero_le_one (by linarith)]
  have hlq : Real.log ((a : ℝ) / b) ≤ Real.log ((a : ℝ) * b) := Real.log_le_log (by linarith) hqP
  refine ⟨K1_symmetrize (h3 T _ (div_nonneg (Real.log_nonneg hq1) hlT.le) ?_), ?_, ?_⟩
  · unfold L; rw [div_le_iff₀ hlT]; linarith
  · unfold K2
    have : Real.log ((a : ℝ) * b) / Real.log T ≤ 1 / 2 := by rw [div_le_iff₀ hlT]; linarith
    linarith
  · rw [Real.rpow_one, one_mul]; nlinarith

end TwistedCorrelations.CorChecks
