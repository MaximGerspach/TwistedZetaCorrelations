/-
  [RS1] Lemmas 3.8, 3.9: collecting the entries that are powers of one prime.

  [RS1] collect all primes at once; here one prime at a time, which gives an induction.  For a
  non-zero term `(x, y)` of `Fsum` (all entries prime powers, since `Λ ≠ 0`), let `p` be the prime
  of `x_{i₀}` (`p ≤ x_{i₀} ≤ ∏ x ≤ Y`), `I` the `i` with `x_i` a power of `p`
  (`(x i).primeFactors ⊆ {p}`), `J` the same for `y`.  By unique factorisation (compare the
  `p`-parts, e.g. via `Nat.factorization`), `∏_I x = ∏_J y` and `∏_{Iᶜ} x = ∏_{Jᶜ} y`; both
  products are `≤ ∏ x ≤ Y`; the weight `∏Λ(x)∏Λ(y)/∏x` is the product of the two weights.  So
  `(x|_I, y|_J)` is a term of `Gsum I J Y` (for this `p`) and `(x|_{Iᶜ}, y|_{Jᶜ})` a term of
  `Fsum Iᶜ Jᶜ Y`, and `(x, y) ↦ (I, J, p, x|_I, y|_J, x|_{Iᶜ}, y|_{Jᶜ})` is injective; all terms are
  `≥ 0`.  For `Fbad` (`x` not distinct primes): if `I = {i₀}`, `J = {j₀}`, then either `x_{i₀}` is
  not prime (a term of `Gbad`) or `x_{i₀} = p` is prime and then `x|_{Iᶜ}` is not distinct
  primes (it has no entry `p`), a term of `Fbad`; otherwise bound by `Gsum · Fsum`.
-/
import LeanAI.TwistedCorrelations.Proof.RSNT.Defs

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.RSNT

namespace RecAux

/-- The weight `∏ Λ(x_i) ∏ Λ(y_j) / ∏ x`. -/
def W {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / ((∏ i, x i : ℕ) : ℝ)

lemma W_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℕ) (y : κ → ℕ) : 0 ≤ W x y :=
  div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
    (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Nat.cast_nonneg _)

lemma isPrimePow_of_W_ne_zero {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → ℕ} {y : κ → ℕ}
    (h : W x y ≠ 0) : (∀ i, IsPrimePow (x i)) ∧ (∀ j, IsPrimePow (y j)) := by
  have h1 : (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) ≠ 0 := by
    intro h0; apply h; simp only [W, h0, zero_div]
  have hx := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h1)
  have hy := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h1)
  exact ⟨fun i => vonMangoldt_ne_zero_iff.1 (hx i (Finset.mem_univ _)),
    fun j => vonMangoldt_ne_zero_iff.1 (hy j (Finset.mem_univ _))⟩

lemma primeFactors_eq {n : ℕ} (h : IsPrimePow n) : n.primeFactors = {n.minFac} := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 h
  rw [Nat.primeFactors_prime_pow hk.ne' hp, hp.pow_minFac hk.ne']

lemma not_mem_primeFactors {n p : ℕ} (h : IsPrimePow n) (hn : ¬ n.primeFactors ⊆ {p}) :
    p ∉ n.primeFactors := by
  rw [primeFactors_eq h] at hn ⊢
  intro hp
  rw [Finset.mem_singleton] at hp
  exact hn (hp ▸ subset_rfl)

lemma coprime_of {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hpa : a.primeFactors ⊆ {p})
    (hpb : p ∉ b.primeFactors) : Nat.Coprime a b := by
  refine Nat.coprime_of_dvd fun q hq hqa hqb => hpb ?_
  have : q ∈ a.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqa, ha⟩
  have hqp : q = p := Finset.mem_singleton.1 (hpa this)
  exact hqp ▸ Nat.mem_primeFactors.2 ⟨hq, hqb, hb⟩

/-- The arithmetic of the splitting. -/
lemma split {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (i₀ : ι)
    (Y : ℝ) (x : ι → ℕ) (y : κ → ℕ)
    (hxy : ∏ i, x i = ∏ j, y j) (hY : ((∏ i, x i : ℕ) : ℝ) ≤ Y)
    (hpx : ∀ i, IsPrimePow (x i)) (hpy : ∀ j, IsPrimePow (y j))
    (I : Finset ι) (J : Finset κ)
    (hI : I = Finset.univ.filter (fun i => (x i).primeFactors ⊆ {(x i₀).minFac}))
    (hJ : J = Finset.univ.filter (fun j => (y j).primeFactors ⊆ {(x i₀).minFac})) :
    (∏ i : ↥I, x i = ∏ j : ↥J, y j ∧ ((∏ i : ↥I, x i : ℕ) : ℝ) ≤ Y ∧
      (∀ i : ↥I, (x i).primeFactors ⊆ {(x i₀).minFac}) ∧
      (∀ j : ↥J, (y j).primeFactors ⊆ {(x i₀).minFac})) ∧
    (∏ i : ↥(Iᶜ), x i = ∏ j : ↥(Jᶜ), y j ∧ ((∏ i : ↥(Iᶜ), x i : ℕ) : ℝ) ≤ Y) ∧
    W x y = W (fun i : ↥I => x i) (fun j : ↥J => y j) *
      W (fun i : ↥(Iᶜ) => x i) (fun j : ↥(Jᶜ) => y j) := by
  set p := (x i₀).minFac with hp_def
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hpx i).ne_zero
  have hy0 : ∀ j, y j ≠ 0 := fun j => (hpy j).ne_zero
  have hmemI : ∀ i, i ∈ I ↔ (x i).primeFactors ⊆ {p} := by intro i; rw [hI]; simp
  have hmemJ : ∀ j, j ∈ J ↔ (y j).primeFactors ⊆ {p} := by intro j; rw [hJ]; simp
  have had : Nat.Coprime (∏ i ∈ I, x i) (∏ j ∈ Jᶜ, y j) :=
    Nat.Coprime.prod_left fun i hi => Nat.Coprime.prod_right fun j hj =>
      coprime_of (hx0 i) (hy0 j) ((hmemI i).1 hi)
        (not_mem_primeFactors (hpy j) fun h => (Finset.mem_compl.1 hj) ((hmemJ j).2 h))
  have hcb : Nat.Coprime (∏ j ∈ J, y j) (∏ i ∈ Iᶜ, x i) :=
    Nat.Coprime.prod_left fun j hj => Nat.Coprime.prod_right fun i hi =>
      coprime_of (hy0 j) (hx0 i) ((hmemJ j).1 hj)
        (not_mem_primeFactors (hpx i) fun h => (Finset.mem_compl.1 hi) ((hmemI i).2 h))
  have hab := Finset.prod_mul_prod_compl I x
  have hcd := Finset.prod_mul_prod_compl J y
  have hac : ∏ i ∈ I, x i = ∏ j ∈ J, y j := by
    apply Nat.dvd_antisymm
    · apply had.dvd_of_dvd_mul_right
      rw [hcd, ← hxy, ← hab]
      exact dvd_mul_right _ _
    · apply hcb.dvd_of_dvd_mul_right
      rw [hab, hxy, ← hcd]
      exact dvd_mul_right _ _
  have ha0 : ∏ i ∈ I, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  have hb0 : ∏ i ∈ Iᶜ, x i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx0 i
  have hbd : ∏ i ∈ Iᶜ, x i = ∏ j ∈ Jᶜ, y j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0)
    rw [hab, hxy, ← hcd, hac]
  have hle1 : ∏ i ∈ I, x i ≤ ∏ i, x i := by
    rw [← hab]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb0)
  have hle2 : ∏ i ∈ Iᶜ, x i ≤ ∏ i, x i := by
    rw [← hab]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.prod_coe_sort I x, Finset.prod_coe_sort J y]; exact hac
  · rw [Finset.prod_coe_sort I x]; exact (Nat.cast_le.2 hle1).trans hY
  · exact fun i => (hmemI i).1 i.2
  · exact fun j => (hmemJ j).1 j.2
  · rw [Finset.prod_coe_sort Iᶜ x, Finset.prod_coe_sort Jᶜ y]; exact hbd
  · rw [Finset.prod_coe_sort Iᶜ x]; exact (Nat.cast_le.2 hle2).trans hY
  · simp only [W, Finset.prod_coe_sort]
    rw [Finset.prod_coe_sort I (fun i => vonMangoldt (x i)),
      Finset.prod_coe_sort Iᶜ (fun i => vonMangoldt (x i)),
      Finset.prod_coe_sort J (fun j => vonMangoldt (y j)),
      Finset.prod_coe_sort Jᶜ (fun j => vonMangoldt (y j))]
    rw [← Finset.prod_mul_prod_compl I (fun i => vonMangoldt (x i)),
      ← Finset.prod_mul_prod_compl J (fun j => vonMangoldt (y j)), ← hab, Nat.cast_mul,
      mul_mul_mul_comm, mul_div_mul_comm]

/-- The summation frame: collect the entries that are powers of the prime of `x_{i₀}`. -/
theorem frame (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (i₀ : ι) (Y : ℝ) (U : (ι → ℕ) → (κ → ℕ) → ℝ)
    (V : (I : Finset ι) → (J : Finset κ) → ℕ → (↥I → ℕ) → (↥J → ℕ) → (↥(Iᶜ) → ℕ) →
      (↥(Jᶜ) → ℕ) → ℝ)
    (hU : ∀ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
      ∀ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊), U x y ≠ 0 →
        ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧ (∀ i, IsPrimePow (x i)) ∧
          (∀ j, IsPrimePow (y j)))
    (hV0 : ∀ I J p x₁ y₁ x₂ y₂, 0 ≤ V I J p x₁ y₁ x₂ y₂)
    (hUV : ∀ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
      ∀ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊),
      ∏ i, x i = ∏ j, y j → ((∏ i, x i : ℕ) : ℝ) ≤ Y → (∀ i, IsPrimePow (x i)) →
      (∀ j, IsPrimePow (y j)) → ∀ (I : Finset ι) (J : Finset κ),
      I = Finset.univ.filter (fun i => (x i).primeFactors ⊆ {(x i₀).minFac}) →
      J = Finset.univ.filter (fun j => (y j).primeFactors ⊆ {(x i₀).minFac}) →
      U x y ≤ V I J (x i₀).minFac (fun i => x i) (fun j => y j) (fun i => x i)
        (fun j => y j)) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊), U x y ≤
    ∑ I : Finset ι, ∑ J : Finset κ, if i₀ ∈ I then
      ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        ∑ x₁ ∈ Fintype.piFinset (fun _ : ↥I => Finset.Icc 1 ⌊Y⌋₊),
          ∑ y₁ ∈ Fintype.piFinset (fun _ : ↥J => Finset.Icc 1 ⌊Y⌋₊),
            ∑ x₂ ∈ Fintype.piFinset (fun _ : ↥(Iᶜ) => Finset.Icc 1 ⌊Y⌋₊),
              ∑ y₂ ∈ Fintype.piFinset (fun _ : ↥(Jᶜ) => Finset.Icc 1 ⌊Y⌋₊),
                V I J p x₁ y₁ x₂ y₂
    else 0 := by
  classical
  let key : (ι → ℕ) × (κ → ℕ) → Finset ι × Finset κ := fun xy =>
    (Finset.univ.filter (fun i => (xy.1 i).primeFactors ⊆ {(xy.1 i₀).minFac}),
     Finset.univ.filter (fun j => (xy.2 j).primeFactors ⊆ {(xy.1 i₀).minFac}))
  set D := (Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊) ×ˢ
    Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊)).filter (fun xy => U xy.1 xy.2 ≠ 0)
    with hD
  have hDmem : ∀ xy ∈ D, xy.1 ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊Y⌋₊) ∧
      xy.2 ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊Y⌋₊) ∧
      ∏ i, xy.1 i = ∏ j, xy.2 j ∧ ((∏ i, xy.1 i : ℕ) : ℝ) ≤ Y ∧
      (∀ i, IsPrimePow (xy.1 i)) ∧ (∀ j, IsPrimePow (xy.2 j)) := by
    intro xy hxy
    rw [hD, Finset.mem_filter, Finset.mem_product] at hxy
    exact ⟨hxy.1.1, hxy.1.2, hU _ hxy.1.1 _ hxy.1.2 hxy.2⟩
  calc _ = ∑ xy ∈ D, U xy.1 xy.2 := by
        rw [hD, Finset.sum_filter_ne_zero, Finset.sum_product']
    _ = ∑ IJ : Finset ι × Finset κ, ∑ xy ∈ D with key xy = IJ, U xy.1 xy.2 :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ I : Finset ι, ∑ J : Finset κ, ∑ xy ∈ D with key xy = (I, J), U xy.1 xy.2 :=
        Fintype.sum_prod_type _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => ?_
      split_ifs with hi
      · refine le_of_le_of_eq (b := ∑ q ∈ ((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime) ×ˢ
            (Fintype.piFinset (fun _ : ↥I => Finset.Icc 1 ⌊Y⌋₊) ×ˢ
            (Fintype.piFinset (fun _ : ↥J => Finset.Icc 1 ⌊Y⌋₊) ×ˢ
            (Fintype.piFinset (fun _ : ↥(Iᶜ) => Finset.Icc 1 ⌊Y⌋₊) ×ˢ
            Fintype.piFinset (fun _ : ↥(Jᶜ) => Finset.Icc 1 ⌊Y⌋₊)))),
            V I J q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) ?_ (by simp only [Finset.sum_product])
        refine Finset.sum_le_sum_of_injOn
          (fun xy => ((xy.1 i₀).minFac, (fun i : ↥I => xy.1 i), (fun j : ↥J => xy.2 j),
            (fun i : ↥(Iᶜ) => xy.1 i), (fun j : ↥(Jᶜ) => xy.2 j))) ?_ ?_ ?_ ?_
        · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨-, h1, h2, h3, h4⟩ := heq
          refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
          · by_cases hi : i ∈ I
            · exact congrFun h1 ⟨i, hi⟩
            · exact congrFun h3 ⟨i, Finset.mem_compl.2 hi⟩
          · by_cases hj : j ∈ J
            · exact congrFun h2 ⟨j, hj⟩
            · exact congrFun h4 ⟨j, Finset.mem_compl.2 hj⟩
        · intro q hq
          obtain ⟨xy, hxy, rfl⟩ := Finset.mem_image.1 hq
          rw [Finset.mem_filter] at hxy
          obtain ⟨hxS, hyT, -, -, hpx, -⟩ := hDmem xy hxy.1
          rw [Fintype.mem_piFinset] at hxS hyT
          have hmf := Nat.minFac_prime (hpx i₀).ne_one
          have hle : (xy.1 i₀).minFac ≤ xy.1 i₀ :=
            Nat.minFac_le (Nat.pos_of_ne_zero (hpx i₀).ne_zero)
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc,
            Fintype.mem_piFinset]
          exact ⟨⟨⟨hmf.one_lt.le, hle.trans (Finset.mem_Icc.1 (hxS i₀)).2⟩, hmf⟩,
            fun i => Finset.mem_Icc.1 (hxS i), fun j => Finset.mem_Icc.1 (hyT j),
            fun i => Finset.mem_Icc.1 (hxS i), fun j => Finset.mem_Icc.1 (hyT j)⟩
        · intro xy hxy
          rw [Finset.mem_filter] at hxy
          obtain ⟨hxS, hyT, h1, h2, h3, h4⟩ := hDmem xy hxy.1
          have hk := hxy.2
          simp only [key, Prod.mk.injEq] at hk
          exact hUV xy.1 hxS xy.2 hyT h1 h2 h3 h4 I J hk.1.symm hk.2.symm
        · intro q _ _
          exact hV0 _ _ _ _ _ _ _
      · refine le_of_eq (Finset.sum_eq_zero fun xy hxy => ?_)
        exfalso
        rw [Finset.mem_filter] at hxy
        obtain ⟨hxyD, hkey⟩ := hxy
        obtain ⟨-, -, -, -, hpx, -⟩ := hDmem xy hxyD
        apply hi
        have h1 : (key xy).1 = I := by rw [hkey]
        rw [← h1]
        simp only [key, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [primeFactors_eq (hpx i₀)]

end RecAux

open RecAux in
/-- Collecting the powers of the prime of `x_{i₀}`. -/
theorem Fsum_le_rec (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (i₀ : ι) (Y : ℝ) :
    Fsum ι κ Y ≤ ∑ I : Finset ι, ∑ J : Finset κ,
      if i₀ ∈ I then Gsum ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y else 0 := by
  refine (frame ι κ i₀ Y
    (fun x y => if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y then W x y else 0)
    (fun I J p x₁ y₁ x₂ y₂ =>
      (if ∏ i, x₁ i = ∏ j, y₁ j ∧ ((∏ i, x₁ i : ℕ) : ℝ) ≤ Y ∧
          (∀ i, (x₁ i).primeFactors ⊆ {p}) ∧ (∀ j, (y₁ j).primeFactors ⊆ {p})
        then W x₁ y₁ else 0) *
      (if ∏ i, x₂ i = ∏ j, y₂ j ∧ ((∏ i, x₂ i : ℕ) : ℝ) ≤ Y then W x₂ y₂ else 0))
    ?_ ?_ ?_).trans (le_of_eq ?_)
  · intro x _ y _ h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2, isPrimePow_of_W_ne_zero h⟩
    · exact absurd rfl h
  · intro I J p x₁ y₁ x₂ y₂
    exact mul_nonneg (ite_nonneg (W_nonneg _ _) le_rfl) (ite_nonneg (W_nonneg _ _) le_rfl)
  · intro x _ y _ hxy hY hpx hpy I J hI hJ
    obtain ⟨hG, hF, hW⟩ := split i₀ Y x y hxy hY hpx hpy I J hI hJ
    rw [ite_eq_left ⟨hxy, hY⟩, ite_eq_left hG, ite_eq_left hF, hW]
  · refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    split_ifs
    · simp only [Gsum, Fsum, W, Finset.sum_mul]
      simp only [Finset.mul_sum]
    · rfl


open RecAux in
/-- The same for `Fbad`. -/
theorem Fbad_le_rec (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (i₀ : ι) (Y : ℝ) :
    Fbad ι κ Y ≤ ∑ I : Finset ι, ∑ J : Finset κ,
      if i₀ ∈ I then
        (if I.card = 1 ∧ J.card = 1 then
          Gbad ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y + Gsum ↥I ↥J Y * Fbad ↥(Iᶜ) ↥(Jᶜ) Y
        else Gsum ↥I ↥J Y * Fsum ↥(Iᶜ) ↥(Jᶜ) Y)
      else 0 := by
  let V : (I : Finset ι) → (J : Finset κ) → ℕ → (↥I → ℕ) → (↥J → ℕ) → (↥(Iᶜ) → ℕ) →
      (↥(Jᶜ) → ℕ) → ℝ := fun I J p x₁ y₁ x₂ y₂ =>
    if I.card = 1 ∧ J.card = 1 then
      (if ∏ i, x₁ i = ∏ j, y₁ j ∧ ((∏ i, x₁ i : ℕ) : ℝ) ≤ Y ∧
          (∀ i, (x₁ i).primeFactors ⊆ {p}) ∧ (∀ j, (y₁ j).primeFactors ⊆ {p}) ∧
          ¬ (∀ i, (x₁ i).Prime)
        then W x₁ y₁ else 0) *
      (if ∏ i, x₂ i = ∏ j, y₂ j ∧ ((∏ i, x₂ i : ℕ) : ℝ) ≤ Y then W x₂ y₂ else 0) +
      (if ∏ i, x₁ i = ∏ j, y₁ j ∧ ((∏ i, x₁ i : ℕ) : ℝ) ≤ Y ∧
          (∀ i, (x₁ i).primeFactors ⊆ {p}) ∧ (∀ j, (y₁ j).primeFactors ⊆ {p})
        then W x₁ y₁ else 0) *
      (if ∏ i, x₂ i = ∏ j, y₂ j ∧ ((∏ i, x₂ i : ℕ) : ℝ) ≤ Y ∧
          ¬ ((∀ i, (x₂ i).Prime) ∧ Function.Injective x₂) then W x₂ y₂ else 0)
    else
      (if ∏ i, x₁ i = ∏ j, y₁ j ∧ ((∏ i, x₁ i : ℕ) : ℝ) ≤ Y ∧
          (∀ i, (x₁ i).primeFactors ⊆ {p}) ∧ (∀ j, (y₁ j).primeFactors ⊆ {p})
        then W x₁ y₁ else 0) *
      (if ∏ i, x₂ i = ∏ j, y₂ j ∧ ((∏ i, x₂ i : ℕ) : ℝ) ≤ Y then W x₂ y₂ else 0)
  have hW0 : ∀ {α β : Type} [Fintype α] [Fintype β] (c : Prop) [Decidable c] (a : α → ℕ)
      (b : β → ℕ), 0 ≤ if c then W a b else 0 := fun _ _ _ _ =>
    ite_nonneg (W_nonneg _ _) le_rfl
  have hV0 : ∀ I J p x₁ y₁ x₂ y₂, 0 ≤ V I J p x₁ y₁ x₂ y₂ := by
    intro I J p x₁ y₁ x₂ y₂
    exact ite_nonneg (add_nonneg (mul_nonneg (hW0 _ _ _) (hW0 _ _ _))
      (mul_nonneg (hW0 _ _ _) (hW0 _ _ _))) (mul_nonneg (hW0 _ _ _) (hW0 _ _ _))
  refine (frame ι κ i₀ Y
    (fun x y => if ∏ i, x i = ∏ j, y j ∧ ((∏ i, x i : ℕ) : ℝ) ≤ Y ∧
          ¬ ((∀ i, (x i).Prime) ∧ Function.Injective x) then W x y else 0)
    V ?_ hV0 ?_).trans (le_of_eq ?_)
  · intro x _ y _ h
    split_ifs at h with hc
    · exact ⟨hc.1, hc.2.1, isPrimePow_of_W_ne_zero h⟩
    · exact absurd rfl h
  · intro x _ y _ hxy hY hpx hpy I J hI hJ
    by_cases hgood : (∀ i, (x i).Prime) ∧ Function.Injective x
    · rw [ite_eq_right fun h => h.2.2 hgood]
      exact hV0 _ _ _ _ _ _ _
    obtain ⟨hG, hF, hW⟩ := split i₀ Y x y hxy hY hpx hpy I J hI hJ
    have hmemI : ∀ i, i ∈ I ↔ (x i).primeFactors ⊆ {(x i₀).minFac} := by
      intro i; rw [hI]; simp
    have hi₀ : i₀ ∈ I := (hmemI i₀).2 (primeFactors_eq (hpx i₀)).le
    simp only [V]
    rw [ite_eq_left ⟨hxy, hY, hgood⟩, ite_eq_left hG, ite_eq_left hF, hW]
    by_cases hc : I.card = 1 ∧ J.card = 1
    · rw [ite_eq_left hc]
      by_cases hp : (x i₀).Prime
      · have hneg : ¬ ((∀ i : ↥(Iᶜ), (x i).Prime) ∧ Function.Injective (fun i : ↥(Iᶜ) => x i)) := by
          rintro ⟨hpr, hinj⟩
          apply hgood
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc.1
          have hI1 : ∀ i, i ∈ I → i = i₀ := by
            intro i hi
            rw [ha, Finset.mem_singleton] at hi hi₀
            rw [hi, hi₀]
          refine ⟨fun i => ?_, fun a b hab => ?_⟩
          · by_cases hi : i ∈ I
            · rw [hI1 i hi]; exact hp
            · exact hpr ⟨i, Finset.mem_compl.2 hi⟩
          · by_cases ha : a ∈ I <;> by_cases hb : b ∈ I
            · rw [hI1 a ha, hI1 b hb]
            · exact absurd ((hmemI b).2 (hab ▸ (hmemI a).1 ha)) hb
            · exact absurd ((hmemI a).2 (hab.symm ▸ (hmemI b).1 hb)) ha
            · exact congrArg Subtype.val
                (hinj (a₁ := ⟨a, Finset.mem_compl.2 ha⟩) (a₂ := ⟨b, Finset.mem_compl.2 hb⟩) hab)
        have hfb : ∏ i : ↥(Iᶜ), x i = ∏ j : ↥(Jᶜ), y j ∧ ((∏ i : ↥(Iᶜ), x i : ℕ) : ℝ) ≤ Y ∧
            ¬ ((∀ i : ↥(Iᶜ), (x i).Prime) ∧ Function.Injective (fun i : ↥(Iᶜ) => x i)) :=
          ⟨hF.1, hF.2, hneg⟩
        rw [ite_eq_left hfb]
        exact le_add_of_nonneg_left (mul_nonneg (hW0 _ _ _) (W_nonneg _ _))
      · have hgb : ∏ i : ↥I, x i = ∏ j : ↥J, y j ∧ ((∏ i : ↥I, x i : ℕ) : ℝ) ≤ Y ∧
            (∀ i : ↥I, (x i).primeFactors ⊆ {(x i₀).minFac}) ∧
            (∀ j : ↥J, (y j).primeFactors ⊆ {(x i₀).minFac}) ∧ ¬ (∀ i : ↥I, (x i).Prime) :=
          ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2, fun h => hp (h ⟨i₀, hi₀⟩)⟩
        rw [ite_eq_left hgb]
        exact le_add_of_nonneg_right (mul_nonneg (W_nonneg _ _) (hW0 _ _ _))
    · rw [ite_eq_right hc]
  · refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    split_ifs with h1 h2
    · simp only [V, ite_eq_left h2]
      simp only [Gbad, Gsum, Fsum, Fbad, W, Finset.sum_add_distrib]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    · simp only [V, ite_eq_right h2]
      simp only [Gsum, Fsum, W, Finset.sum_mul]
      simp only [Finset.mul_sum]
    · rfl

end TwistedCorrelations.Proof.RSNT
