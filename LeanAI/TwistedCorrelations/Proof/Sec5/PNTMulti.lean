/-
  Section 5 of the paper, proof of Lemma 5.1 [LemmaMT.1]: the prime number theorem of
  `Sec5.prime_sum_one` in `u = |ι|` variables,
  `Σ_{n : ι → [1, T]} ∏ Λ(n_i)²/n_i · F(log n/log T)
    = (log T)^{2u} ∫_{[0,1]^ι} ∏ y_i F(y) dy + O(A (log T)^{2u-1})`
  for `F` bounded by `A` and `A`-Lipschitz (sup distance), uniformly in `F`.

  Induction on `u`: split off one variable `n₁`.  For fixed other variables `n'`, the sum over
  `n₁` is `(log T)² ∫₀¹ y₁ F(y₁, y') dy₁ + O(A log T)` (`prime_sum_one`, uniform in `y'`).  The
  function `G(y') = ∫₀¹ y₁ F(y₁, y') dy₁` is bounded by `A` and `A`-Lipschitz, so the induction
  hypothesis applies to it, and the `O(A log T)` errors add up to
  `A log T · Σ_{n'} ∏ Λ(n_i)²/n_i ≪ A log T (log T)^{2(u-1)}`
  (`Σ_{n ≤ T} Λ(n)²/n ≪ (log T)²`, `Zeta23.Cheb.sum_vonMangoldt_sq_div_eq`).  Fubini on the
  box `[0,1]^ι` (e.g. after `ι ≃ Fin u`, `MeasureTheory.measurePreserving_piFinSuccAbove`).
-/
import LeanAI.TwistedCorrelations.Proof.Sec5.PNT1

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5.PNTMultiAux

lemma sum_piFinset_succ {β M : Type*} [DecidableEq β] [AddCommMonoid M] (n : ℕ) (s : Finset β)
    (g : (Fin (n+1) → β) → M) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n+1) => s), g x =
      ∑ a ∈ s, ∑ y ∈ Fintype.piFinset (fun _ : Fin n => s), g (Fin.cons a y) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hx ⊢
    exact ⟨hx 0, fun i => hx _⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro x _; simp
  · intro p _; simp
  · intro x _; simp

lemma dist_cons_le {n : ℕ} (a b : ℝ) (y z : Fin n → ℝ) :
    dist (Fin.cons a y : Fin (n+1) → ℝ) (Fin.cons b z) ≤ max (dist a b) (dist y z) := by
  refine (dist_pi_le_iff (le_max_of_le_left dist_nonneg)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.cons_succ]; exact (dist_le_pi_dist y z j).trans (le_max_right _ _)

lemma box_eq (n : ℕ) : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc 0 1) := by
  ext y; simp [Pi.le_def]

lemma base_integral (F : (Fin 0 → ℝ) → ℂ) :
    ∫ y in Set.Icc (0 : Fin 0 → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * F y = F 0 := by
  have h1 : Set.Icc (0 : Fin 0 → ℝ) 1 = Set.univ := by
    ext y; simp
  rw [h1, Measure.restrict_univ, integral_unique]
  rw [Measure.volume_pi_eq_dirac]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_mul]
  simp
  exact congrArg F (Subsingleton.elim _ _)

lemma integral_box_succ (n : ℕ) (g : (Fin (n+1) → ℝ) → ℂ)
    (hg : IntegrableOn g (Set.Icc 0 1)) :
    ∫ y in Set.Icc (0 : Fin (n+1) → ℝ) 1, g y =
      ∫ y' in Set.Icc (0 : Fin n → ℝ) 1, ∫ t in Set.Icc (0:ℝ) 1, g (Fin.cons t y') := by
  set ν : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1) with hν
  have hpi : ∀ m : ℕ, (volume : Measure (Fin m → ℝ)).restrict (Set.Icc 0 1) =
      Measure.pi (fun _ => ν) := by
    intro m
    rw [box_eq, volume_pi, Measure.restrict_pi_pi]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0
  have hg' : Integrable g (Measure.pi fun _ => ν) := by
    rw [← hpi]; exact hg
  rw [hpi, hpi]
  rw [← hmp.symm.integral_comp']
  rw [integral_prod_symm]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rfl
  · exact (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hg'

/-- The inner integral. -/
def Gint {u : ℕ} (F : (Fin (u+1) → ℝ) → ℂ) (y' : Fin u → ℝ) : ℂ :=
  ∫ t in (0:ℝ)..1, (t : ℂ) * F (Fin.cons t y')

lemma integral_box_succ' (n : ℕ) (F : (Fin (n+1) → ℝ) → ℂ) (hF : Continuous F) :
    ∫ y in Set.Icc (0 : Fin (n+1) → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * F y =
      ∫ y' in Set.Icc (0 : Fin n → ℝ) 1, ((∏ j, y' j : ℝ) : ℂ) * Gint F y' := by
  have hc : Continuous fun y : Fin (n+1) → ℝ => ((∏ i, y i : ℝ) : ℂ) * F y := by fun_prop
  rw [integral_box_succ n _ (hc.continuousOn.integrableOn_compact isCompact_Icc)]
  congr 1; funext y'
  rw [Gint, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  congr 1; funext t
  simp [Fin.prod_univ_succ]; ring

lemma continuous_of_lip {X : Type*} [PseudoMetricSpace X] (F : X → ℂ) (A : ℝ)
    (h : ∀ y z, ‖F y - F z‖ ≤ A * dist y z) : Continuous F := by
  refine (LipschitzWith.of_dist_le_mul (K := A.toNNReal) fun y z => ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal']
  exact (h y z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

lemma W_bound : ∃ C₀ : ℝ, ∀ T : ℝ, 2 ≤ T →
    ∑ a ∈ Finset.Icc 1 ⌊T⌋₊, vonMangoldt a ^ 2 / (a : ℝ) ≤ C₀ * Real.log T ^ 2 := by
  obtain ⟨C, hC, h⟩ := Zeta23.Cheb.sum_vonMangoldt_sq_div_eq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨1 / 2 + C / Real.log 2, fun T hT => ?_⟩
  have hlT : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos hT
  have hLpos : 0 < Real.log T := hl2.trans_le hlT
  have h1 := (abs_le.mp (h T hT)).2
  have hIcc : Finset.Icc 1 ⌊T⌋₊ = Finset.Ioc 0 ⌊T⌋₊ := Finset.Icc_add_one_left_eq_Ioc 0 _
  rw [hIcc]
  have h2 : C * Real.log T ≤ C / Real.log 2 * Real.log T ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    have := mul_le_mul_of_nonneg_left hlT (mul_nonneg hC.le hLpos.le)
    nlinarith
  nlinarith

lemma sum_pow_eq (u N : ℕ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 N),
        (∏ j, vonMangoldt (n j) ^ 2 / (n j : ℝ)) =
      (∑ a ∈ Finset.Icc 1 N, vonMangoldt a ^ 2 / (a : ℝ)) ^ u := by
  have := Finset.prod_univ_sum (fun _ : Fin u => Finset.Icc 1 N)
    (fun _ a => vonMangoldt a ^ 2 / (a:ℝ))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

lemma Gint_bound {u : ℕ} (F : (Fin (u+1) → ℝ) → ℂ) (A : ℝ) (hb : ∀ y, ‖F y‖ ≤ A)
    (y' : Fin u → ℝ) : ‖Gint F y'‖ ≤ A := by
  unfold Gint
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := A)
    (f := fun t : ℝ => (t : ℂ) * F (Fin.cons t y')) ?_
  · simpa using this
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  have hA : 0 ≤ A := (norm_nonneg _).trans (hb 0)
  calc t * ‖F (Fin.cons t y')‖ ≤ 1 * A := by
        gcongr
        · exact ht.2
        · exact hb _
    _ = A := one_mul A

lemma continuous_cons_left {u : ℕ} (w : Fin u → ℝ) :
    Continuous fun t : ℝ => (Fin.cons t w : Fin (u+1) → ℝ) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_id
  · simpa using continuous_const

lemma Gint_lip {u : ℕ} (F : (Fin (u+1) → ℝ) → ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hl : ∀ y z, ‖F y - F z‖ ≤ A * dist y z)
    (y' z' : Fin u → ℝ) : ‖Gint F y' - Gint F z'‖ ≤ A * dist y' z' := by
  have hc := continuous_of_lip F A hl
  unfold Gint
  have hcy : ∀ w : Fin u → ℝ, Continuous fun t : ℝ => (t : ℂ) * F (Fin.cons t w) := by
    intro w
    exact Complex.continuous_ofReal.mul (hc.comp (continuous_cons_left w))
  rw [← intervalIntegral.integral_sub ((hcy y').intervalIntegrable 0 1)
    ((hcy z').intervalIntegrable 0 1)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (C := A * dist y' z')
    (f := fun t : ℝ => (t : ℂ) * F (Fin.cons t y') - (t : ℂ) * F (Fin.cons t z')) ?_
  · simpa using this
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  have hd : dist (Fin.cons t y' : Fin (u+1) → ℝ) (Fin.cons t z') ≤ dist y' z' := by
    refine (dist_cons_le t t y' z').trans ?_
    simp
  calc t * ‖F (Fin.cons t y') - F (Fin.cons t z')‖ ≤ 1 * (A * dist y' z') := by
        gcongr
        · exact ht.2
        · exact (hl _ _).trans (mul_le_mul_of_nonneg_left hd hA)
    _ = A * dist y' z' := one_mul _

lemma S_succ (u N : ℕ) (L : ℝ) (F : (Fin (u+1) → ℝ) → ℂ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin (u+1) => Finset.Icc 1 N),
        ((∏ i, vonMangoldt (n i) ^ 2 / n i : ℝ) : ℂ) * F (fun i => Real.log (n i) / L) =
      ∑ n' ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 N),
        ((∏ j, vonMangoldt (n' j) ^ 2 / n' j : ℝ) : ℂ) *
          ∑ a ∈ Finset.Icc 1 N, ((vonMangoldt a ^ 2 / a : ℝ) : ℂ) *
            F (Fin.cons (Real.log a / L) (fun j => Real.log (n' j) / L)) := by
  rw [sum_piFinset_succ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfun : (fun i => Real.log ((Fin.cons a n' : Fin (u+1) → ℕ) i : ℝ) / L) =
      (Fin.cons (Real.log a / L) (fun j => Real.log (n' j) / L) : Fin (u+1) → ℝ) := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [hfun, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  push_cast; ring

lemma step_bound {κ : Type*} (s : Finset κ) (P : κ → ℝ) (hP : ∀ k ∈ s, 0 ≤ P k)
    (inner Gv : κ → ℂ) (L : ℝ) (hL : 0 < L) (I : ℂ) (u : ℕ) (Cu C1 C0 A : ℝ) (hA : 0 ≤ A)
    (hE : ∀ k ∈ s, ‖inner k - ((L ^ 2 : ℝ) : ℂ) * Gv k‖ ≤ |C1| * A * L)
    (hIH : ‖∑ k ∈ s, (P k : ℂ) * Gv k - ((L ^ (2 * u) : ℝ) : ℂ) * I‖ * L ≤
      Cu * A * L ^ (2 * u))
    (hW : ∑ k ∈ s, P k ≤ (C0 * L ^ 2) ^ u) :
    ‖∑ k ∈ s, (P k : ℂ) * inner k - ((L ^ (2 * (u + 1)) : ℝ) : ℂ) * I‖ * L ≤
      (|C1| * C0 ^ u + Cu) * A * L ^ (2 * (u + 1)) := by
  set X := ∑ k ∈ s, (P k : ℂ) * (inner k - ((L ^ 2 : ℝ) : ℂ) * Gv k) with hXdef
  set Y := ∑ k ∈ s, (P k : ℂ) * Gv k - ((L ^ (2 * u) : ℝ) : ℂ) * I with hYdef
  have hsplit : ∑ k ∈ s, (P k : ℂ) * inner k - ((L ^ (2 * (u + 1)) : ℝ) : ℂ) * I =
      X + ((L ^ 2 : ℝ) : ℂ) * Y := by
    have h1 : X = ∑ k ∈ s, (P k : ℂ) * inner k -
        ((L ^ 2 : ℝ) : ℂ) * ∑ k ∈ s, (P k : ℂ) * Gv k := by
      rw [hXdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [h1, hYdef]
    push_cast
    ring
  have hX : ‖X‖ ≤ (∑ k ∈ s, P k) * (|C1| * A * L) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP k hk)]
    exact mul_le_mul_of_nonneg_left (hE k hk) (hP k hk)
  have hc : 0 ≤ |C1| * A * L := by positivity
  rw [hsplit]
  calc ‖X + ((L ^ 2 : ℝ) : ℂ) * Y‖ * L ≤ (‖X‖ + L ^ 2 * ‖Y‖) * L := by
        refine mul_le_mul_of_nonneg_right ?_ hL.le
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ = ‖X‖ * L + L ^ 2 * (‖Y‖ * L) := by ring
    _ ≤ (C0 * L ^ 2) ^ u * (|C1| * A * L) * L + L ^ 2 * (Cu * A * L ^ (2 * u)) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ hL.le)
          (mul_le_mul_of_nonneg_left hIH (by positivity))
        exact hX.trans (mul_le_mul_of_nonneg_right hW hc)
    _ = (|C1| * C0 ^ u + Cu) * A * L ^ (2 * (u + 1)) := by
        rw [mul_pow, ← pow_mul]; ring

lemma main_fin (u : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (F : (Fin u → ℝ) → ℂ) (A : ℝ),
    (∀ y, ‖F y‖ ≤ A) → (∀ y z, ‖F y - F z‖ ≤ A * dist y z) →
      ‖∑ n ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T⌋₊),
            ((∏ i, vonMangoldt (n i) ^ 2 / n i : ℝ) : ℂ) *
              F (fun i => Real.log (n i) / Real.log T) -
          ((Real.log T ^ (2 * u) : ℝ) : ℂ) *
            ∫ y in Set.Icc (0 : Fin u → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * F y‖ * Real.log T ≤
        C * A * Real.log T ^ (2 * u) := by
  induction u with
  | zero =>
    refine ⟨0, fun T hT F A _ _ => ?_⟩
    rw [base_integral, Fintype.piFinset_of_isEmpty, Finset.univ_unique, Finset.sum_singleton]
    have h0 : ∀ x : Fin 0 → ℝ, F x = F 0 := fun x => congrArg F (Subsingleton.elim _ _)
    rw [h0 (fun i => _)]
    simp
  | succ u ih =>
    obtain ⟨Cu, hCu⟩ := ih
    obtain ⟨C1, hC1⟩ := prime_sum_one
    obtain ⟨C0, hW⟩ := W_bound
    refine ⟨|C1| * C0 ^ u + Cu, fun T hT F A hFb hFL => ?_⟩
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hL : 0 < Real.log T := hl2.trans_le (Real.log_le_log two_pos hT)
    have hA : 0 ≤ A := (norm_nonneg _).trans (hFb 0)
    have hFc := continuous_of_lip F A hFL
    have hE : ∀ y' : Fin u → ℝ,
        ‖∑ a ∈ Finset.Icc 1 ⌊T⌋₊, ((vonMangoldt a ^ 2 / a : ℝ) : ℂ) *
            F (Fin.cons (Real.log a / Real.log T) y') -
          ((Real.log T ^ 2 : ℝ) : ℂ) * Gint F y'‖ ≤ |C1| * A * Real.log T := by
      intro y'
      have h := hC1 T hT (fun t => F (Fin.cons t y')) A (fun y _ => hFb _) (fun y _ z _ => ?_)
      · refine h.trans ?_
        gcongr
        exact le_abs_self C1
      · refine (hFL _ _).trans ?_
        gcongr
        refine (dist_cons_le y z y' y').trans ?_
        simp [Real.dist_eq]
    have h2 := hCu T hT (Gint F) A (Gint_bound F A hFb) (Gint_lip F A hA hFL)
    rw [S_succ, integral_box_succ' u F hFc]
    have key := step_bound (Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 ⌊T⌋₊))
      (fun n' => ∏ j, vonMangoldt (n' j) ^ 2 / (n' j : ℝ)) ?_
      (fun n' => ∑ a ∈ Finset.Icc 1 ⌊T⌋₊, ((vonMangoldt a ^ 2 / a : ℝ) : ℂ) *
            F (Fin.cons (Real.log a / Real.log T) (fun j => Real.log (n' j) / Real.log T)))
      (fun n' => Gint F (fun j => Real.log (n' j) / Real.log T)) (Real.log T) hL
      (∫ y in Set.Icc (0 : Fin u → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * Gint F y) u Cu C1 C0 A
      hA (fun n' _ => hE _) h2 ?_
    · exact key
    · intro n' _
      exact Finset.prod_nonneg fun j _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    · rw [sum_pow_eq]
      refine pow_le_pow_left₀ ?_ (hW T hT) u
      exact Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

lemma sum_transport {ι : Type} [Fintype ι] [DecidableEq ι] {u : ℕ} (e : ι ≃ Fin u) (N : ℕ)
    (L : ℝ) (F : (ι → ℝ) → ℂ) :
    ∑ n ∈ Fintype.piFinset (fun _ : Fin u => Finset.Icc 1 N),
        ((∏ i, vonMangoldt (n i) ^ 2 / n i : ℝ) : ℂ) * F (fun i => Real.log (n (e i)) / L) =
      ∑ n ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 N),
        ((∏ i, vonMangoldt (n i) ^ 2 / n i : ℝ) : ℂ) * F (fun i => Real.log (n i) / L) := by
  refine Finset.sum_nbij' (fun n i => n (e i)) (fun m j => m (e.symm j)) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Fintype.mem_piFinset] at hn ⊢
    exact fun i => hn _
  · intro m hm
    simp only [Fintype.mem_piFinset] at hm ⊢
    exact fun j => hm _
  · intro n _; funext j; simp
  · intro m _; funext i; simp
  · intro n _
    rw [← e.prod_comp (fun j => vonMangoldt (n j) ^ 2 / (n j : ℝ))]

lemma integral_transport {ι : Type} [Fintype ι] {u : ℕ} (e : ι ≃ Fin u)
    (F : (ι → ℝ) → ℂ) :
    ∫ y in Set.Icc (0 : Fin u → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * F (fun i => y (e i)) =
      ∫ x in Set.Icc (0 : ι → ℝ) 1, ((∏ i, x i : ℝ) : ℂ) * F x := by
  let Φ : (Fin u → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
  have hΦ : MeasurePreserving Φ :=
    volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
  have hΦapp : ∀ y, Φ y = fun i => y (e i) := fun y => rfl
  have hpre : Φ ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
    ext y
    simp only [Set.mem_preimage, hΦapp, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨fun j => by simpa using h0 (e.symm j), fun j => by simpa using h1 (e.symm j)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun i => h0 (e i), fun i => h1 (e i)⟩
  rw [← hΦ.setIntegral_preimage_emb Φ.measurableEmbedding _ (Set.Icc 0 1), hpre]
  congr 1; funext y
  rw [hΦapp, e.prod_comp (fun j => y j)]

end TwistedCorrelations.Proof.Sec5.PNTMultiAux

namespace TwistedCorrelations.Proof.Sec5

open PNTMultiAux

/-- The prime number theorem in the form of [LemmaMT.1], `u` variables. -/
theorem prime_sum_multi (u : ℕ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (ι : Type) [Fintype ι]
    [DecidableEq ι], Fintype.card ι = u → ∀ (F : (ι → ℝ) → ℂ) (A : ℝ), (∀ y, ‖F y‖ ≤ A) →
      (∀ y z, ‖F y - F z‖ ≤ A * dist y z) →
        ‖∑ n ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊T⌋₊),
              ((∏ i, vonMangoldt (n i) ^ 2 / n i : ℝ) : ℂ) *
                F (fun i => Real.log (n i) / Real.log T) -
            ((Real.log T ^ (2 * u) : ℝ) : ℂ) *
              ∫ y in Set.Icc (0 : ι → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * F y‖ ≤
          C * A * Real.log T ^ (2 * u - 1) := by
  obtain ⟨C, hC⟩ := main_fin u
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ x L A : ℝ, Real.log 2 ≤ L → 0 ≤ x →
      x * L ≤ C * A * L ^ (2 * u) → x ≤ C' * A * L ^ (2 * u - 1) := by
    rcases u with _ | u
    · refine ⟨C / Real.log 2, fun x L A hL hx h => ?_⟩
      simp only [mul_zero, pow_zero, mul_one, Nat.zero_sub] at h ⊢
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact (mul_le_mul_of_nonneg_left hL hx).trans h
    · refine ⟨C, fun x L A hL hx h => ?_⟩
      have hLpos : 0 < L := hl2.trans_le hL
      rw [show 2 * (u + 1) = (2 * (u + 1) - 1) + 1 by omega, pow_succ, ← mul_assoc] at h
      exact le_of_mul_le_mul_right h hLpos
  refine ⟨C', fun T hT ι _ _ hcard F A hFb hFL => ?_⟩
  let e : ι ≃ Fin u := Fintype.equivFinOfCardEq hcard
  have h := hC T hT (fun y => F (fun i => y (e i))) A (fun y => hFb _) (fun y z => ?_)
  · beta_reduce at h
    rw [sum_transport e, integral_transport e] at h
    exact hC' _ _ A (Real.log_le_log two_pos hT) (norm_nonneg _) h
  · refine (hFL _ _).trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hFb 0)))
    refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
    exact dist_le_pi_dist y z (e i)


end TwistedCorrelations.Proof.Sec5
