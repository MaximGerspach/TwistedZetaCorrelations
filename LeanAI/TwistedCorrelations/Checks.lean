/-
  Sanity checks for `Statement.lean`.

  Each theorem below proves that a definition used in the statement of the main
  theorem has a property which the paper asserts or implies.  Nothing here is
  needed for the proof of the main theorem; the purpose is to certify that the
  definitions say what they are meant to say.
-/
import LeanAI.TwistedCorrelations.Statement

open scoped ContDiff BigOperators FourierTransform
open MeasureTheory

namespace TwistedCorrelations.Checks

/-! ## A. The list of zeros -/

/-- `ρ = 1/2 + iγ`. -/
theorem zero_eq (z : ZeroIndex) : (z.1 : ℂ) = 1 / 2 + Complex.I * z.γ := by
  unfold ZeroIndex.γ
  field_simp
  ring

theorem analyticAt_zeta {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ riemannZeta s := by
  have h : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact h.analyticAt (isOpen_compl_singleton.mem_nhds hs)

/-- Every nontrivial zero has finite positive order: it does occur in the list,
and the junk value `0` of `analyticOrderNatAt` is never used. -/
theorem order_pos {ρ : ℂ} (h : ρ ∈ nontrivialZeros) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ ∧ 0 < analyticOrderNatAt riemannZeta ρ := by
  obtain ⟨h0, -, h1⟩ := h
  have hne : ρ ≠ 1 := by rintro rfl; simp at h1
  have han := analyticAt_zeta hne
  have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have hon : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := fun z hz => analyticAt_zeta hz
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    have h2 := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hne ht
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)
    exact riemannZeta_ne_zero_of_one_le_re (s := 2) (by simp) h2
  refine ⟨htop, ?_⟩
  have hz : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, han.analyticOrderAt_eq_zero]; simpa using h0
  exact Nat.pos_of_ne_zero fun h' => hz (by
    rw [analyticOrderNatAt, ENat.toNat_eq_zero] at h'
    exact h'.resolve_right htop)

/-! ## B. The delta functions -/

/-- Normalisation of `δ(x₁ + ⋯ + xₙ)`: integrating `∫ F(x) δ(x₁ + ⋯ + xₙ - s) dx` over
`s` gives back `∫ F`.  (The inner integral is `integralDeltaSum` of `F` translated by `s`
in the first variable.) -/
theorem integralDeltaSum_coarea {m : ℕ} {F : (Fin (m + 1) → ℝ) → ℂ} (hF : Integrable F) :
    ∫ s : ℝ, integralDeltaSum (m + 1) (fun x => F (x + Fin.cons s 0)) = ∫ x, F x := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have hF' : Integrable (fun p : ℝ × (Fin m → ℝ) => F (Fin.cons p.1 p.2)) := by
    have := (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
    simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv] using this
  have h1 : ∫ x, F x = ∫ p : ℝ × (Fin m → ℝ), F (Fin.cons p.1 p.2) := by
    rw [← e.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hshear : MeasurePreserving
      (fun p : ℝ × (Fin m → ℝ) => (p.1 + -∑ i, p.2 i, p.2)) (volume.prod volume)
      (volume.prod volume) := by
    have h := MeasurePreserving.skew_product (μa := (volume : Measure (Fin m → ℝ)))
      (μb := (volume : Measure (Fin m → ℝ))) (μc := (volume : Measure ℝ))
      (μd := (volume : Measure ℝ)) (f := id) (MeasurePreserving.id _)
      (g := fun u s => s + -∑ i, u i) (by fun_prop)
      (Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume _).map_eq)
    have hs := (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m → ℝ)))
      (ν := (volume : Measure ℝ))).comp (h.comp Measure.measurePreserving_swap)
    exact hs
  let e2 : (ℝ × (Fin m → ℝ)) ≃ᵐ (ℝ × (Fin m → ℝ)) :=
    { toFun := fun p => (p.1 + -∑ i, p.2 i, p.2)
      invFun := fun p => (p.1 + ∑ i, p.2 i, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      measurable_toFun := by
        change Measurable fun p : ℝ × (Fin m → ℝ) => (p.1 + -∑ i, p.2 i, p.2)
        fun_prop
      measurable_invFun := by
        change Measurable fun p : ℝ × (Fin m → ℝ) => (p.1 + ∑ i, p.2 i, p.2)
        fun_prop }
  have he2 : MeasurePreserving e2 (volume.prod volume) (volume.prod volume) := hshear
  have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => F (Fin.cons (e2 p).1 (e2 p).2))
      (volume.prod volume) := (he2.integrable_comp_emb e2.measurableEmbedding).2 hF'
  rw [h1, Measure.volume_eq_prod, ← he2.integral_comp e2.measurableEmbedding
    (fun p : ℝ × (Fin m → ℝ) => F (Fin.cons p.1 p.2)), integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change F _ = F (Fin.cons (s + -∑ i, u i) u)
  congr 1
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [add_comm]

/-- For `n = 1`, `f` is the constant `φ(0)`, as stated after (25nov.4). -/
theorem fOf_one (φ : (Fin 1 → ℝ) → ℂ) (x : Fin 1 → ℂ) : fOf φ x = φ 0 := by
  have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    simp [volume_pi]
  have h0 : ∀ u : Fin 0 → ℝ, (Fin.cons (-∑ i, u i) u : Fin 1 → ℝ) = 0 := by
    intro u; ext i; fin_cases i; simp
  simp only [fOf, integralDeltaSum, h0]
  simp [Measure.real, hv]

/-- `f` is invariant under translation by `(t, …, t)`, for complex `t`. -/
theorem fOf_add_const {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℂ) (t : ℂ) :
    fOf φ (fun j => x j + t) = fOf φ x := by
  cases n with
  | zero => simp [fOf, integralDeltaSum]
  | succ m =>
    simp only [fOf, integralDeltaSum]
    congr 1; ext u
    congr 3
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Fin.sum_univ_succ]

/-- For a translation-invariant function, `∫ F(x) δ((x₁ + ⋯ + x_c)/c) dx` is the integral of
`F` over `x₁ = 0`.  This checks the factor `c` in `integralDeltaMean`, and that the two
normalisations used in the paper (`δ` of the mean for `c ≥ 1`, and setting one variable
to `0`) are consistent.  Here for `c = 2`. -/
theorem integralDeltaMean_two {F : (Fin 2 → ℝ) → ℂ}
    (hF : ∀ (x : Fin 2 → ℝ) (t : ℝ), F (fun i => x i + t) = F x) :
    integralDeltaMean 2 F = ∫ v : ℝ, F ![0, v] := by
  have e := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h : ∀ v : ℝ, F (Fin.cons (-∑ i, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm v i)
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm v)) = F ![0, 2 * v] := by
    intro v
    rw [← hF _ v]
    congr 1; ext i
    fin_cases i <;> simp [MeasurableEquiv.funUnique, two_mul]
  have key : ∫ u : Fin 1 → ℝ, F (Fin.cons (-∑ i, u i) u) = ∫ v : ℝ, F ![0, 2 * v] := by
    refine (e.integral_comp (MeasurableEquiv.measurableEmbedding _)
      (fun u : Fin 1 → ℝ => F (Fin.cons (-∑ i, u i) u))).symm.trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall h)
  have h2 := Measure.integral_comp_mul_left (fun v : ℝ => F ![0, v]) 2
  calc integralDeltaMean 2 F = ((1 + 1 : ℕ) : ℂ) * ∫ u : Fin 1 → ℝ, F (Fin.cons (-∑ i, u i) u) := rfl
    _ = 2 * ∫ v : ℝ, F ![0, 2 * v] := by rw [key]; norm_num
    _ = ∫ v : ℝ, F ![0, v] := by
      rw [h2]; simp only [Complex.real_smul]; rw [← mul_assoc]; norm_num

/-! ## C. Convolutions and the sine kernel -/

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

theorem W_zero (x : Fin 0 → ℝ) : W 0 x = 1 := by simp [W]

theorem W_one (x : Fin 1 → ℝ) : W 1 x = 1 := by simp [W]

/-- The GUE pair correlation function `1 - (sin πr/(πr))²`. -/
theorem W_two (x : Fin 2 → ℝ) : W 2 x = 1 - Real.sinc (Real.pi * (x 0 - x 1)) ^ 2 := by
  have h : Real.sinc (Real.pi * (x 1 - x 0)) = Real.sinc (Real.pi * (x 0 - x 1)) := by
    rw [← Real.sinc_neg]; congr 1; ring
  simp [W, Matrix.det_fin_two, h]; ring

/-! ## D. Phase invariance (signs of `Λ_y`, `Λ_{-y}` and `q^{(z)}`) -/

theorem LambdaY_add (T y t : ℝ) {m : ℕ} (hm : m ≠ 0) :
    LambdaY T (y + t) m = LambdaY T y m
      * Complex.exp (-(2 * Real.pi * Complex.I * t / Real.log T) * Real.log m) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have : (-(2 * Real.pi * Complex.I * (y + t : ℝ) / Real.log T) : ℂ)
      = -(2 * Real.pi * Complex.I * y / Real.log T)
        + -(2 * Real.pi * Complex.I * t / Real.log T) := by push_cast; ring
  have h2 : (m : ℂ) ^ (-(2 * Real.pi * Complex.I * t / Real.log T) : ℂ)
      = Complex.exp (-(2 * Real.pi * Complex.I * t / Real.log T) * Real.log m) := by
    rw [Complex.cpow_def_of_ne_zero hm', ← Complex.natCast_log, mul_comm]
  unfold LambdaY
  rw [this, Complex.cpow_add _ _ hm', h2]
  ring

theorem convLambda_add {ι : Type} [Fintype ι] [DecidableEq ι] (T : ℝ) (y : ι → ℝ) (t : ℝ)
    {a : ℕ} (ha : a ≠ 0) :
    convLambda T (fun i => y i + t) a = convLambda T y a
      * Complex.exp (-(2 * Real.pi * Complex.I * t / Real.log T) * Real.log a) := by
  unfold convLambda
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hprod : ∏ i, m i = a := (Finset.mem_filter.1 hm).2
  have hne : ∀ i, m i ≠ 0 := fun i h => ha (by
    rw [← hprod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h)
  rw [Finset.prod_congr rfl fun i _ => LambdaY_add T (y i) t (hne i), Finset.prod_mul_distrib,
    ← Complex.exp_sum, ← Finset.mul_sum]
  congr 3
  rw [← hprod]; push_cast
  rw [Real.log_prod fun i _ => by exact_mod_cast hne i]; push_cast; rfl

theorem zPoint_add {n c : ℕ} {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (hc : ((A ∪ B)ᶜ).card = c) (y : Blocks FA FB → ℝ) (x : Fin c → ℝ) (t : ℝ) (l : Fin n) :
    zPoint FA FB hc (fun P => y P + t) (fun i => x i + t) l = zPoint FA FB hc y x l + t := by
  unfold zPoint; split_ifs <;> rfl

/-- The paper: "the integrand is invariant under `y ↦ y + (t, …, t)`" (for `c = 0`; in general
`x` is translated as well).  All phases in `Λ_{y_A}(a)`, `Λ_{-y_B}(b)` and `q^{(z)}` must fit
together for this to hold. -/
theorem fcIntegrand_add {n c : ℕ} (hn : 0 < n) (T : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (φ : (Fin n → ℝ) → ℂ) {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B)
    (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ) (y : Blocks FA FB → ℝ) (t : ℝ) :
    fcIntegrand T a b φ FA FB hc (fun i => x i + t) (fun P => y P + t)
      = fcIntegrand T a b φ FA FB hc x y := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : Real.log ((a : ℝ) / b) = Real.log a - Real.log b :=
    Real.log_div (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')
  unfold fcIntegrand
  have h1 := convLambda_add T (fun P => y (Sum.inl P)) t ha.ne'
  have h2 := convLambda_add T (fun P => -y (Sum.inr P)) (-t) hb.ne'
  have h2' : (fun P => -(y (Sum.inr P) + t)) = fun P => -y (Sum.inr P) + -t := by
    funext P; ring
  have h3 : fOf φ (fun l => ((zPoint FA FB hc (fun P => y P + t) (fun i => x i + t) l : ℝ) : ℂ))
      = fOf φ (fun l => ((zPoint FA FB hc y x l : ℝ) : ℂ)) := by
    refine Eq.trans ?_ (fOf_add_const φ _ (t : ℂ))
    congr 1; funext l; rw [zPoint_add]; push_cast; rfl
  have h4 : qPow T ((a : ℝ) / b) (zPoint FA FB hc (fun P => y P + t) (fun i => x i + t))
      = qPow T ((a : ℝ) / b) (zPoint FA FB hc y x)
        * Complex.exp ((Real.log a - Real.log b) * (2 * Real.pi * Complex.I * t / Real.log T)) := by
    unfold qPow
    rw [← Complex.exp_add, hq]
    congr 1
    simp only [zPoint_add]
    push_cast
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hT : (Real.log T : ℂ) = 0
    · simp [hT]
    · field_simp
  rw [h2', h1, h2, h3, h4]
  have : ∀ p q r s e1 e2 e3 : ℂ, p * e1 * (q * e2) * r * (s * e3) = p * q * r * s * (e1 * e2 * e3) := by
    intros; ring
  rw [this, ← Complex.exp_add, ← Complex.exp_add]
  convert mul_one _
  rw [← Complex.exp_zero]; congr 1; push_cast; ring

/-! ## E. The special case `q = 1` (Rudnick--Sarnak) -/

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

/-! ## F. The special case `n = 1` (Landau--Gonek) -/

/-- For `n = 1` the correlation is `φ(0) ∑_γ h(γ/T) q^{iγ}`, the sum running over the zeros
with multiplicity. -/
theorem R_one (T q : ℝ) (φ : (Fin 1 → ℝ) → ℂ) (g : Fin 1 → ℝ → ℂ) :
    R T q φ g = φ 0 * ∑' z : ZeroIndex,
      hOf (g 0) (z.γ / T) * Complex.exp (Real.log q * (Complex.I * z.γ)) := by
  unfold R
  rw [← tsum_mul_left]
  refine Eq.trans ?_ ((Equiv.uniqueEmbeddingEquivResult : (Fin 1 ↪ ZeroIndex) ≃ ZeroIndex).tsum_eq
    fun z : ZeroIndex => φ 0 * (hOf (g 0) (z.γ / T)
      * Complex.exp (Real.log q * (Complex.I * z.γ))))
  refine tsum_congr fun z => ?_
  have h0 : (Equiv.uniqueEmbeddingEquivResult z : ZeroIndex) = z 0 := rfl
  simp only [corrTerm, fOf_one, h0]
  simp
  ring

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

/-! ## G. The hypotheses can be satisfied, for all large `T`

So none of the three parts is vacuous.  The test function below does not vanish at `0`. -/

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

/-- Parts (i) and (ii): for every `q = a/b ≥ 1` the assumptions (K1), (K2) and `ab ≤ κ T^σ`
hold together, with `σ = κ = 1`, for all large `T`. -/
theorem satisfiable_rational {n : ℕ} (hn : 0 < n) :
    ∃ φ : (Fin n → ℝ) → ℂ, IsTest φ ∧ φ 0 ≠ 0 ∧
      ∀ (a b : ℕ), 0 < b → b ≤ a → ∀ δ : ℝ, δ ≤ 1 / 2 → ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
        K1 T ((a : ℝ) / b) φ 1 ∧ K2 T a b δ 1 ∧ (a : ℝ) * b ≤ 1 * T ^ (1 : ℝ) := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_test hn
  refine ⟨φ, h1, h2, fun a b hb hab δ hδ => ⟨max 2 (((a : ℝ) * b) ^ 2), fun T hT => ?_⟩⟩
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
  refine ⟨h3 T _ (div_nonneg (Real.log_nonneg hq1) hlT.le) ?_, ?_, ?_⟩
  · unfold L; rw [div_le_iff₀ hlT]; linarith
  · unfold K2
    have : Real.log ((a : ℝ) * b) / Real.log T ≤ 1 / 2 := by rw [div_le_iff₀ hlT]; linarith
    linarith
  · rw [Real.rpow_one, one_mul]; nlinarith

theorem sqrt_two_approx {M N : ℕ} (hM : 0 < M) (hN : 0 < N) :
    1 / (8 * (N : ℝ) ^ 2) ≤ |Real.log ((M : ℝ) / (Real.sqrt 2 * N))| := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x := (M : ℝ) / (Real.sqrt 2 * N) with hx
  have hx0 : 0 < x := by positivity
  have hu : x ^ 2 = (M : ℝ) ^ 2 / (2 * N ^ 2) := by rw [hx, div_pow, mul_pow, hs]
  have hl : |Real.log (x ^ 2)| = 2 * |Real.log x| := by
    rw [Real.log_pow, abs_mul]; norm_num
  have hne : M ^ 2 ≠ 2 * N ^ 2 := by
    intro h
    refine irrational_sqrt_two ⟨(M : ℚ) / N, ?_⟩
    push_cast
    rw [div_eq_iff (by positivity), ← Real.sqrt_sq hM'.le,
      show (M : ℝ) ^ 2 = 2 * N ^ 2 by exact_mod_cast h, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]
  suffices 1 / (4 * (N : ℝ) ^ 2) ≤ |Real.log (x ^ 2)| by
    rw [hl] at this
    have h8 : 1 / (8 * (N : ℝ) ^ 2) = 1 / (4 * (N : ℝ) ^ 2) / 2 := by field_simp; norm_num
    rw [h8]; linarith
  have hu0 : 0 < x ^ 2 := by positivity
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (M : ℝ) ^ 2 + 1 ≤ 2 * N ^ 2 := by exact_mod_cast h
    have h1 := Real.log_le_sub_one_of_pos hu0
    have h2 : x ^ 2 - 1 ≤ -(1 / (4 * (N : ℝ) ^ 2)) := by
      rw [hu, div_sub_one (by positivity), ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (N : ℝ)]
    calc _ ≤ -Real.log (x ^ 2) := by linarith
      _ ≤ _ := neg_le_abs _
  · have h' : 2 * (N : ℝ) ^ 2 + 1 ≤ M ^ 2 := by exact_mod_cast h
    have h1 := Real.one_sub_inv_le_log_of_pos hu0
    have h2 : 1 / (4 * (N : ℝ) ^ 2) ≤ 1 - (x ^ 2)⁻¹ := by
      rw [hu, inv_div, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (N : ℝ), mul_le_mul hN' hN' zero_le_one (by linarith)]
    exact le_trans (h2.trans h1) (le_abs_self _)

/-- Part (iii): for `q = √2` the assumptions (K1), (K3) and (K4) hold together, with `σ = 1`,
for all large `T`. -/
theorem satisfiable_irrational {n : ℕ} (hn : 0 < n) :
    ∃ φ : (Fin n → ℝ) → ℂ, IsTest φ ∧ φ 0 ≠ 0 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ T : ℝ, 64 ≤ T →
        K1 T (Real.sqrt 2) φ 1 ∧ K3 T (Real.sqrt 2) δ 1 ∧ K4 n T (Real.sqrt 2) δ := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_test hn
  refine ⟨φ, h1, h2, fun δ hδ hδ' T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hl2 : 2 * Real.log (Real.sqrt 2) ≤ Real.log T := by
    rw [Real.log_sqrt (by norm_num)]
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ T by linarith)
    linarith
  have hLle : L T (Real.sqrt 2) ≤ 1 / 2 := by unfold L; rw [div_le_iff₀ hlT]; linarith
  have hL0 : 0 ≤ L T (Real.sqrt 2) :=
    div_nonneg (Real.log_nonneg (by rw [Real.le_sqrt] <;> norm_num)) hlT.le
  refine ⟨h3 T _ hL0 hLle, by unfold K3; linarith, fun M N hM hN _ hNT => ?_⟩
  refine le_trans ?_ (sqrt_two_approx hM hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN2 : (N : ℝ) ^ 2 ≤ T ^ (δ / 3) := by
    calc (N : ℝ) ^ 2 ≤ (T ^ (δ / 6)) ^ 2 := by gcongr
      _ = T ^ (δ / 3) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
  rw [le_div_iff₀ (by positivity)]
  have h64 : (64 : ℝ) ^ (-(1 / 2) : ℝ) = 1 / 8 := by
    rw [show (64 : ℝ) = 8 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  calc T ^ (-1 + δ / 2) * (8 * (N : ℝ) ^ 2)
      ≤ T ^ (-1 + δ / 2) * (8 * T ^ (δ / 3)) := by gcongr
    _ = 8 * T ^ (-1 + δ / 2 + δ / 3) := by
      rw [Real.rpow_add hT0 (-1 + δ / 2) (δ / 3)]; ring
    _ ≤ 8 * T ^ (-(1 / 2) : ℝ) := by
      gcongr
      · linarith
      · linarith
    _ ≤ 8 * 64 ^ (-(1 / 2) : ℝ) := by
      have := Real.rpow_le_rpow_of_nonpos (by norm_num) hT (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
      linarith
    _ = 1 := by rw [h64]; norm_num

/-! ## Support conventions -/

/-- In (K1) it makes no difference whether `supp` means the set where the function
is non-zero or the closure of that set, because `K(σ)` is closed. -/
theorem K1_iff_support {n : ℕ} (T q σ : ℝ) (φ : (Fin n → ℝ) → ℂ) :
    K1 T q φ σ ↔ Function.support (phiShift T q φ) ⊆ {ξ | ∑ j, |ξ j| ≤ σ} := by
  have hc : IsClosed {ξ : Fin n → ℝ | ∑ j, |ξ j| ≤ σ} :=
    isClosed_le (by fun_prop) continuous_const
  exact ⟨(subset_tsupport _).trans, fun h => closure_minimal h hc⟩

/-! ## The integral `k(𝐡)` -/

/-- On the real line `h(r)` is the Fourier transform of `g` at `-r/2π`. -/
theorem hOf_eq_fourier (g : ℝ → ℂ) (r : ℝ) : hOf g (r : ℂ) = 𝓕 g (-(1 / (2 * Real.pi)) * r) := by
  rw [Real.fourier_real_eq_integral_exp_smul, hOf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The first clause of `Convergence` holds: the integral defining `k(𝐡)` converges
absolutely. -/
theorem integrable_kOf {n : ℕ} (hn : 0 < n) (g : Fin n → ℝ → ℂ) (hg : AreWeights g) :
    Integrable fun r : ℝ => ∏ j, hOf (g j) (r : ℂ) := by
  have key : ∀ j, ∃ s : SchwartzMap ℝ ℂ, ∀ r : ℝ,
      hOf (g j) (r : ℂ) = s (-(1 / (2 * Real.pi)) * r) := by
    intro j
    refine ⟨𝓕 ((hg j).2.toSchwartzMap (hg j).1), fun r => ?_⟩
    rw [hOf_eq_fourier, SchwartzMap.fourier_coe]
    rfl
  choose s hs using key
  have hne : -(1 / (2 * Real.pi)) ≠ 0 := by have := Real.pi_pos; simp [this.ne']
  simp only [hs]
  have h0 : Integrable fun t : ℝ => ∏ j, s j t := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Fin.prod_univ_succ]
    have hb : ∃ C, ∀ t : ℝ, ‖∏ j : Fin m, s j.succ t‖ ≤ C := by
      refine ⟨∏ j : Fin m, ‖(s j.succ).toBoundedContinuousFunction‖, fun t => ?_⟩
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        fun j _ => (s j.succ).toBoundedContinuousFunction.norm_coe_le_norm t
    obtain ⟨C, hC⟩ := hb
    exact (s 0).integrable.mul_bdd
      (continuous_finsetProd _ fun j _ => (s j.succ).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  exact h0.comp_mul_left' hne

end TwistedCorrelations.Checks
