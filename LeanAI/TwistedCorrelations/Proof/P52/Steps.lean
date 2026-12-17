/-
  The remaining steps of the proof of Proposition 6.2: for fixed `(𝒜, ℬ)`, the sum over
  `F_𝒜, F_ℬ` and the factorisations becomes `Σ_{F_𝒞} μ(F_𝒞) MP T 1 1 (φ_{𝒜,ℬ})_{F_𝒞}`;
  [RS1, Theorem 4.1] (also for `|𝒞| = 0`); and the regrouping according to `c = |𝒞|`.
-/
import LeanAI.TwistedCorrelations.Proof.P52.Smooth
import LeanAI.TwistedCorrelations.Proof.P52.Fubini

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P52

open RS41

variable {n : ℕ}

namespace Steps

/-! ## Test functions: finite linear combinations -/

/-- Finite sums of test functions are test functions. -/
theorem isTest_sum {c : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (Fin c → ℝ) → ℂ}
    (hf : ∀ i ∈ s, IsTest (f i)) : IsTest fun v => ∑ i ∈ s, f i v := by
  refine ⟨ContDiff.sum fun i hi => (hf i hi).1, ?_⟩
  simpa only [← Finset.sum_apply] using HasCompactSupport.finset_sum fun i hi => (hf i hi).2

/-- Constant multiples of test functions are test functions. -/
theorem isTest_const_mul {c : ℕ} (a : ℂ) {f : (Fin c → ℝ) → ℂ} (hf : IsTest f) :
    IsTest fun v => a * f v :=
  ⟨contDiff_const.mul hf.1, hf.2.mul_left (f := fun _ => a)⟩

/-- `φ_{𝒜,ℬ}`, unfolded: a finite linear combination of the functions `fiberInt`. -/
theorem chiAB_eq (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (A B : Finset (Fin n)) :
    chiAB T a b ψ A B = fun v => ∑ FA : Finpartition A, ∑ FB : Finpartition B,
      ((muPart FA : ℂ) * (muPart FB : ℂ)) *
        ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
          coef T FA.parts mA * coef T FB.parts mB *
            fiberInt (FA.parts ∪ FB.parts) (tBlk T FA.parts FB.parts mA mB) ψ (embedC _ rfl v) :=
  rfl

theorem isTest_chiAB' {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) : IsTest (chiAB T a b ψ A B) := by
  rw [chiAB_eq]
  exact isTest_sum _ fun FA _ => isTest_sum _ fun FB _ => isTest_const_mul _ <|
    isTest_sum _ fun mA _ => isTest_sum _ fun mB _ => isTest_const_mul _ <|
      isTest_fiberInt hAB FA FB _ hψ rfl

/-! ## `c = 0` in [RS1, Theorem 4.1] -/

theorem parts_partn_zero (F : Partn 0) : F.parts = ∅ :=
  F.parts_eq_empty_iff.2 (by simp)

instance : Subsingleton (Partn 0) :=
  ⟨fun F G => Finpartition.ext (by rw [parts_partn_zero F, parts_partn_zero G])⟩

/-- [RS1, Theorem 4.1] for `c = 0`: both sides are `χ` at the only point of `ℝ⁰`. -/
theorem rs41_zero {χ : (Fin 0 → ℝ) → ℂ} (hχ : IsTest χ) (T : ℝ) :
    ∑ F : Partn 0, (muPart F : ℂ) * MP T 1 1 (pushF F χ) =
      integralDeltaMean 0 fun x => (W 0 x : ℂ) * fOf χ fun i => (x i : ℂ) := by
  obtain ⟨F⟩ : Nonempty (Partn 0) := inferInstance
  have hF := parts_partn_zero F
  rw [Fintype.sum_subsingleton _ F, MP_one_pushF hχ F T]
  have hP : pairings F = {F} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun G _ => Subsingleton.elim G F⟩
    simp only [pairings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, by simp [hF]⟩
  rw [hP, Finset.sum_singleton]
  simp only [subInt, muPart, pw, hF, Finset.prod_empty, Int.cast_one, one_mul,
    Complex.ofReal_one]
  rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  rw [Subsingleton.elim (embG F _) Fin.elim0]
  simp [integralDeltaMean, integralDeltaSum, fOf, W, Matrix.det_isEmpty]

/-! ## Linearity of `subInt` in the test function -/

/-- `subInt` is additive in the test function. -/
theorem subInt_sum {c : ℕ} (G : Partn c) {ρ : (Fin c → ℝ) → ℂ} (hρ : Continuous ρ) {ι : Type*}
    (s : Finset ι) {f : ι → (Fin c → ℝ) → ℂ} (hf : ∀ i ∈ s, IsTest (f i)) :
    subInt G ρ (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, subInt G ρ (f i) := by
  unfold subInt
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s fun i hi => integrable_subInt G hρ (hf i hi)

/-- `subInt` commutes with constant factors of the test function. -/
theorem subInt_const_mul {c : ℕ} (G : Partn c) (ρ : (Fin c → ℝ) → ℂ) (a : ℂ)
    (f : (Fin c → ℝ) → ℂ) : subInt G ρ (fun v => a * f v) = a * subInt G ρ f := by
  unfold subInt
  rw [← integral_const_mul]
  congr 1
  funext z
  ring

/-- `∫_{U_G} ρ φ_{𝒜,ℬ}`, expanded by linearity. -/
theorem subInt_chiAB {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (G : Partn ((A ∪ B)ᶜ.card))
    {ρ : (Fin ((A ∪ B)ᶜ.card) → ℝ) → ℂ} (hρ : Continuous ρ) :
    subInt G ρ (chiAB T a b ψ A B) = ∑ FA : Finpartition A, ∑ FB : Finpartition B,
      ((muPart FA : ℂ) * (muPart FB : ℂ)) *
        ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
          coef T FA.parts mA * coef T FB.parts mB *
            subInt G ρ (fun v => fiberInt (FA.parts ∪ FB.parts)
              (tBlk T FA.parts FB.parts mA mB) ψ (embedC _ rfl v)) := by
  rw [chiAB_eq, subInt_sum G hρ]
  · refine Finset.sum_congr rfl fun FA _ => ?_
    rw [subInt_sum G hρ]
    · refine Finset.sum_congr rfl fun FB _ => ?_
      rw [subInt_const_mul, subInt_sum G hρ]
      · congr 1
        refine Finset.sum_congr rfl fun mA _ => ?_
        rw [subInt_sum G hρ]
        · exact Finset.sum_congr rfl fun mB _ => subInt_const_mul _ _ _ _
        · intro mB _
          exact isTest_const_mul _ (isTest_fiberInt hAB _ _ _ hψ rfl)
      · intro mA _
        exact isTest_sum _ fun mB _ => isTest_const_mul _ (isTest_fiberInt hAB _ _ _ hψ rfl)
    · intro FB _
      exact isTest_const_mul _ <| isTest_sum _ fun mA _ => isTest_sum _ fun mB _ =>
        isTest_const_mul _ (isTest_fiberInt hAB _ _ _ hψ rfl)
  · intro FA _
    exact isTest_sum _ fun FB _ => isTest_const_mul _ <| isTest_sum _ fun mA _ =>
      isTest_sum _ fun mB _ => isTest_const_mul _ (isTest_fiberInt hAB _ _ _ hψ rfl)

/-- The affine-subspace integral of the glued partition is `∫_{U_G}` of the `fiberInt`
term (`subInt_fiberInt`). -/
theorem affInt_eq_subInt {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) (FA : Finpartition A) (FB : Finpartition B)
    (mA : FA.parts → ℕ) (mB : FB.parts → ℕ) (FC G : Partn ((A ∪ B)ᶜ.card)) :
    affInt (glue FA FB rfl G) (tBlk T FA.parts FB.parts mA mB)
        (fun u => (pw FC G (restrictC rfl u) : ℂ)) ψ =
      subInt G (fun u => (pw FC G u : ℂ)) (fun v => fiberInt (FA.parts ∪ FB.parts)
        (tBlk T FA.parts FB.parts mA mB) ψ (embedC _ rfl v)) :=
  (subInt_fiberInt hAB FA FB _ (fun P h1 h2 => by simp [tBlk, h1, h2]) rfl G
    (Pairs.continuous_pw FC G) hψ).symm

/-- A constant factor passes inside `Σ_{F_𝒞} μ(F_𝒞) Σ_{G}`. -/
theorem mul_sum_FC {m : ℕ} (x : ℂ) (k : Partn m → Partn m → ℂ) :
    x * ∑ FC : Partn m, (muPart FC : ℂ) * ∑ G ∈ pairings FC, k FC G =
      ∑ FC : Partn m, (muPart FC : ℂ) * ∑ G ∈ pairings FC, x * k FC G := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun FC _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun G _ => by ring

/-- A finite sum passes inside `Σ_{F_𝒞} μ(F_𝒞) Σ_{G}`. -/
theorem sum_sum_FC {m : ℕ} {ι : Type*} (s : Finset ι) (k : ι → Partn m → Partn m → ℂ) :
    ∑ i ∈ s, ∑ FC : Partn m, (muPart FC : ℂ) * ∑ G ∈ pairings FC, k i FC G =
      ∑ FC : Partn m, (muPart FC : ℂ) * ∑ G ∈ pairings FC, ∑ i ∈ s, k i FC G := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun FC _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

/-! ## Linearity of `integralDeltaMean` -/

/-- The integrability on the hyperplane needed for the linearity of `integralDeltaMean`
(no condition for `c = 0`). -/
def DInt : (c : ℕ) → ((Fin c → ℝ) → ℂ) → Prop
  | 0, _ => True
  | m + 1, F => Integrable fun u : Fin m → ℝ => F (hypPt u)

theorem dInt_zero (c : ℕ) : DInt c fun _ => 0 := by
  cases c with
  | zero => trivial
  | succ m => exact integrable_zero _ _ _

theorem dInt_sum {c : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin c → ℝ) → ℂ}
    (hF : ∀ i ∈ s, DInt c (F i)) : DInt c fun x => ∑ i ∈ s, F i x := by
  cases c with
  | zero => trivial
  | succ m => exact integrable_finsetSum s hF

theorem integralDeltaMean_sum {c : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin c → ℝ) → ℂ}
    (hF : ∀ i ∈ s, DInt c (F i)) :
    integralDeltaMean c (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, integralDeltaMean c (F i) := by
  cases c with
  | zero => rfl
  | succ m =>
    simp only [integralDeltaMean, integralDeltaSum_succ]
    rw [integral_finsetSum s hF, Finset.mul_sum]

theorem integralDeltaMean_zero (c : ℕ) : integralDeltaMean c (fun _ => 0) = 0 := by
  cases c with
  | zero => rfl
  | succ m => simp [integralDeltaMean, integralDeltaSum]

/-- `|W_c| ≤ c!`, since `|K| ≤ 1`. -/
theorem norm_W_le (c : ℕ) (x : Fin c → ℝ) : ‖(W c x : ℂ)‖ ≤ c.factorial := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := Matrix.of fun i j : Fin c => Real.sinc (Real.pi * (x i - x j))) (x := 1)
    (fun i j => Real.abs_sinc_le_one _)
  simpa [W] using this

theorem continuous_W (c : ℕ) : Continuous (W c) :=
  Continuous.matrix_det (continuous_matrix fun i j =>
    Real.continuous_sinc.comp
      (continuous_const.mul ((continuous_apply i).sub (continuous_apply j))))

theorem dInt_fOf_mul_W {c : ℕ} {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) :
    DInt c fun x => fOf χ (fun i => (x i : ℂ)) * (W c x : ℂ) := by
  cases c with
  | zero => trivial
  | succ m =>
    show Integrable fun u => fOf χ (fun i => (hypPt u i : ℂ)) * (W (m + 1) (hypPt u) : ℂ)
    refine (integrable_fOf_hypPt hχ).mul_bdd (c := ((m + 1).factorial : ℝ)) ?_
      (Filter.Eventually.of_forall fun u => norm_W_le _ _)
    exact (Complex.continuous_ofReal.comp
      ((continuous_W _).comp continuous_hypPt)).aestronglyMeasurable

/-! ## The terms of `f̃_c^{(q)} W_c` -/

/-- The term of `(𝒜, ℬ)` in `f̃_c^{(q)}(x) W_c(x)`. -/
def tmAB (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) (c : ℕ) (A B : Finset (Fin n))
    (x : Fin c → ℝ) : ℂ :=
  (if h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c then
      integralDeltaSum c fun v => phiAB T a b ψ A B (embedC _ h.2 v) *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (x i : ℂ) * (v i : ℂ)))
    else 0) * (W c x : ℂ)

theorem ftil_mul_W (T : ℝ) (a b : ℕ) (φ : (Fin n → ℝ) → ℂ) (c : ℕ) (x : Fin c → ℝ) :
    ftil T a b φ c x * (W c x : ℂ) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        tmAB T a b (phiShift T ((a : ℝ) / b) φ) c A B x := by
  simp only [ftil, tmAB, Finset.sum_mul]

theorem tmAB_self (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) :
    tmAB T a b ψ _ A B = fun x => fOf (chiAB T a b ψ A B) (fun i => (x i : ℂ)) * (W _ x : ℂ) := by
  funext x
  rw [tmAB, dite_eq_left ⟨hAB, rfl⟩]
  rfl

theorem tmAB_eq_zero (T : ℝ) (a b : ℕ) (ψ : (Fin n → ℝ) → ℂ) {c : ℕ} {A B : Finset (Fin n)}
    (h : ¬(Disjoint A B ∧ ((A ∪ B)ᶜ).card = c)) : tmAB T a b ψ c A B = fun _ => 0 := by
  funext x
  rw [tmAB, dite_eq_right h, zero_mul]

theorem dInt_tmAB {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ) (c : ℕ)
    (A B : Finset (Fin n)) : DInt c (tmAB T a b ψ c A B) := by
  by_cases h : Disjoint A B ∧ ((A ∪ B)ᶜ).card = c
  · obtain ⟨hAB, rfl⟩ := h
    rw [tmAB_self T a b ψ hAB]
    exact dInt_fOf_mul_W (isTest_chiAB' hψ T a b hAB)
  · rw [tmAB_eq_zero T a b ψ h]
    exact dInt_zero c

end Steps

open Steps

/-- `φ^{(q)}` is a test function when `φ` is. -/
theorem isTest_phiShift {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T q : ℝ) :
    IsTest (phiShift T q φ) := by
  refine ⟨hφ.1.comp (contDiff_id.add (contDiff_const (c := fun _ : Fin n => L T q / n))), ?_⟩
  exact hφ.2.comp_homeomorph (Homeomorph.addRight (fun _ : Fin n => L T q / n))

/-- `φ_{𝒜,ℬ}` is a test function of the variables in `𝒞`. -/
theorem isTest_chiAB {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) : IsTest (chiAB T a b ψ A B) :=
  isTest_chiAB' hψ T a b hAB

/-- `φ_{𝒜,ℬ}` satisfies the support condition. -/
theorem suppIn_chiAB {ψ : (Fin n → ℝ) → ℂ} {σ : ℝ} (hs : SuppIn σ ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) : SuppIn σ (chiAB T a b ψ A B) := by
  intro ξ hξ
  simp only [chiAB_eq] at hξ
  obtain ⟨FA, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  obtain ⟨FB, -, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨mA, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h2)
  obtain ⟨mB, -, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  exact suppIn_fiberInt hAB FA FB _ hs rfl ξ (right_ne_zero_of_mul h4)

/-- For fixed disjoint `𝒜, ℬ`: pulling the integrals over `𝒜 ∪ ℬ` inside produces
`φ_{𝒜,ℬ}`, and the sum over the pairings of `F_𝒞` is `MP T 1 1` again
(`RS41.MP_one_pushF`). -/
theorem perAB {ψ : (Fin n → ℝ) → ℂ} (hψ : IsTest ψ) (T : ℝ) (a b : ℕ)
    {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    (∑ FA : Finpartition A, ∑ FB : Finpartition B, ((muPart FA : ℂ) * (muPart FB : ℂ)) *
      ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
        coef T FA.parts mA * coef T FB.parts mB *
          ∑ FC : Partn ((A ∪ B)ᶜ.card), (muPart FC : ℂ) * ∑ G ∈ pairings FC,
            affInt (glue FA FB rfl G) (tBlk T FA.parts FB.parts mA mB)
              (fun u => (pw FC G (restrictC rfl u) : ℂ)) ψ) =
      ∑ FC : Partn ((A ∪ B)ᶜ.card), (muPart FC : ℂ) * MP T 1 1 (pushF FC (chiAB T a b ψ A B)) := by
  simp only [affInt_eq_subInt hψ T hAB]
  simp only [mul_sum_FC, sum_sum_FC]
  refine Finset.sum_congr rfl fun FC _ => ?_
  rw [MP_one_pushF (isTest_chiAB hψ T a b hAB) FC T]
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [subInt_chiAB hψ T a b hAB G (Pairs.continuous_pw FC G)]

/-- [RS1, Theorem 4.1] for all `c`, including the trivial case `c = 0`. -/
theorem rs41_all {c : ℕ} {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) {σ : ℝ} (hσ : σ < 2)
    (hs : SuppIn σ χ) (T : ℝ) :
    ∑ F : Partn c, (muPart F : ℂ) * MP T 1 1 (pushF F χ) =
      integralDeltaMean c fun x => (W c x : ℂ) * fOf χ fun i => (x i : ℂ) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact rs41_zero hχ T
  · exact theorem41 hc hχ hσ hs T

/-- The regrouping according to `c = |𝒞|` and Parseval's identity, in the form
`f̃_c^{(q)}(x) = Σ_{|𝒞| = c} f_{φ_{𝒜,ℬ}}(x)` (23oct.1). -/
theorem final_regroup {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T : ℝ) (a b : ℕ) :
    ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
      (if Disjoint A B then
        integralDeltaMean ((A ∪ B)ᶜ.card) (fun x => (W _ x : ℂ) *
          fOf (chiAB T a b (phiShift T ((a : ℝ) / b) φ) A B) fun i => (x i : ℂ))
      else 0) =
    ∑ c ∈ Finset.range (n + 1), integralDeltaMean c fun x => ftil T a b φ c x * (W c x : ℂ) := by
  have hψ := isTest_phiShift hφ T ((a : ℝ) / b)
  have h1 : ∀ c, (integralDeltaMean c fun x => ftil T a b φ c x * (W c x : ℂ)) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        integralDeltaMean c (tmAB T a b (phiShift T ((a : ℝ) / b) φ) c A B) := by
    intro c
    simp only [ftil_mul_W]
    rw [integralDeltaMean_sum _ fun A _ => dInt_sum _ fun B _ => dInt_tmAB hψ T a b c A B]
    exact Finset.sum_congr rfl fun A _ =>
      integralDeltaMean_sum _ fun B _ => dInt_tmAB hψ T a b c A B
  rw [Finset.sum_congr rfl fun c _ => h1 c]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs with hAB
  · have hmem : (A ∪ B)ᶜ.card ∈ Finset.range (n + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · rw [tmAB_self T a b _ hAB]
      congr 1
      funext x
      rw [mul_comm]
    · intro c _ hc
      rw [tmAB_eq_zero T a b _ fun h => hc h.2.symm, integralDeltaMean_zero]
  · symm
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [tmAB_eq_zero T a b _ fun h => hAB h.1, integralDeltaMean_zero]

end TwistedCorrelations.Proof.P52
