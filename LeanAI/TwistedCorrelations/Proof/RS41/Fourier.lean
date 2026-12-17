/-
  The right side of [RS1, Theorem 4.1] as a sum over permutations: the expansion of the
  determinant `W_c`, the formula `K(x) = ∫_{-1/2}^{1/2} e(xη) dη`, and Fourier inversion on the
  hyperplane `x₁ + ⋯ + x_c = 0` ([RS1, Proposition 4.2] before its Lemma 4.2).
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Defs

open scoped BigOperators ContDiff FourierTransform RealInnerProductSpace Matrix
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

/-! ## Fourier inversion on `Fin m → ℝ` -/

/-- `ĝ(w) = ∫ g(v) e(-w·v) dv`, the Fourier transform on `Fin m → ℝ`. -/
def hatPi {m : ℕ} (g : (Fin m → ℝ) → ℂ) (w : Fin m → ℝ) : ℂ :=
  ∫ v : Fin m → ℝ, g v * Complex.exp (-(2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v i : ℂ)))

/-- Integrals over `EuclideanSpace ℝ (Fin m)` are integrals over `Fin m → ℝ`. -/
lemma integral_euclidean {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℂ) :
    ∫ v, F v = ∫ v : Fin m → ℝ, F (WithLp.toLp 2 v) :=
  ((PiLp.volume_preserving_toLp (Fin m)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding F).symm

/-- The Fourier transform on `EuclideanSpace ℝ (Fin m)`, in coordinates, is `hatPi`. -/
lemma fourier_euclidean_toLp {m : ℕ} (g : (Fin m → ℝ) → ℂ) (w : Fin m → ℝ) :
    𝓕 (fun v : EuclideanSpace ℝ (Fin m) => g (WithLp.ofLp v)) (WithLp.toLp 2 w) =
      hatPi g w := by
  rw [Real.fourier_eq, integral_euclidean, hatPi]
  congr 1
  ext v
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  ring

/-- The inverse Fourier transform on `EuclideanSpace ℝ (Fin m)`, in coordinates. -/
lemma fourierInv_euclidean_toLp {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → ℂ) (v₀ : Fin m → ℝ) :
    𝓕⁻ F (WithLp.toLp 2 v₀) = ∫ w : Fin m → ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v₀ i : ℂ)) *
        F (WithLp.toLp 2 w) := by
  rw [Real.fourierInv_eq, integral_euclidean]
  congr 1
  ext w
  simp only [EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial, Circle.smul_def,
    Real.fourierChar_apply, smul_eq_mul]
  congr 2
  push_cast
  rw [Finset.sum_congr rfl fun x _ => mul_comm (v₀ x : ℂ) (w x : ℂ)]
  ring

section hat

variable {m : ℕ} {g : (Fin m → ℝ) → ℂ}

/-- The Schwartz function on `EuclideanSpace ℝ (Fin m)` attached to `g ∈ C_c^∞`. -/
def schwOfCompact (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    SchwartzMap (EuclideanSpace ℝ (Fin m)) ℂ :=
  HasCompactSupport.toSchwartzMap (f := fun v : EuclideanSpace ℝ (Fin m) => g (WithLp.ofLp v))
    (hgc.comp_homeomorph (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).toHomeomorph)
    (hg.comp PiLp.contDiff_ofLp)

lemma hatPi_eq_schwOfCompact (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    hatPi g = fun w => 𝓕 (schwOfCompact hg hgc) (WithLp.toLp 2 w) := by
  ext w
  rw [SchwartzMap.fourier_coe, ← fourier_euclidean_toLp]
  rfl

/-- `ĝ` is integrable for `g ∈ C_c^∞`. -/
lemma integrable_hatPi (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Integrable (hatPi g) := by
  rw [hatPi_eq_schwOfCompact hg hgc]
  exact ((PiLp.volume_preserving_toLp (Fin m)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding).2
    (𝓕 (schwOfCompact hg hgc)).integrable

/-- `ĝ` is continuous for `g ∈ C_c^∞`. -/
lemma continuous_hatPi (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    Continuous (hatPi g) := by
  rw [hatPi_eq_schwOfCompact hg hgc]
  exact (𝓕 (schwOfCompact hg hgc)).continuous.comp (PiLp.continuous_toLp 2 _)

/-- **Fourier inversion** on `Fin m → ℝ`: `∫ e(w·v₀) ĝ(w) dw = g(v₀)` for `g ∈ C_c^∞`. -/
theorem fourier_inversion_pi (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (v₀ : Fin m → ℝ) :
    ∫ w : Fin m → ℝ, Complex.exp (2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v₀ i : ℂ)) *
      hatPi g w = g v₀ := by
  set S := schwOfCompact hg hgc
  have h1 : 𝓕⁻ (𝓕 (S : EuclideanSpace ℝ (Fin m) → ℂ)) = S :=
    S.continuous.fourierInv_fourier_eq S.integrable (𝓕 S).integrable
  have h2 := congrFun h1 (WithLp.toLp 2 v₀)
  rw [fourierInv_euclidean_toLp] at h2
  rw [hatPi_eq_schwOfCompact hg hgc]
  exact h2.trans rfl

end hat

/-! ## The hyperplane `x₁ + ⋯ + x_c = 0` -/

section hyperplane

variable {m : ℕ}

/-- `x(u) = (-(u₁ + ⋯ + u_m), u₁, …, u_m)`, the parametrisation of the hyperplane used by
`integralDeltaSum`. -/
def hypPt (u : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (-∑ i, u i) u

/-- `integralDeltaSum (m+1) F = ∫ F(x(u)) du`. -/
lemma integralDeltaSum_succ (F : (Fin (m + 1) → ℝ) → ℂ) :
    integralDeltaSum (m + 1) F = ∫ u : Fin m → ℝ, F (hypPt u) :=
  rfl

/-- A point of the hyperplane is `x(tail ζ)`. -/
lemma hypPt_tail {ζ : Fin (m + 1) → ℝ} (hζ : ∑ j, ζ j = 0) : hypPt (Fin.tail ζ) = ζ := by
  rw [Fin.sum_univ_succ] at hζ
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [hypPt, Fin.cons_zero, Fin.tail]
    linarith
  · simp [hypPt, Fin.tail]

lemma contDiff_hypPt : ContDiff ℝ ∞ (hypPt : (Fin m → ℝ) → Fin (m + 1) → ℝ) := by
  refine contDiff_pi.2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [hypPt, Fin.cons_zero]
    fun_prop
  · simp only [hypPt, Fin.cons_succ]
    exact contDiff_apply ℝ ℝ i

/-- The matrix `1 + J`, `J` the all-ones matrix. -/
def Lmat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  1 + Matrix.replicateCol Unit (fun _ : Fin m => (1 : ℝ)) *
    Matrix.replicateRow Unit (fun _ : Fin m => (1 : ℝ))

lemma Lmat_mulVec (u : Fin m → ℝ) (i : Fin m) : (Lmat m *ᵥ u) i = u i + ∑ j, u j := by
  simp only [Lmat, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, add_right_inj]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- `det(1 + J) = m + 1`. -/
lemma det_Lmat : (Lmat m).det = m + 1 := by
  rw [Lmat, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

/-- `x(u) · x(v) = (1 + J) u · v`. -/
lemma sum_hypPt_mul (u v : Fin m → ℝ) :
    ∑ j, hypPt u j * hypPt v j = ∑ i, (Lmat m *ᵥ u) i * v i := by
  simp only [hypPt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Lmat_mulVec, add_mul,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  ring

lemma sum_hypPt_mul_complex (u v : Fin m → ℝ) :
    ∑ j, (hypPt u j : ℂ) * (hypPt v j : ℂ) = ∑ i, ((Lmat m *ᵥ u) i : ℂ) * (v i : ℂ) := by
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (sum_hypPt_mul u v)

/-- On the hyperplane, `f_χ(x(u)) = ĝ((1 + J) u)` with `g = χ ∘ x`. -/
lemma fOf_hypPt (χ : (Fin (m + 1) → ℝ) → ℂ) (u : Fin m → ℝ) :
    fOf χ (fun j => (hypPt u j : ℂ)) = hatPi (fun v => χ (hypPt v)) (Lmat m *ᵥ u) := by
  rw [fOf, integralDeltaSum_succ, hatPi]
  congr 1
  ext v
  rw [sum_hypPt_mul_complex]

/-- `χ ∘ x` is smooth with compact support. -/
lemma isTest_comp_hypPt {χ : (Fin (m + 1) → ℝ) → ℂ} (hχ : IsTest χ) :
    ContDiff ℝ ∞ (fun v => χ (hypPt v)) ∧ HasCompactSupport (fun v => χ (hypPt v)) := by
  refine ⟨hχ.1.comp contDiff_hypPt, ?_⟩
  have htail : Continuous (Fin.tail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
    continuous_pi fun i => continuous_apply _
  refine HasCompactSupport.intro (IsCompact.image hχ.2 htail) fun v hv => ?_
  exact image_eq_zero_of_notMem_tsupport fun h => hv ⟨hypPt v, h, by simp [hypPt]⟩

lemma measurable_Lmat : Measurable (Matrix.toLin' (Lmat m)) :=
  (LinearMap.continuous_on_pi _).measurable

lemma det_Lmat_ne_zero : (Lmat m).det ≠ 0 := by
  rw [det_Lmat]
  positivity

/-- `∫ F((1 + J) u) du = (m+1)⁻¹ ∫ F(w) dw`. -/
lemma integral_comp_Lmat {F : (Fin m → ℝ) → ℂ} (hF : Continuous F) :
    ∫ u : Fin m → ℝ, F (Lmat m *ᵥ u) = ((m + 1 : ℝ)⁻¹ : ℝ) • ∫ w, F w := by
  have h := integral_map (μ := volume) measurable_Lmat.aemeasurable hF.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi det_Lmat_ne_zero, integral_smul_measure,
    det_Lmat] at h
  simp only [Matrix.toLin'_apply] at h
  rw [← h, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity)]

/-- `u ↦ f_χ(x(u))` is continuous. -/
lemma continuous_fOf_hypPt {χ : (Fin (m + 1) → ℝ) → ℂ} (hχ : IsTest χ) :
    Continuous fun u : Fin m → ℝ => fOf χ (fun j => (hypPt u j : ℂ)) := by
  obtain ⟨hg, hgc⟩ := isTest_comp_hypPt hχ
  simp_rw [fOf_hypPt]
  exact (continuous_hatPi hg hgc).comp (LinearMap.continuous_on_pi (Matrix.toLin' (Lmat m)))

/-- `u ↦ f_χ(x(u))` is integrable. -/
lemma integrable_fOf_hypPt {χ : (Fin (m + 1) → ℝ) → ℂ} (hχ : IsTest χ) :
    Integrable fun u : Fin m → ℝ => fOf χ (fun j => (hypPt u j : ℂ)) := by
  obtain ⟨hg, hgc⟩ := isTest_comp_hypPt hχ
  have h1 : Integrable (hatPi fun v => χ (hypPt v))
      (Measure.map (Matrix.toLin' (Lmat m)) volume) := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi det_Lmat_ne_zero]
    exact (integrable_hatPi hg hgc).smul_measure ENNReal.ofReal_ne_top
  simp_rw [fOf_hypPt]
  exact h1.comp_measurable measurable_Lmat

/-- **Fourier inversion on the hyperplane**: for `ζ₁ + ⋯ + ζ_{m+1} = 0`,
`(m+1) ∫ e(x(u)·ζ) f_χ(x(u)) du = χ(ζ)`. -/
theorem hyperplane_inversion {χ : (Fin (m + 1) → ℝ) → ℂ} (hχ : IsTest χ)
    {ζ : Fin (m + 1) → ℝ} (hζ : ∑ j, ζ j = 0) :
    ((m + 1 : ℕ) : ℂ) * ∫ u : Fin m → ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (hypPt u j : ℂ) * (ζ j : ℂ)) *
        fOf χ (fun j => (hypPt u j : ℂ)) = χ ζ := by
  obtain ⟨hg, hgc⟩ := isTest_comp_hypPt hχ
  set v₀ := Fin.tail ζ
  have hz : hypPt v₀ = ζ := hypPt_tail hζ
  set F : (Fin m → ℝ) → ℂ := fun w =>
    Complex.exp (2 * Real.pi * Complex.I * ∑ i, (w i : ℂ) * (v₀ i : ℂ)) *
      hatPi (fun v => χ (hypPt v)) w with hF
  have hint : ∀ u : Fin m → ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (hypPt u j : ℂ) * (ζ j : ℂ)) *
        fOf χ (fun j => (hypPt u j : ℂ)) = F (Lmat m *ᵥ u) := by
    intro u
    rw [hF]
    dsimp only
    rw [fOf_hypPt, ← sum_hypPt_mul_complex, hz]
  have hFc : Continuous F := by
    refine Continuous.mul ?_ (continuous_hatPi hg hgc)
    fun_prop
  simp_rw [hint]
  rw [integral_comp_Lmat hFc, hF, fourier_inversion_pi hg hgc v₀, hz, Complex.real_smul]
  push_cast
  field_simp

end hyperplane

/-! ## The sine kernel and the determinant `W_c` -/

/-- `K(t) = sin(πt)/(πt) = ∫_{-1/2}^{1/2} e(tη) dη`. -/
lemma sinc_eq_integral (t : ℝ) :
    ((Real.sinc (Real.pi * t) : ℝ) : ℂ) =
      ∫ η in Set.Icc (-1 / 2 : ℝ) (1 / 2),
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (η : ℂ))) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rcases eq_or_ne t 0 with rfl | ht
  · norm_num
  · have hc : (2 * Real.pi * Complex.I * t : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, ht, Complex.I_ne_zero]
    simp_rw [← mul_assoc]
    rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ht)]
    have hz : ((Real.pi : ℂ) * t) ≠ 0 := by simp [Real.pi_ne_zero, ht]
    have e1 : 2 * (Real.pi : ℂ) * Complex.I * t * ((1 / 2 : ℝ) : ℂ) =
        (Real.pi * t) * Complex.I := by push_cast; ring
    have e2 : 2 * (Real.pi : ℂ) * Complex.I * t * ((-1 / 2 : ℝ) : ℂ) =
        -(Real.pi * t) * Complex.I := by push_cast; ring
    rw [e1, e2]
    push_cast
    rw [show Complex.sin (Real.pi * t) = (Complex.exp (-(Real.pi * t) * Complex.I) -
        Complex.exp ((Real.pi * t) * Complex.I)) * Complex.I / 2 by rw [← Complex.two_sin]; ring]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- `W_c(x) = Σ_σ sgn(σ) ∏_i K(x_{σ i} - x_i)`. -/
lemma W_eq_sum (x : Fin c → ℝ) :
    (W c x : ℂ) = ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, ((Real.sinc (Real.pi * (x (σ i) - x i)) : ℝ) : ℂ) := by
  rw [W, Matrix.det_apply']
  push_cast
  simp [Matrix.of_apply]

/-- `Σ_i (x_{σ i} - x_i) η_i = x · D_σ η`. -/
lemma sum_mul_Dσ (σ : Equiv.Perm (Fin c)) (x η : Fin c → ℝ) :
    ∑ i, (x (σ i) - x i) * η i = ∑ j, x j * Dσ σ η j := by
  simp only [Dσ, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp σ (fun j => x j * η (σ⁻¹ j))]
  simp

/-- `D_σ η` lies on the hyperplane. -/
lemma sum_Dσ (σ : Equiv.Perm (Fin c)) (η : Fin c → ℝ) : ∑ j, Dσ σ η j = 0 := by
  simp only [Dσ, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ⁻¹ η, sub_self]

/-- Lebesgue measure on the box is the product of the measures on `[-1/2, 1/2]`. -/
lemma volume_restrict_box :
    (volume : Measure (Fin c → ℝ)).restrict box =
      Measure.pi fun _ => volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
  rw [box, volume_pi, Measure.restrict_pi_pi]

/-- `∏_i K(x_{σ i} - x_i) = ∫_{[-1/2,1/2]^c} e(x · D_σ η) dη`. -/
lemma prod_sinc_eq_integral (σ : Equiv.Perm (Fin c)) (x : Fin c → ℝ) :
    ∏ i, ((Real.sinc (Real.pi * (x (σ i) - x i)) : ℝ) : ℂ) =
      ∫ η in box, Complex.exp (2 * Real.pi * Complex.I * ∑ j, (x j : ℂ) * (Dσ σ η j : ℂ)) := by
  simp_rw [sinc_eq_integral]
  rw [volume_restrict_box, ← integral_fintype_prod_eq_prod (fun i (η : ℝ) => Complex.exp
    (2 * Real.pi * Complex.I * (((x (σ i) - x i : ℝ) : ℂ) * (η : ℂ))))]
  congr 1
  ext η
  rw [← Complex.exp_sum, ← Finset.mul_sum]
  congr 2
  exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (sum_mul_Dσ σ x η)

/-! ## Assembly -/

lemma norm_exp_two_pi_I_sum {k : ℕ} (a b : Fin k → ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ∑ j, (a j : ℂ) * (b j : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * ∑ j, (a j : ℂ) * (b j : ℂ) =
      ((2 * Real.pi * ∑ j, a j * b j : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma isFiniteMeasure_box : IsFiniteMeasure ((volume : Measure (Fin c → ℝ)).restrict box) :=
  isFiniteMeasure_restrict.2
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne

lemma continuous_hypPt {m : ℕ} : Continuous (hypPt : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
  contDiff_hypPt.continuous

lemma continuous_Dσ (σ : Equiv.Perm (Fin c)) : Continuous (Dσ σ) :=
  continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _)

/-- The term of `σ`: `(m+1) ∫ ∏_i K(x(u)_{σ i} - x(u)_i) f_χ(x(u)) du = J_σ`. -/
lemma rhs_term_eq {m : ℕ} {χ : (Fin (m + 1) → ℝ) → ℂ} (hχ : IsTest χ)
    (σ : Equiv.Perm (Fin (m + 1))) :
    ((m + 1 : ℕ) : ℂ) * ∫ u : Fin m → ℝ,
      (∏ i, ((Real.sinc (Real.pi * (hypPt u (σ i) - hypPt u i)) : ℝ) : ℂ)) *
        fOf χ (fun j => (hypPt u j : ℂ)) = Jσ σ χ := by
  have := isFiniteMeasure_box (c := m + 1)
  set f : (Fin m → ℝ) → ℂ := fun u => fOf χ (fun j => (hypPt u j : ℂ))
  have hf : Integrable f := integrable_fOf_hypPt hχ
  have hfc : Continuous f := continuous_fOf_hypPt hχ
  simp_rw [prod_sinc_eq_integral, ← integral_mul_const]
  have hxu := continuous_hypPt (m := m)
  have hD := continuous_Dσ σ
  have hint : Integrable (Function.uncurry fun (u : Fin m → ℝ) (η : Fin (m + 1) → ℝ) =>
      Complex.exp (2 * Real.pi * Complex.I * ∑ j, (hypPt u j : ℂ) * (Dσ σ η j : ℂ)) * f u)
      ((volume : Measure (Fin m → ℝ)).prod (volume.restrict box)) := by
    refine (hf.comp_fst (volume.restrict box)).norm.mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · refine Filter.Eventually.of_forall fun ⟨u, η⟩ => ?_
      simp only [Function.uncurry_apply_pair, norm_mul, norm_exp_two_pi_I_sum, one_mul]
      exact le_rfl
  rw [integral_integral_swap hint, Jσ, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  exact hyperplane_inversion hχ (sum_Dσ σ η)

/-- `∫ W_c(x) δ((x₁+⋯+x_c)/c) f_χ(x) dx = Σ_σ sgn(σ) ∫_{[-1/2,1/2]^c} χ(D_σ η) dη`. -/
theorem rhs_expand (hc : 0 < c) {χ : (Fin c → ℝ) → ℂ} (hχ : IsTest χ) :
    integralDeltaMean c (fun x => (W c x : ℂ) * fOf χ fun i => (x i : ℂ)) =
      ∑ σ : Equiv.Perm (Fin c), ((Equiv.Perm.sign σ : ℤ) : ℂ) * Jσ σ χ := by
  obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
  show ((m + 1 : ℕ) : ℂ) * integralDeltaSum (m + 1) _ = _
  rw [integralDeltaSum_succ]
  have hf : Integrable fun u : Fin m → ℝ => fOf χ (fun j => (hypPt u j : ℂ)) :=
    integrable_fOf_hypPt hχ
  have hxu := continuous_hypPt (m := m)
  have hK : ∀ σ : Equiv.Perm (Fin (m + 1)), Integrable fun u : Fin m → ℝ =>
      (∏ i, ((Real.sinc (Real.pi * (hypPt u (σ i) - hypPt u i)) : ℝ) : ℂ)) *
        fOf χ (fun j => (hypPt u j : ℂ)) := by
    intro σ
    refine hf.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun u => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := Real.continuous_sinc
      fun_prop
    · rw [norm_prod]
      refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sinc_le_one _
  simp_rw [W_eq_sum, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun σ _ => (hK σ).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, mul_left_comm, rhs_term_eq hχ σ]

end TwistedCorrelations.Proof.RS41
