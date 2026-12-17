/-
  The convergence clause `CorConvergence` of `Corollaries.lean`.

  The integral over `y` in `I_n^{(r)}` is the one of `Jgen` with `ψ = φ`, `τ = L = 0`
  (`intDelta n 0 = integralDeltaSum n`, `Sec6.CF.integralDeltaSum_eq_intDelta`), integrable by
  `Cor.integrable_std`; as a function of `x` it is `f_χ(x)` for the test function
  `χ = chiS (standard blocks) 0 φ` (`Cor.fOf_chiS_std`), and `f_χ W_c` is integrable on the
  hyperplane (`P52.Steps.dInt_fOf_mul_W`, with `P52.isTest_fiberInt`).  In `cor14Sum` (one block,
  `ns = Composition.single`, `compPoint = repPoint`, `∫` over `Fin 1 → ℝ` = `∫` over `ℝ`):
  `|e(·)| = 1`, and on the hyperplane `f(z) e(-cLy/n) = e(-Ly) f(z) q^{(z)}` with
  `f(z) q^{(z)} = ∫ φ^{(q)}(w) e(-⟨z,w⟩) δ(Σ w + L) dw` (`P63.Expand.fOf_mul_qPow`), which is the
  integrand of `Jgen` with `ψ = φ^{(q)}`, `τ = -L`.
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Phys

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof.Cor.IntegrableAux

/-- `|𝒞| = c` for the last `c` coordinates. -/
theorem card_stdC {n c : ℕ} (hc : c ≤ n) : (stdC n c).card = c := by
  let e : Fin c ↪ Fin n := ⟨fun i => ⟨n - c + i, by have := i.isLt; omega⟩, by
    intro i j h; have := congrArg Fin.val h; simp only at this; exact Fin.ext (by omega)⟩
  have : stdC n c = (Finset.univ : Finset (Fin c)).map e := by
    ext l
    rw [Finset.mem_map]
    simp only [stdC, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨⟨l - (n - c), by omega⟩, Fin.ext (show n - c + ((l : ℕ) - (n - c)) = l by omega)⟩
    · rintro ⟨i, rfl⟩
      show n - c ≤ n - c + (i : ℕ)
      omega
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For one block the point `compPoint` is `repPoint` (`CorChecks.compPoint_single'`). -/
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

/-- For `c ≥ 1`, `dy` is Lebesgue measure. -/
theorem compMeasure_of_ne {c : ℕ} (hc : c ≠ 0) (r : ℕ) : compMeasure c r = volume := by
  unfold compMeasure
  rw [volume_pi]
  congr 1; funext i; simp [hc]

theorem compMeasure_zero_one : compMeasure 0 1 = Measure.dirac 0 := by
  unfold compMeasure
  rw [← pi_dirac_zero]
  congr 1; funext i; simp [Fin.fin_one_eq_zero i]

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

/-- On `x₁ + ⋯ + x_c = 0`: `e(-Ly) q^{(z)} = e(-cLy/n)` for `z = (y^{(n-c)}, x)`, `q = p`. -/
theorem phase {n c : ℕ} (hn : 0 < n) (hc : c ≤ n) (T : ℝ) (p : ℕ) (y : ℝ)
    (x : Fin c → ℝ) (hx : ∑ i, x i = 0) :
    Complex.exp (2 * Real.pi * Complex.I * ((-L T p * y : ℝ) : ℂ))
        * qPow T (p : ℝ) (repPoint (n := n) y x)
      = Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * y / n) : ℝ) : ℂ)) := by
  have hs : ∑ l, ((repPoint (n := n) y x l : ℝ) : ℂ) = ((n : ℂ) - c) * y := by
    rw [← Complex.ofReal_sum, sum_repPoint hc, hx]
    push_cast [Nat.cast_sub hc]
    ring
  unfold qPow
  rw [hs, ← Complex.exp_add]
  congr 1
  unfold L
  by_cases hT : Real.log T = 0
  · simp [hT]
  · have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (Real.log T : ℂ) ≠ 0 := by exact_mod_cast hT
    push_cast
    field_simp
    ring

/-- `|e(r)| = 1`. -/
theorem norm_e (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- With `ψ = φ`, `τ = L = 0` the integrand of `Jgen` is `f(z)`. -/
theorem integrand_zero {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (z : Fin n → ℝ) (s : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * ((0 * s : ℝ) : ℂ)) *
        intDelta n 0 (fun w => φ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (z l : ℂ) * (w l : ℂ))))
      = fOf φ (fun l => (z l : ℂ)) := by
  rw [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, fOf,
    CFproof.integralDeltaSum_eq_intDelta]

/-- One block, `ψ = φ^{(p)}`, `τ = -L`: the integral over `y` in `Jgen`, on the hyperplane. -/
theorem inner_single {n c : ℕ} (hn : 0 < n) (h : 0 < n - c) (φ : (Fin n → ℝ) → ℂ) (T : ℝ)
    (p : ℕ) (x : Fin c → ℝ) (hx : ∑ i, x i = 0) :
    ∫ y, Complex.exp (2 * Real.pi * Complex.I * ((-L T p * ∑ i, y i : ℝ) : ℂ)) *
        intDelta n (L T p) (fun w => phiShift T p φ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint (Composition.single (n - c) h) y x l : ℂ) * (w l : ℂ))))
        ∂(compMeasure c (Composition.single (n - c) h).length)
      = if c = 0 then fOf φ (fun _ => 0)
        else ∫ t : ℝ, fOf φ (fun l => (repPoint t x l : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * t / n) : ℝ) : ℂ)) := by
  have hy : ∀ y : Fin (Composition.single (n - c) h).length → ℝ,
      ∑ i, y i = y ⟨0, by simp⟩ := by
    intro y
    refine Finset.sum_eq_single _ (fun b _ hb => absurd (Fin.ext ?_) hb)
      (fun h' => absurd (Finset.mem_univ _) h')
    have := b.isLt
    simp only [Composition.single_length, Nat.lt_one_iff] at this
    exact this
  set G : ℝ → ℂ := fun t => fOf φ (fun l => (repPoint t x l : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * t / n) : ℝ) : ℂ)) with hGdef
  have hG : ∀ y : Fin (Composition.single (n - c) h).length → ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((-L T p * ∑ i, y i : ℝ) : ℂ)) *
        intDelta n (L T p) (fun w => phiShift T p φ w * Complex.exp (-(2 * Real.pi * Complex.I *
          ∑ l, (compPoint (Composition.single (n - c) h) y x l : ℂ) * (w l : ℂ))))
      = G (y ⟨0, by simp⟩) := by
    intro y
    rw [hGdef, hy, compPoint_single' h, ← P63.Expand.fOf_mul_qPow hn, mul_left_comm,
      phase hn (by omega) T p _ x hx]
  rw [integral_congr_ae (Filter.Eventually.of_forall hG),
    integral_compMeasure_one (Composition.single_length h) G]
  split_ifs with hc0
  · subst hc0
    have hr : ∀ l : Fin n, repPoint (0 : ℝ) x l = 0 := by
      intro l; unfold repPoint; rw [dite_eq_left (by omega)]
    simp [hGdef, hr]
  · rfl

/-- One block: integrability over `y ∈ ℝ¹`, for `c ≥ 1`. -/
theorem integrable_compMeasure_one {c k : ℕ} (hk : k = 1) (hc : c ≠ 0) (G : ℝ → ℂ) :
    Integrable (fun y : Fin k → ℝ => G (y ⟨0, by omega⟩)) (compMeasure c k) ↔ Integrable G := by
  subst hk
  rw [compMeasure_of_ne hc]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _)

/-- The function `f(z(y, x))` of `y` is integrable for one block (via `integrable_std`). -/
theorem integrable_rep {n c : ℕ} (hn : 0 < n) (hc0 : 0 < c) (hcn : c < n)
    {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (x : Fin c → ℝ) :
    Integrable fun y : ℝ => fOf φ (fun l => (repPoint y x l : ℂ)) := by
  have h : 0 < n - c := by omega
  have hi := integrable_std hn hφ (Composition.single (n - c) h) (card_stdC hcn.le) 0 0 x
  refine (integrable_compMeasure_one (Composition.single_length h) hc0.ne'
    (fun y : ℝ => fOf φ (fun l => (repPoint y x l : ℂ)))).1 ?_
  refine hi.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integrand_zero, compPoint_single' h]

end TwistedCorrelations.Proof.Cor.IntegrableAux

namespace TwistedCorrelations.Proof

/-- The convergence of the integrals in Corollaries 1.3 and 1.4. -/
theorem corConvergence : CorConvergence := by
  open Cor Cor.IntegrableAux in
  intro n hn φ hφ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the integral over `y` in `I_n^{(r)}`
    intro c hc ns x
    refine (integrable_std hn hφ ns (card_stdC hc) 0 0 x).congr
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [integrand_zero]
  · -- the integral over `x` in `I_n^{(r)}`
    intro m hm ns
    have hc' := card_stdC hm
    have hd := P52.Steps.dInt_fOf_mul_W (isTest_chiS_std hφ ns hc' 0)
    refine Integrable.congr hd (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [fOf_chiS_std hn hφ ns hc' 0 0 (by simp)]
    simp only [integrand_zero]
    rfl
  · -- the integral over `y` in `cor14Sum`
    intro T p c hc0 hcn x
    refine (integrable_rep hn hc0 hcn hφ x).mul_bdd (c := 1) ?_
      (Filter.Eventually.of_forall fun y => (norm_e _).le)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · -- the integral over `x` in `cor14Sum`
    intro T p m hm
    have h : 0 < n - (m + 1) := by omega
    have hc' := card_stdC (n := n) (c := m + 1) hm.le
    have hψ := P52.isTest_phiShift hφ T (p : ℝ)
    have hd := P52.Steps.dInt_fOf_mul_W
      (isTest_chiS_std hψ (Composition.single (n - (m + 1)) h) hc' (-L T p))
    refine Integrable.congr hd (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have hx : ∑ i, RS41.hypPt u i = 0 := by simp [RS41.hypPt, Fin.sum_cons]
    rw [fOf_chiS_std hn hψ _ hc' (-L T p) (L T p) (by rw [Composition.single_length]; simp),
      inner_single hn h φ T p _ hx, ite_eq_right (Nat.succ_ne_zero m)]
    rfl

end TwistedCorrelations.Proof
