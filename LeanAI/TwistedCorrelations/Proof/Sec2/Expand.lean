/-
  Section 2 of the paper: the expansion of the product in Lemma 2.2 over the labelled
  partitions `Π*_n` (the display after the proof of Lemma 2.2).
-/
import LeanAI.TwistedCorrelations.Proof.ExplicitFormula

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Expand2

/-! ### Continuity of `g_T` and of the kernels -/

theorem norm_exp_neg_I_mul (r x : ℝ) : ‖Complex.exp (-(Complex.I * r * x))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `g_T` is continuous, for every `g` and `T`, with no growth estimate for `gammaR`: if
`r ↦ h(r) gammaR(Tr)` is integrable this is dominated convergence; otherwise every integral in
the definition of `g_T` is `0` in Lean. -/
theorem continuous_gT (T : ℝ) (g : ℝ → ℂ) : Continuous (gT T g) := by
  set G : ℝ → ℂ := fun r => hOf g r * gammaR (T * r) with hG_def
  have hgT : gT T g = fun x : ℝ => (1 / (2 * Real.pi) : ℂ) *
      ∫ r : ℝ, G r * Complex.exp (-(Complex.I * r * x)) := rfl
  rw [hgT]
  refine continuous_const.mul ?_
  by_cases hG : Integrable G
  · refine continuous_of_dominated (bound := fun r => ‖G r‖) (fun x => ?_) (fun x => ?_)
      hG.norm ?_
    · exact hG.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun r : ℝ => Complex.exp (-(Complex.I * r * x))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun r => by rw [norm_mul, norm_exp_neg_I_mul, mul_one]
    · exact Filter.Eventually.of_forall fun r => by fun_prop
  · have h0 : ∀ x : ℝ, ∫ r : ℝ, G r * Complex.exp (-(Complex.I * r * x)) = 0 := by
      intro x
      refine integral_undef fun hI => hG ?_
      have hGe : G = fun r => (G r * Complex.exp (-(Complex.I * r * x))) *
          Complex.exp (Complex.I * r * x) := by
        funext r
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      refine hI.congr' ?_ (Filter.Eventually.of_forall fun r => ?_)
      · rw [hGe]
        exact hI.aestronglyMeasurable.mul
          (by fun_prop : Continuous fun r : ℝ => Complex.exp (Complex.I * r * x)).aestronglyMeasurable
      · rw [norm_mul, norm_exp_neg_I_mul, mul_one]
    simp_rw [h0]
    exact continuous_const

theorem continuous_kern {g : ℝ → ℂ} (hg : Continuous g) (T : ℝ) (k : Kind) (m : ℕ) :
    Continuous (kern T g k m) := by
  cases k
  · show Continuous fun ξ : ℝ => g (ξ * T * Real.log T + T * Real.log m)
    fun_prop
  · show Continuous fun ξ : ℝ => g (ξ * T * Real.log T - T * Real.log m)
    fun_prop
  · show Continuous fun ξ : ℝ => gT T g (ξ * T * Real.log T)
    exact (continuous_gT T g).comp (by fun_prop)

/-! ### Integrals over the hyperplane `Σ ξ + L = 0` -/

/-- The point `ξ = (-L - Σ u, u)` of the hyperplane `ξ₁ + ⋯ + ξₙ + L = 0`. -/
def hyp {k : ℕ} (L : ℝ) (u : Fin k → ℝ) : Fin (k + 1) → ℝ := Fin.cons (-L - ∑ i, u i) u

theorem continuous_hyp {k : ℕ} (L : ℝ) : Continuous (hyp (k := k) L) :=
  Continuous.finCons (by fun_prop) continuous_id

theorem intDelta_succ {k : ℕ} (L : ℝ) (F : (Fin (k + 1) → ℝ) → ℂ) :
    intDelta (k + 1) L F = ∫ u : Fin k → ℝ, F (hyp L u) := rfl

/-- A continuous function supported in `K(σ)` is integrable on the hyperplane. -/
theorem integrable_hyp {k : ℕ} {L σ : ℝ} {Φ : (Fin (k + 1) → ℝ) → ℂ} (hΦ : Continuous Φ)
    (hs : ∀ ξ, Φ ξ ≠ 0 → ∑ j, |ξ j| ≤ σ) :
    Integrable fun u : Fin k → ℝ => Φ (hyp L u) := by
  have hc : Continuous fun u : Fin k → ℝ => Φ (hyp L u) := hΦ.comp (continuous_hyp L)
  refine hc.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (K := Set.univ.pi fun _ => Set.Icc (-σ) σ)
    (isCompact_univ_pi fun _ => isCompact_Icc) fun u hu => ?_
  by_contra h
  apply hu
  have h1 := hs _ h
  rw [Fin.sum_univ_succ] at h1
  simp only [hyp, Fin.cons_zero, Fin.cons_succ] at h1
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i
  have h2 : |u i| ≤ ∑ i, |u i| :=
    Finset.single_le_sum (f := fun i => |u i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 := abs_nonneg (-L - ∑ i, u i)
  exact abs_le.1 (by linarith)

/-- `∫ δ(Σ ξ + L)` is linear on functions that are integrable on the hyperplane. -/
theorem intDelta_sum {k : ℕ} {ι : Type*} (s : Finset ι) (L : ℝ) (c : ι → ℂ)
    (F : ι → (Fin (k + 1) → ℝ) → ℂ) (hF : ∀ i ∈ s, Integrable fun u => F i (hyp L u)) :
    intDelta (k + 1) L (fun ξ => ∑ i ∈ s, c i * F i ξ) =
      ∑ i ∈ s, c i * intDelta (k + 1) L (F i) := by
  simp only [intDelta_succ]
  rw [integral_finsetSum s fun i hi => (hF i hi).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem intDelta_zero_fun {k : ℕ} (L : ℝ) : intDelta (k + 1) L (fun _ => 0) = 0 := by
  simp [intDelta_succ]

/-! ### The support of the prime sums -/

/-- For `|x| ≤ σ`, `g(x T log T ± T log m)` vanishes once `m > exp((R + σ T log T)/T)`, if
`g` vanishes outside `[-R, R]`. -/
theorem kern_eq_zero {g : ℝ → ℂ} {R : ℝ} (hR : ∀ x, g x ≠ 0 → |x| ≤ R) {T σ x : ℝ}
    (hT : 1 < T) (hx : |x| ≤ σ) {k : Kind} (hk : k ≠ Kind.zero) {m : ℕ}
    (hm : Real.exp ((R + σ * T * Real.log T) / T) < m) : kern T g k m x = 0 := by
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hm0 : (0 : ℝ) < m := (Real.exp_pos _).trans hm
  have h1 : (R + σ * T * Real.log T) / T < Real.log m := (Real.lt_log_iff_exp_lt hm0).2 hm
  have h2 : R + σ * T * Real.log T < T * Real.log m := by
    rw [div_lt_iff₀ hT0] at h1; linarith
  have h3 : |x * T * Real.log T| ≤ σ * T * Real.log T := by
    rw [abs_mul, abs_mul, abs_of_pos hT0, abs_of_pos hlog]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hT0.le) hlog.le
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  cases k with
  | plus =>
    by_contra h
    change g (x * T * Real.log T + T * Real.log m) ≠ 0 at h
    obtain ⟨h6, h7⟩ := abs_le.1 (hR _ h)
    linarith
  | minus =>
    by_contra h
    change g (x * T * Real.log T - T * Real.log m) ≠ 0 at h
    obtain ⟨h6, h7⟩ := abs_le.1 (hR _ h)
    linarith
  | zero => exact absurd rfl hk

/-- A common bound `R` for the supports of finitely many functions with compact support. -/
theorem exists_supp_bound {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : ∀ j, HasCompactSupport (g j)) :
    ∃ R : ℝ, ∀ j x, g j x ≠ 0 → |x| ≤ R := by
  choose r hr using fun j => (hg j).isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨∑ j, |r j|, fun j x hx => ?_⟩
  have h1 := hr j (subset_tsupport _ hx)
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at h1
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |r j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)))

/-! ### The expansion -/

/-- The sign of a label: `-1` for `±`, `1` for `0`. -/
def sgn : Kind → ℂ
  | .plus => -1
  | .minus => -1
  | .zero => 1

theorem sum_kind (f : Kind → ℂ) : ∑ k, f k = f .plus + f .minus + f .zero := by
  rw [show (Finset.univ : Finset Kind) = {Kind.plus, Kind.minus, Kind.zero} from rfl]
  simp [add_assoc]

theorem prod_sgn {n : ℕ} (S : Fin n → Kind) : ∏ j, sgn (S j) = (-1 : ℂ) ^ numS S := by
  have h : ∀ k, sgn k = if k ≠ Kind.zero then -1 else 1 := by
    intro k; cases k <;> simp [sgn]
  simp_rw [h]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, numS]

/-- The integrand of `A_𝒮(m)`. -/
def Fk {n : ℕ} (T : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) (S : Fin n → Kind)
    (m : Fin n → ℕ) (ξ : Fin n → ℝ) : ℂ :=
  ψ ξ * ∏ j, kern T (g j) (S j) (m j) (ξ j)

theorem A_eq {n : ℕ} (T q : ℝ) (ψ : (Fin n → ℝ) → ℂ) (g : Fin n → ℝ → ℂ) (S : Fin n → Kind)
    (m : Fin n → ℕ) : A T q ψ g S m = (T : ℂ) ^ n * intDelta n (L T q) (Fk T ψ g S m) := rfl

theorem continuous_Fk {n : ℕ} {T : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hψ : Continuous ψ)
    {g : Fin n → ℝ → ℂ} (hg : ∀ j, Continuous (g j)) (S : Fin n → Kind) (m : Fin n → ℕ) :
    Continuous (Fk T ψ g S m) :=
  hψ.mul (continuous_finsetProd _ fun j _ =>
    (continuous_kern (hg j) T (S j) (m j)).comp (continuous_apply j))

theorem continuous_of_tame {n : ℕ} {M : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hψ : Tame M ψ) :
    Continuous ψ :=
  (LipschitzWith.of_dist_le' (K := M) fun x y => by
    rw [dist_eq_norm]; exact hψ.2 x y).continuous

/-- The integrand of `A_𝒮(m)` is integrable on the hyperplane. -/
theorem integrable_Fk {k : ℕ} {T L σ M : ℝ} {ψ : (Fin (k + 1) → ℝ) → ℂ} (hψ : Tame M ψ)
    (hs : SuppIn σ ψ) {g : Fin (k + 1) → ℝ → ℂ} (hg : ∀ j, Continuous (g j))
    (S : Fin (k + 1) → Kind) (m : Fin (k + 1) → ℕ) :
    Integrable fun u => Fk T ψ g S m (hyp L u) :=
  integrable_hyp (continuous_Fk (continuous_of_tame hψ) hg S m) fun ξ h =>
    hs ξ fun h0 => h (by simp [Fk, h0])

/-- The bound `B` on the `m_j` that contribute: the `m_j ≤ B + 1`. -/
def bound (T σ R : ℝ) : ℕ := ⌊Real.exp ((R + σ * T * Real.log T) / T)⌋₊

theorem exp_lt_of_notMem_range {T σ R : ℝ} {m : ℕ} (hm : m ∉ Finset.range (bound T σ R + 2)) :
    Real.exp ((R + σ * T * Real.log T) / T) < m := by
  rw [Finset.mem_range, not_lt] at hm
  exact Nat.lt_of_floor_lt (by unfold bound at hm; omega)

theorem one_mem_range (B : ℕ) : 1 ∈ Finset.range (B + 2) := by
  simp

/-- Outside the finite set `{m : m_j ≤ B + 1}`, the terms of `Σ_m wt_𝒮(m) A_𝒮(m)` vanish. -/
theorem wt_mul_A_eq_zero {n : ℕ} {g : Fin n → ℝ → ℂ} {R : ℝ}
    (hR : ∀ j x, g j x ≠ 0 → |x| ≤ R) {T q σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ}
    (hs : SuppIn σ ψ) (S : Fin n → Kind) {m : Fin n → ℕ}
    (hm : m ∉ Fintype.piFinset fun _ => Finset.range (bound T σ R + 2)) :
    wt S m * A T q ψ g S m = 0 := by
  rw [Fintype.mem_piFinset, not_forall] at hm
  obtain ⟨j, hj⟩ := hm
  by_cases hSj : S j = Kind.zero
  · have hw : wt S m = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hSj]
      have : m j ≠ 1 := fun h => hj (h ▸ one_mem_range _)
      simp [wt1, this]
    rw [hw, zero_mul]
  · have hF : Fk T ψ g S m = fun _ => 0 := by
      funext ξ
      by_cases hψ : ψ ξ = 0
      · simp [Fk, hψ]
      · have hξ : |ξ j| ≤ σ := (Finset.single_le_sum (f := fun i => |ξ i|)
          (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (hs ξ hψ)
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
        exact kern_eq_zero (hR j) hT hξ hSj (exp_lt_of_notMem_range hj)
    rw [A_eq, hF]
    cases n with
    | zero => exact j.elim0
    | succ k => rw [intDelta_zero_fun, mul_zero, mul_zero]

/-- `S^±` and `g_T` as finite sums over `m ≤ B + 1`, for `|x| ≤ σ`. -/
theorem factor_eq {g : ℝ → ℂ} {R : ℝ} (hR : ∀ x, g x ≠ 0 → |x| ≤ R) {T σ x : ℝ} (hT : 1 < T)
    (hx : |x| ≤ σ) :
    gT T g (x * T * Real.log T) + Splus T g x + Sminus T g x =
      ∑ κ, sgn κ * ∑ m ∈ Finset.range (bound T σ R + 2), wt1 κ m * kern T g κ m x := by
  rw [sum_kind]
  have hp : Splus T g x =
      -∑ m ∈ Finset.range (bound T σ R + 2), wt1 Kind.plus m * kern T g Kind.plus m x := by
    unfold Splus
    congr 1
    exact tsum_eq_sum fun m hm => by
      rw [show ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * g (x * T * Real.log T + T * Real.log m) =
        wt1 Kind.plus m * kern T g Kind.plus m x from rfl,
        kern_eq_zero hR hT hx (by decide) (exp_lt_of_notMem_range hm), mul_zero]
  have hmi : Sminus T g x =
      -∑ m ∈ Finset.range (bound T σ R + 2), wt1 Kind.minus m * kern T g Kind.minus m x := by
    unfold Sminus
    congr 1
    exact tsum_eq_sum fun m hm => by
      rw [show ((vonMangoldt m / Real.sqrt m : ℝ) : ℂ) * g (x * T * Real.log T - T * Real.log m) =
        wt1 Kind.minus m * kern T g Kind.minus m x from rfl,
        kern_eq_zero hR hT hx (by decide) (exp_lt_of_notMem_range hm), mul_zero]
  have hz : ∑ m ∈ Finset.range (bound T σ R + 2), wt1 Kind.zero m * kern T g Kind.zero m x =
      gT T g (x * T * Real.log T) := by
    simp only [wt1, kern, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ 1, ite_eq_left (one_mem_range _)]
  rw [hp, hmi, hz]
  simp only [sgn]
  ring

/-- The pointwise expansion of the integrand of `Cnopol`. -/
theorem integrand_eq {n : ℕ} {g : Fin n → ℝ → ℂ} {R : ℝ} (hR : ∀ j x, g j x ≠ 0 → |x| ≤ R)
    {T σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ) (ξ : Fin n → ℝ) :
    ψ ξ * ∏ j, (gT T (g j) (ξ j * T * Real.log T) + Splus T (g j) (ξ j) +
        Sminus T (g j) (ξ j)) =
      ∑ S : Fin n → Kind, (-1 : ℂ) ^ numS S *
        ∑ m ∈ Fintype.piFinset (fun _ => Finset.range (bound T σ R + 2)),
          wt S m * Fk T ψ g S m ξ := by
  by_cases hψ : ψ ξ = 0
  · simp [Fk, hψ]
  have hξ : ∀ j, |ξ j| ≤ σ := fun j => (Finset.single_le_sum (f := fun i => |ξ i|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (hs ξ hψ)
  simp_rw [factor_eq (hR _) hT (hξ _)]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_mul_distrib, prod_sgn, Finset.prod_univ_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.prod_mul_distrib, Fk, wt]
  ring

end Expand2

-- `hq` is not needed: the identity holds for every value of `L T q`.
open Expand2 in
set_option linter.unusedVariables false in
/-- The expansion of the product in Lemma 2.2 over `Π*_n`: the display after its proof. -/
theorem Cnopol_eq_Csum {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g)
    {T q : ℝ} (hT : 1 < T) (hq : 1 ≤ q) {σ M : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hψ : Tame M ψ)
    (hs : SuppIn σ ψ) :
    Cnopol T q ψ g = Csum T q ψ g := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨R, hR⟩ := exists_supp_bound fun j => (hg j).2
  have hgc : ∀ j, Continuous (g j) := fun j => (hg j).1.continuous
  have hint : ∀ S m, Integrable fun u => Fk T ψ g S m (hyp (L T q) u) :=
    fun S m => integrable_Fk hψ hs hgc S m
  unfold Cnopol Csum
  simp_rw [integrand_eq hR hT hs]
  rw [intDelta_sum _ _ _ _ fun S _ =>
    integrable_finsetSum _ fun m _ => (hint S m).const_mul (wt S m)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [intDelta_sum _ _ _ _ fun m _ => hint S m,
    tsum_eq_sum fun m hm => wt_mul_A_eq_zero hR hT hs S hm, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [A_eq]
  ring

end TwistedCorrelations.Proof
