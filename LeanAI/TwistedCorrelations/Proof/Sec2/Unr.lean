/-
  Section 2 of the paper: the unrestricted correlation `C_n^{(q)}(f,T)`, its absolute
  convergence, and its form (30mar.3).

  Proof.  Write `ρ = 1/2 + iγ`; since `0 < Re ρ < 1`, `|Im γ| < 1/2` (`abs_im_γ_lt`).
  * By the explicit formula at `ξ = 0`, `Σ_γ |h(γ/T)| < ∞` (`summable_norm_hOf`).
  * Substituting `ξ = w + L/n` in the integral `f` (30mar.1) moves it to the hyperplane
    `Σ w = -L`, and the twist `q^{iΣγ/n}` cancels (`corrTerm_eq`):
    `corrTerm(γ) = ∫ φ^{(q)}(w) δ(Σ w + L) ∏_j h_j(γ_j/T) T^{-iγ_j w_j} dw`.
  * On the hyperplane, `|T^{-iγ_j w_j}| ≤ T^{|w_j|/2}`, so the integrand is bounded by
    `B(w) ∏_j |h_j(γ_j/T)|` with `B` continuous with compact support (`norm_G_le`); hence
    `|corrTerm(γ)| ≤ C ∏_j |h_j(γ_j/T)|` (`norm_corrTerm_le`), which gives `summable_unr`.
  * The same bound justifies exchanging `Σ_z` and `∫` (`integral_tsum_of_summable_integral_norm`;
    `ZeroIndex` is countable since each window of ordinates contains finitely many zeros), and
    `Σ_z ∏_j a_j(z_j) = ∏_j Σ_z a_j(z)` (`tsum_prod_eq`), which gives (30mar.3).
-/
import LeanAI.TwistedCorrelations.Proof.ExplicitFormula

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof

namespace Unr

/-! ### The list of zeros -/

/-- The nontrivial zeros form a countable set: each window `k < Im ρ ≤ k + 1` is finite. -/
theorem countable_nontrivialZeros : nontrivialZeros.Countable := by
  have h : nontrivialZeros ⊆ ⋃ k : ℤ, Zeta23.zerosIn k (k + 1) := by
    intro ρ hρ
    refine Set.mem_iUnion.2 ⟨⌈ρ.im⌉ - 1, hρ, ?_, ?_⟩
    · push_cast; linarith [Int.ceil_lt_add_one ρ.im]
    · push_cast; linarith [Int.le_ceil ρ.im]
  exact (Set.countable_iUnion fun k => (Zeta23.zerosIn_finite _ _).countable).mono h

/-- The list of zeros is countable. -/
instance countable_zeroIndex : Countable ZeroIndex := by
  have : Countable nontrivialZeros := countable_nontrivialZeros.to_subtype
  unfold ZeroIndex
  infer_instance

/-- `Im γ = 1/2 - Re ρ`. -/
theorem im_γ (z : ZeroIndex) : z.γ.im = 1 / 2 - (z.1 : ℂ).re := by
  simp [ZeroIndex.γ, Complex.div_I]

/-- `|Im γ| < 1/2`, since `0 < Re ρ < 1`. -/
theorem abs_im_γ_lt (z : ZeroIndex) : |z.γ.im| < 1 / 2 := by
  obtain ⟨-, h0, h1⟩ := z.1.2
  rw [im_γ, abs_lt]
  constructor <;> linarith

theorem abs_im_γ_le (z : ZeroIndex) : |z.γ.im| ≤ 1 / 2 := (abs_im_γ_lt z).le

/-- `Σ_γ |h(γ/T)| < ∞`: the explicit formula at `ξ = 0`. -/
theorem summable_norm_hOf {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {T : ℝ} (hT : 1 < T) : Summable fun z : ZeroIndex => ‖hOf g (z.γ / T)‖ := by
  have h := (explicitFormula hg hgc hT 0).1
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
    mul_one] at h
  exact h.norm

/-! ### Products of summable families -/

/-- A product of summable non-negative families is summable over `Fin n → ι`. -/
theorem summable_prod_of_nonneg {ι : Type*} : ∀ {n : ℕ} (f : Fin n → ι → ℝ),
    (∀ j w, 0 ≤ f j w) → (∀ j, Summable (f j)) →
      Summable fun z : Fin n → ι => ∏ j, f j (z j)
  | 0, _, _, _ => Summable.of_finite
  | n + 1, f, h0, hs => by
    have ih := summable_prod_of_nonneg (fun j => f j.succ) (fun j w => h0 _ w) (fun j => hs _)
    have hp := (hs 0).mul_of_nonneg ih (fun w => h0 0 w)
      (fun z => Finset.prod_nonneg fun j _ => h0 _ _)
    rw [← (Fin.consEquiv fun _ => ι).summable_iff]
    refine hp.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-- `Σ_{z : Fin n → ι} ∏_j a_j(z_j) = ∏_j Σ_w a_j(w)` for absolutely summable families. -/
theorem tsum_prod_eq {ι : Type*} : ∀ {n : ℕ} (a : Fin n → ι → ℂ),
    (∀ j, Summable fun w => ‖a j w‖) →
      ∑' z : Fin n → ι, ∏ j, a j (z j) = ∏ j, ∑' w, a j w
  | 0, a, _ => by simp
  | n + 1, a, hs => by
    have ih := tsum_prod_eq (fun j => a j.succ) (fun j => hs _)
    have hn : Summable fun z : Fin n → ι => ‖∏ j, a j.succ (z j)‖ := by
      simp_rw [norm_prod]
      exact summable_prod_of_nonneg (fun j w => ‖a j.succ w‖) (fun _ _ => norm_nonneg _)
        (fun j => hs _)
    rw [Fin.prod_univ_succ, ← ih, tsum_mul_tsum_of_summable_norm (hs 0) hn,
      ← (Fin.consEquiv fun _ => ι).tsum_eq]
    congr 1
    funext p
    simp [Fin.consEquiv, Fin.prod_univ_succ]

/-! ### The hyperplane `Σ ξ = -L` -/

variable {m : ℕ}

/-- The parametrisation `u ↦ (-L - Σ u, u)` of the hyperplane `Σ ξ = -L`. -/
def emb (L : ℝ) (u : Fin m → ℝ) : Fin (m + 1) → ℝ := Fin.cons (-L - ∑ i, u i) u

theorem continuous_emb (L : ℝ) : Continuous (emb (m := m) L) := by
  unfold emb
  exact Continuous.finCons (by fun_prop) continuous_id

theorem hasCompactSupport_comp_emb {F : (Fin (m + 1) → ℝ) → ℂ} (hF : HasCompactSupport F)
    (L : ℝ) : HasCompactSupport fun u => F (emb L u) := by
  refine HasCompactSupport.intro
    (hF.isCompact.image (continuous_pi fun i => continuous_apply i.succ)) fun u hu => ?_
  by_contra h
  exact hu ⟨emb L u, subset_tsupport _ h, by funext i; simp [emb]⟩

/-- `∫ F(ξ) δ(Σ ξ) dξ = ∫ F(w + L/n) δ(Σ w + L) dw`; a copy of
`P63.Expand.integralDeltaSum_eq_intDelta`, to keep this file's imports small. -/
theorem integralDeltaSum_eq_intDelta (F : (Fin (m + 1) → ℝ) → ℂ) (L : ℝ) :
    integralDeltaSum (m + 1) F =
      intDelta (m + 1) L fun w => F fun j => w j + L / ((m + 1 : ℕ) : ℝ) := by
  simp only [integralDeltaSum, intDelta]
  rw [← integral_add_right_eq_self (fun u : Fin m → ℝ => F (Fin.cons (-∑ i, u i) u))
    (fun _ => L / ((m + 1 : ℕ) : ℝ))]
  congr 1
  funext u
  congr 1
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  · simp only [Fin.cons_succ, Pi.add_apply]

/-! ### The summand `h(γ/T) T^{-iγξ}` -/

/-- The summand `h(γ/T) T^{-iγξ}` of `Zsum`. -/
def zs (T : ℝ) (g : ℝ → ℂ) (γ : ℂ) (ξ : ℝ) : ℂ :=
  hOf g (γ / T) * Complex.exp (-(Complex.I * γ * ((ξ * Real.log T : ℝ) : ℂ)))

theorem Zsum_eq (T : ℝ) (g : ℝ → ℂ) (ξ : ℝ) : Zsum T g ξ = ∑' z : ZeroIndex, zs T g z.γ ξ := rfl

/-- `|T^{-iγξ}| ≤ T^{|ξ|/2}` for `|Im γ| ≤ 1/2`. -/
theorem norm_exp_le {T : ℝ} (hT : 1 ≤ T) {γ : ℂ} (hγ : |γ.im| ≤ 1 / 2) (ξ : ℝ) :
    ‖Complex.exp (-(Complex.I * γ * ((ξ * Real.log T : ℝ) : ℂ)))‖ ≤
      Real.exp (|ξ| * Real.log T / 2) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (-(Complex.I * γ * ((ξ * Real.log T : ℝ) : ℂ))).re = γ.im * (ξ * Real.log T) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have hl : 0 ≤ Real.log T := Real.log_nonneg hT
  calc γ.im * (ξ * Real.log T) ≤ |γ.im * (ξ * Real.log T)| := le_abs_self _
    _ = |γ.im| * (|ξ| * Real.log T) := by rw [abs_mul, abs_mul, abs_of_nonneg hl]
    _ ≤ 1 / 2 * (|ξ| * Real.log T) := by gcongr
    _ = |ξ| * Real.log T / 2 := by ring

theorem norm_zs_le {T : ℝ} (hT : 1 ≤ T) (g : ℝ → ℂ) {γ : ℂ} (hγ : |γ.im| ≤ 1 / 2) (ξ : ℝ) :
    ‖zs T g γ ξ‖ ≤ ‖hOf g (γ / T)‖ * Real.exp (|ξ| * Real.log T / 2) := by
  rw [zs, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_le hT hγ ξ) (norm_nonneg _)

/-- `Σ_γ |h(γ/T) T^{-iγξ}| < ∞`. -/
theorem summable_norm_zs {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {T : ℝ} (hT : 1 < T) (ξ : ℝ) : Summable fun z : ZeroIndex => ‖zs T g z.γ ξ‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun z => norm_zs_le hT.le g (abs_im_γ_le z) ξ)
    ((summable_norm_hOf hg hgc hT).mul_right _)

/-! ### (30mar.3) for a single tuple -/

/-- The exponentials: `q^{iΣγ/n} e(-⟨(log T/2π) γ, ξ + L/n⟩) = ∏_j T^{-iγ_j ξ_j}`. -/
theorem exp_eq {T : ℝ} (hT : 1 < T) (q : ℝ) (γ : Fin (m + 1) → ℂ) (ξ : Fin (m + 1) → ℝ) :
    Complex.exp (Real.log q * (Complex.I * (∑ j, γ j) / ((m + 1 : ℕ) : ℂ))) *
      Complex.exp (-(2 * Real.pi * Complex.I * ∑ j,
        ((Real.log T / (2 * Real.pi) : ℝ) : ℂ) * γ j *
          ((ξ j + L T q / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ))) =
      ∏ j, Complex.exp (-(Complex.I * γ j * ((ξ j * Real.log T : ℝ) : ℂ))) := by
  have hlog : (Real.log T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_pos hT).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rw [← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  simp only [L]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- `corrTerm(γ) = ∫ φ^{(q)}(ξ) δ(Σ ξ + L) ∏_j h_j(γ_j/T) T^{-iγ_j ξ_j} dξ`. -/
theorem corrTerm_eq (φ : (Fin (m + 1) → ℝ) → ℂ) (g : Fin (m + 1) → ℝ → ℂ) {T : ℝ} (hT : 1 < T)
    (q : ℝ) (γ : Fin (m + 1) → ℂ) :
    corrTerm T q φ g γ = intDelta (m + 1) (L T q) fun ξ =>
      phiShift T q φ ξ * ∏ j, zs T (g j) (γ j) (ξ j) := by
  rw [corrTerm, fOf, integralDeltaSum_eq_intDelta _ (L T q)]
  simp only [intDelta]
  rw [← integral_const_mul]
  congr 1
  funext u
  generalize (Fin.cons (-L T q - ∑ i, u i) u : Fin (m + 1) → ℝ) = ξ
  simp only [phiShift, zs, Finset.prod_mul_distrib]
  rw [← exp_eq hT q γ ξ]
  ring

/-! ### The bound on the integrand -/

/-- The integrand of `corrTerm_eq` on the hyperplane `Σ ξ = -L`. -/
def G (T q : ℝ) (φ : (Fin (m + 1) → ℝ) → ℂ) (g : Fin (m + 1) → ℝ → ℂ) (γ : Fin (m + 1) → ℂ)
    (u : Fin m → ℝ) : ℂ :=
  phiShift T q φ (emb (L T q) u) * ∏ j, zs T (g j) (γ j) (emb (L T q) u j)

/-- The bound `|φ^{(q)}(ξ)| ∏_j T^{|ξ_j|/2}` on the hyperplane `Σ ξ = -L`. -/
def B (T q : ℝ) (φ : (Fin (m + 1) → ℝ) → ℂ) (u : Fin m → ℝ) : ℝ :=
  ‖phiShift T q φ (emb (L T q) u)‖ * ∏ j, Real.exp (|emb (L T q) u j| * Real.log T / 2)

theorem corrTerm_eq_integral_G (φ : (Fin (m + 1) → ℝ) → ℂ) (g : Fin (m + 1) → ℝ → ℂ) {T : ℝ}
    (hT : 1 < T) (q : ℝ) (γ : Fin (m + 1) → ℂ) :
    corrTerm T q φ g γ = ∫ u, G T q φ g γ u :=
  corrTerm_eq φ g hT q γ

theorem continuous_phiShift {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T q : ℝ) :
    Continuous (phiShift T q φ) := by
  have := hφ.1.continuous
  unfold phiShift
  fun_prop

theorem hasCompactSupport_phiShift {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (T q : ℝ) :
    HasCompactSupport (phiShift T q φ) :=
  hφ.2.comp_homeomorph (Homeomorph.addRight (fun _ : Fin n => L T q / n))

theorem integrable_B {φ : (Fin (m + 1) → ℝ) → ℂ} (hφ : IsTest φ) (T q : ℝ) :
    Integrable (B T q φ) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · have hψ := continuous_phiShift hφ T q
    have he := continuous_emb (m := m) (L T q)
    unfold B
    fun_prop
  · exact ((hasCompactSupport_comp_emb (hasCompactSupport_phiShift hφ T q) _).norm).mul_right

theorem continuous_G {φ : (Fin (m + 1) → ℝ) → ℂ} (hφ : IsTest φ) (g : Fin (m + 1) → ℝ → ℂ)
    (T q : ℝ) (γ : Fin (m + 1) → ℂ) : Continuous (G T q φ g γ) := by
  have hψ := continuous_phiShift hφ T q
  have he := continuous_emb (m := m) (L T q)
  unfold G zs
  fun_prop

theorem norm_G_le {T : ℝ} (hT : 1 ≤ T) (q : ℝ) (φ : (Fin (m + 1) → ℝ) → ℂ)
    (g : Fin (m + 1) → ℝ → ℂ) {γ : Fin (m + 1) → ℂ} (hγ : ∀ j, |(γ j).im| ≤ 1 / 2)
    (u : Fin m → ℝ) : ‖G T q φ g γ u‖ ≤ B T q φ u * ∏ j, ‖hOf (g j) (γ j / T)‖ := by
  rw [G, B, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  gcongr with j
  exact (norm_zs_le hT _ (hγ j) _).trans_eq (mul_comm _ _)

theorem integrable_G {φ : (Fin (m + 1) → ℝ) → ℂ} (hφ : IsTest φ) (g : Fin (m + 1) → ℝ → ℂ)
    {T : ℝ} (hT : 1 ≤ T) (q : ℝ) {γ : Fin (m + 1) → ℂ} (hγ : ∀ j, |(γ j).im| ≤ 1 / 2) :
    Integrable (G T q φ g γ) :=
  Integrable.mono' ((integrable_B hφ T q).mul_const _)
    (continuous_G hφ g T q γ).aestronglyMeasurable (ae_of_all _ (norm_G_le hT q φ g hγ))

theorem integral_norm_G_le {φ : (Fin (m + 1) → ℝ) → ℂ} (hφ : IsTest φ) (g : Fin (m + 1) → ℝ → ℂ)
    {T : ℝ} (hT : 1 ≤ T) (q : ℝ) {γ : Fin (m + 1) → ℂ} (hγ : ∀ j, |(γ j).im| ≤ 1 / 2) :
    ∫ u, ‖G T q φ g γ u‖ ≤ (∫ u, B T q φ u) * ∏ j, ‖hOf (g j) (γ j / T)‖ := by
  rw [← integral_mul_const]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((integrable_B hφ T q).mul_const _) (ae_of_all _ (norm_G_le hT q φ g hγ))

/-- `|corrTerm(γ)| ≤ C ∏_j |h_j(γ_j/T)|` uniformly for `|Im γ_j| ≤ 1/2`. -/
theorem norm_corrTerm_le {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) (g : Fin n → ℝ → ℂ)
    {T : ℝ} (hT : 1 < T) (q : ℝ) : ∃ C, ∀ γ : Fin n → ℂ, (∀ j, |(γ j).im| ≤ 1 / 2) →
      ‖corrTerm T q φ g γ‖ ≤ C * ∏ j, ‖hOf (g j) (γ j / T)‖ := by
  rcases n with _ | m
  · refine ⟨‖corrTerm T q φ g Fin.elim0‖, fun γ _ => ?_⟩
    rw [Subsingleton.elim γ Fin.elim0]
    simp
  · refine ⟨∫ u, B T q φ u, fun γ hγ => ?_⟩
    rw [corrTerm_eq_integral_G φ g hT q γ, ← integral_mul_const]
    exact norm_integral_le_of_norm_le ((integrable_B hφ T q).mul_const _)
      (ae_of_all _ (norm_G_le hT.le q φ g hγ))

/-- `Σ_{z : Fin n → ZeroIndex} ∏_j |h_j(γ_{z_j}/T)| < ∞`. -/
theorem summable_prod_norm_hOf {n : ℕ} {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {T : ℝ}
    (hT : 1 < T) :
    Summable fun z : Fin n → ZeroIndex => ∏ j, ‖hOf (g j) ((z j).γ / T)‖ :=
  summable_prod_of_nonneg (fun j (w : ZeroIndex) => ‖hOf (g j) (w.γ / T)‖)
    (fun _ _ => norm_nonneg _) (fun j => summable_norm_hOf (hg j).1 (hg j).2 hT)

end Unr

-- `q > 0` is not needed: `L log T = log q` holds for every `q`.
set_option linter.unusedVariables false in
/-- The sum over all `n`-tuples of entries of the list of zeros converges absolutely. -/
theorem summable_unr {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ) {g : Fin n → ℝ → ℂ}
    (hg : AreWeights g) {T q : ℝ} (hT : 1 < T) (hq : 0 < q) :
    Summable fun z : Fin n → ZeroIndex => corrTerm T q φ g fun j => (z j).γ := by
  obtain ⟨C, hC⟩ := Unr.norm_corrTerm_le hφ g hT q
  exact Summable.of_norm_bounded ((Unr.summable_prod_norm_hOf hg hT).mul_left C)
    fun z => hC _ fun j => Unr.abs_im_γ_le (z j)

set_option linter.unusedVariables false in
/-- **(30mar.3)**: the unrestricted correlation is the integral of `φ^{(q)}` against the
product of the sums over zeros. -/
theorem Cunr_eq_Cpsi {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {T q : ℝ} (hT : 1 < T) (hq : 0 < q) :
    Cunr T q φ g = Cpsi T q (phiShift T q φ) g := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hγ : ∀ z : Fin (m + 1) → ZeroIndex, ∀ j, |(z j).γ.im| ≤ 1 / 2 :=
    fun z j => Unr.abs_im_γ_le _
  have hint : ∀ z : Fin (m + 1) → ZeroIndex, Integrable (Unr.G T q φ g fun j => (z j).γ) :=
    fun z => Unr.integrable_G hφ g hT.le q (hγ z)
  have hsum : Summable fun z : Fin (m + 1) → ZeroIndex =>
      ∫ u, ‖Unr.G T q φ g (fun j => (z j).γ) u‖ :=
    Summable.of_nonneg_of_le (fun z => integral_nonneg fun _ => norm_nonneg _)
      (fun z => Unr.integral_norm_G_le hφ g hT.le q (hγ z))
      ((Unr.summable_prod_norm_hOf hg hT).mul_left _)
  unfold Cunr
  simp_rw [Unr.corrTerm_eq_integral_G φ g hT q]
  rw [integral_tsum_of_summable_integral_norm hint hsum, Cpsi]
  simp only [intDelta]
  congr 1
  funext u
  simp only [Unr.G, tsum_mul_left]
  congr 1
  exact Unr.tsum_prod_eq (fun j (w : ZeroIndex) => Unr.zs T (g j) w.γ (Unr.emb (L T q) u j))
    (fun j => Unr.summable_norm_zs (hg j).1 (hg j).2 hT _)

end TwistedCorrelations.Proof
