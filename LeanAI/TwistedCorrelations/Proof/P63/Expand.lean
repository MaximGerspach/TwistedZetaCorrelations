/-
  Expanding the integrand of `f_c^{(q)}`: the Dirichlet convolutions `⁎ Λ_{y_A}(a)`,
  `⁎ Λ_{-y_B}(b)` as finite sums over the factorisations, and
  `f(z) q^{(z)} = ∫_{Σ w = -L} φ^{(q)}(w) e(-⟨z, w⟩) dw` (the change of variables
  `ξ_j = w_j + L/n` in the proof of the paper).
-/
import LeanAI.TwistedCorrelations.Proof.P63.Defs

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.P63

open RS41 P52

variable {n : ℕ}

namespace Expand

/-! ## The factorisations `m ∈ mSet k S` -/

theorem pos_of_mem_mSet {k : ℕ} {S : Finset (Finset (Fin n))} {m : S → ℕ}
    (hm : m ∈ mSet k S) (P : S) : 0 < m P := by
  unfold mSet at hm
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hm
  exact Nat.pos_of_mem_divisors (hm.1 P)

theorem prod_of_mem_mSet {k : ℕ} {S : Finset (Finset (Fin n))} {m : S → ℕ}
    (hm : m ∈ mSet k S) : ∏ P, m P = k :=
  (Finset.mem_filter.1 hm).2

/-- `Σ_P log m_P = log k` for a factorisation `m` of `k`. -/
theorem sum_log_of_mem_mSet {k : ℕ} {S : Finset (Finset (Fin n))} {m : S → ℕ}
    (hm : m ∈ mSet k S) : ∑ P, Real.log (m P) = Real.log k := by
  rw [← Real.log_prod fun P _ => by exact_mod_cast (pos_of_mem_mSet hm P).ne', ← Nat.cast_prod,
    prod_of_mem_mSet hm]

/-! ## The Dirichlet convolutions -/

/-- `Λ_y(m) = -(Λ(m)/log T) e(y · (-log m / log T))` for `m > 0`. -/
theorem LambdaY_eq (T y : ℝ) {m : ℕ} (hm : 0 < m) :
    LambdaY T y m = ((-(vonMangoldt m / Real.log T) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((y : ℂ) * ((-(Real.log m / Real.log T) : ℝ) : ℂ))) := by
  unfold LambdaY
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), ← Complex.natCast_log]
  push_cast
  congr 2
  ring

theorem prod_LambdaY (T : ℝ) {S : Finset (Finset (Fin n))} (y : S → ℝ) {k : ℕ} {m : S → ℕ}
    (hm : m ∈ mSet k S) :
    ∏ P, LambdaY T (y P) (m P) = coef T S m *
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ P, (y P : ℂ) * ((-(Real.log (m P) / Real.log T) : ℝ) : ℂ)) := by
  rw [Finset.mul_sum, Complex.exp_sum, coef, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun P _ => LambdaY_eq T (y P) (pos_of_mem_mSet hm P)

/-- `⁎_{P ∈ S} Λ_{y_P}(k) = Σ_{m} coef(m) e(Σ_P y_P · (-log m_P / log T))`. -/
theorem convLambda_eq (T : ℝ) (S : Finset (Finset (Fin n))) (y : S → ℝ) (k : ℕ) :
    convLambda T y k = ∑ m ∈ mSet k S, coef T S m *
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ P, (y P : ℂ) * ((-(Real.log (m P) / Real.log T) : ℝ) : ℂ)) :=
  Finset.sum_congr rfl fun _ hm => prod_LambdaY T y hm

/-! ## The change of variables `ξ_j = w_j + L/n` -/

/-- `∫ F(ξ) δ(Σ ξ) dξ = ∫ F(w + L/n) δ(Σ w + L) dw`. -/
theorem integralDeltaSum_eq_intDelta {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℂ) (L : ℝ) :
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

theorem intDelta_mul_const {m : ℕ} (L : ℝ) (G : (Fin (m + 1) → ℝ) → ℂ) (k : ℂ) :
    intDelta (m + 1) L G * k = intDelta (m + 1) L fun w => G w * k := by
  simp only [intDelta]
  exact (integral_mul_const k _).symm

/-- `f(z) q^{(z)} = ∫ φ^{(q)}(w) δ(Σ w + L) e(-⟨z, w⟩) dw` for real `z`. -/
theorem fOf_mul_qPow (hn : 0 < n) (φ : (Fin n → ℝ) → ℂ) (T q : ℝ) (z : Fin n → ℝ) :
    fOf φ (fun l => (z l : ℂ)) * qPow T q z =
      intDelta n (L T q) fun w => phiShift T q φ w *
        Complex.exp (-(2 * Real.pi * Complex.I * ∑ ℓ, (z ℓ : ℂ) * (w ℓ : ℂ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [fOf, integralDeltaSum_eq_intDelta _ (L T q), intDelta_mul_const]
  congr 1
  funext w
  rw [phiShift, mul_assoc]
  congr 1
  rw [qPow, ← Complex.exp_add]
  congr 1
  simp only [L]
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, div_eq_mul_inv, mul_inv]
  ring

end Expand

-- The hypotheses `0 < a`, `0 < b` are not needed: `mSet 0 S = ∅` and `convLambda T y 0 = 0`.
set_option linter.unusedVariables false in
/-- The integrand of `f_c^{(q)}`, expanded over the factorisations of `a` and `b`. -/
theorem fcIntegrand_expand (hn : 0 < n) (φ : (Fin n → ℝ) → ℂ) (T : ℝ) {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) {A B : Finset (Fin n)} (FA : Finpartition A) (FB : Finpartition B) {c : ℕ}
    (hc : ((A ∪ B)ᶜ).card = c) (x : Fin c → ℝ) (y : Blocks FA FB → ℝ) :
    fcIntegrand T a b φ FA FB hc x y =
      ∑ mA ∈ mSet a FA.parts, ∑ mB ∈ mSet b FB.parts,
        coef T FA.parts mA * coef T FB.parts mB *
          (Complex.exp (2 * Real.pi * Complex.I * ∑ P, (y P : ℂ) * (sOf T mA mB P : ℂ)) *
            Fq FA FB hc x (phiShift T ((a : ℝ) / b) φ) (L T ((a : ℝ) / b)) y) := by
  have hF : fOf φ (fun l => (zPoint FA FB hc y x l : ℂ)) *
      qPow T ((a : ℝ) / b) (zPoint FA FB hc y x) =
        Fq FA FB hc x (phiShift T ((a : ℝ) / b) φ) (L T ((a : ℝ) / b)) y :=
    Expand.fOf_mul_qPow hn φ T _ _
  rw [fcIntegrand, mul_assoc _ (fOf _ _), hF, Expand.convLambda_eq T FA.parts,
    Expand.convLambda_eq T FB.parts, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun mA _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun mB _ => ?_
  have hB : ∑ P, ((-y (Sum.inr P) : ℝ) : ℂ) * ((-(Real.log (mB P) / Real.log T) : ℝ) : ℂ) =
      ∑ P, (y (Sum.inr P) : ℂ) * ((Real.log (mB P) / Real.log T : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun P _ => by push_cast; ring
  rw [hB, Fintype.sum_sum_type, mul_add, Complex.exp_add]
  simp only [sOf, Sum.elim_inl, Sum.elim_inr]
  ring

/-- `Σ_P s(m)_P = -L` when `∏ m_A = a` and `∏ m_B = b`. -/
theorem sum_sOf {T : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {A B : Finset (Fin n)}
    {FA : Finpartition A} {FB : Finpartition B} {mA : FA.parts → ℕ} {mB : FB.parts → ℕ}
    (hmA : mA ∈ mSet a FA.parts) (hmB : mB ∈ mSet b FB.parts) :
    ∑ P, sOf T mA mB P = -L T ((a : ℝ) / b) := by
  rw [Fintype.sum_sum_type]
  simp only [sOf, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Expand.sum_log_of_mem_mSet hmA, Expand.sum_log_of_mem_mSet hmB, L,
    Real.log_div (Nat.cast_pos.2 ha).ne' (Nat.cast_pos.2 hb).ne']
  ring

end TwistedCorrelations.Proof.P63
