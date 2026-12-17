/-
  Corollaries 1.3 and 1.4 of the paper, as stated in `Corollaries.lean`.

  Corollary 1.3: by Theorem 1.2 (i) (`partI`), `R = mainTerm + O(T/√(ab) ∏ log p/log T)`;
  `mainTerm = N(T) k(𝐡)/√(ab) · Dsum` (`Cor.decomp`); `Dsum = (-1)^r ∏ (log p/log T) ω(a)! ω(b)! D0
  + O(∏ (log p/log T) · log(ab)/log T)` (`Cor.approx13`); and `ω(a)! ω(b)! D0 = (-1)^r I_n^{(r)}`
  (`Cor.comb13`), with `r = ω(a) + ω(b) = ω(ab)` since `(a, b) = 1`.

  Corollary 1.4: `Dsum T p 1 = (log p/log T) · cor14Sum` exactly (`Cor.reduce14`, then
  `Cor.chiS_tuple_eq_std` for the one-block tuple `![𝒜]` and `Cor.phi_std` with `τ = -L`,
  `ψ = φ^{(p)}`, where `∫ φ^{(p)}(w) e(-⟨z, w⟩) δ(Σ w + L) dw = f(z) p^{(z)}`
  (`P63.Expand.fOf_mul_qPow`) and `e(-Ly) p^{(z)} = e(-cLy/n)` when `x₁ + ⋯ + x_c = 0`; there are
  `binom(n, c)` sets `𝒜` with `|𝒜ᶜ| = c`), and Theorem 1.2 (i).
-/
import LeanAI.TwistedCorrelations.Proof.Cor.Decomp
import LeanAI.TwistedCorrelations.Proof.Cor.Reduce14
import LeanAI.TwistedCorrelations.Proof.Cor.Approx
import LeanAI.TwistedCorrelations.Proof.Cor.Comb
import LeanAI.TwistedCorrelations.Proof.Cor.Integrable

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TwistedCorrelations.Proof

namespace Cor

namespace MainAux

open IntegrableAux

/-- `φ^{(q)}` is symmetric when `φ` is: all coordinates are shifted by the same constant. -/
theorem isSymmetric_phiShift {n : ℕ} {φ : (Fin n → ℝ) → ℂ} (hsym : IsSymmetric φ) (T q : ℝ) :
    IsSymmetric (phiShift T q φ) := by
  intro π ξ
  exact hsym π (fun j => ξ j + L T q / n)

theorem chiS_congr {n c : ℕ} {S S' : Finset (Finset (Fin n))} (hS : S = S')
    {t t' : Finset (Fin n) → ℝ} (ht : t = t') (ψ : (Fin n → ℝ) → ℂ) {C C' : Finset (Fin n)}
    (hC : C = C') (hc : C.card = c) (hc' : C'.card = c) :
    chiS S t ψ C hc = chiS S' t' ψ C' hc' := by
  subst hS ht hC
  rfl

/-- `Jgen` for one block, `ψ = φ^{(p)}`, `τ = -L`, `L = log p/log T`. -/
theorem jgen_single {n c : ℕ} (hn : 0 < n) (h : 0 < n - c) (φ : (Fin n → ℝ) → ℂ) (T : ℝ)
    (p : ℕ) :
    Jgen c (Composition.single (n - c) h) (-L T p) (L T p) (phiShift T p φ) =
      if c = 0 then fOf φ (fun _ => 0)
      else integralDeltaMean c fun x =>
        (∫ y : ℝ, fOf φ (fun l => (repPoint y x l : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * y / n) : ℝ) : ℂ))) *
          (W c x : ℂ) := by
  cases c with
  | zero =>
    simp only [Jgen, integralDeltaMean]
    rw [inner_single hn h φ T p _ (by simp)]
    simp [W]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    simp only [Jgen, integralDeltaMean, integralDeltaSum]
    congr 2
    funext u
    rw [inner_single hn h φ T p _ (by simp [Fin.sum_cons]), ite_eq_right (Nat.succ_ne_zero m)]

/-- The term of `𝒜` in `Cor.reduce14`. -/
theorem phi_term {n c : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    (hsym : IsSymmetric φ) (T : ℝ) (p : ℕ) (hcn : c < n) (A : Finset (Fin n))
    (h : (Aᶜ).card = c) :
    Phi c (chiS {A} (tConst {A} (-(Real.log p / Real.log T))) (phiShift T (p : ℝ) φ) Aᶜ h) =
      if c = 0 then fOf φ (fun _ => 0)
      else integralDeltaMean c fun x =>
        (∫ y : ℝ, fOf φ (fun l => (repPoint y x l : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-((c : ℝ) * L T p * y / n) : ℝ) : ℂ))) *
          (W c x : ℂ) := by
  have hnc : 0 < n - c := by omega
  have hAcard : A.card = n - c := by
    have h1 := Finset.card_compl A
    have h2 := Finset.card_le_univ A
    rw [Fintype.card_fin] at h1 h2
    omega
  have hA : A.Nonempty := Finset.card_pos.1 (by omega)
  have hP : IsBlockTuple ![A] :=
    ⟨fun i => by rw [Fin.fin_one_eq_zero i]; exact hA,
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have himg : Finset.univ.image ![A] = {A} := by
    ext B
    simp [eq_comm]
  have htup : tupleC ![A] = Aᶜ := by
    unfold tupleC
    congr 1
    simp
  have hc1 : (tupleC ![A]).card = c := by rw [htup]; exact h
  have hns : (Composition.single (n - c) hnc).blocks = List.ofFn fun i => (![A] i).card := by
    simp [hAcard]
  have hc' := card_stdC hcn.le
  rw [chiS_congr himg.symm
      (t' := tConst (Finset.univ.image ![A]) (-(Real.log p / Real.log T))) (by rw [himg]) _
      htup.symm h hc1,
    chiS_tuple_eq_std (isSymmetric_phiShift hsym T p) hP hc1 _ hns hc',
    phi_std hn (P52.isTest_phiShift hφ T p) _ hc' (-(Real.log p / Real.log T)) (L T p)
      (by rw [Composition.single_length]; simp [L])]
  exact jgen_single hn hnc φ T p

/-- There are `binom(n, c)` sets `𝒜` with `|𝒜ᶜ| = c`. -/
theorem sum_dite_const {n c : ℕ} (hcn : c ≤ n) (V : ℂ) :
    (∑ A : Finset (Fin n), if (Aᶜ).card = c then V else 0) = (n.choose c : ℂ) * V := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have key : ∀ A : Finset (Fin n), (Aᶜ).card = c ↔ A.card = n - c := by
    intro A
    have h1 := Finset.card_compl A
    have h2 := Finset.card_le_univ A
    rw [Fintype.card_fin] at h1 h2
    omega
  rw [Finset.filter_congr (fun A _ => key A), Finset.univ_filter_card_eq,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hcn]

/-- `(-1)^{n-c-1} (n-c-1)! · (-1) · binom(n,c) = (-1)^{n-c} n!/(c! (n-c))`
(`CorChecks.cor14_factor`). -/
theorem cor14_factor {n c : ℕ} (hc : c < n) :
    ((-1) ^ (n - c - 1) * ((n - c - 1).factorial : ℂ)) * (-1) * (n.choose c : ℂ)
      = (-1) ^ (n - c) * ((n.factorial : ℂ) / ((c.factorial : ℂ) * ((n - c : ℕ) : ℂ))) := by
  have h1 : n - c = (n - c - 1) + 1 := by omega
  have hch : (n.choose c : ℂ) = n.factorial / (c.factorial * (n - c).factorial) := by
    rw [Nat.choose_eq_factorial_div_factorial hc.le,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hc.le)]
    · push_cast; ring
    · exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _))
  rw [hch]
  conv_rhs => rw [h1]
  conv_lhs => rw [h1, Nat.factorial_succ]
  have : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have : ((n - c - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

end MainAux

open MainAux in
theorem glue14 {n : ℕ} (hn : 0 < n) {φ : (Fin n → ℝ) → ℂ} (hφ : IsTest φ)
    (hsym : IsSymmetric φ) {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p.Prime) :
    Dsum T p 1 φ = ((Real.log p / Real.log T : ℝ) : ℂ) * cor14Sum T p φ := by
  have _ := hT  -- the identity holds for every `T`
  rw [reduce14 hn φ T hp]
  unfold cor14Sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcn := Finset.mem_range.1 hc
  simp only [phi_term hn hφ hsym T p hcn, dite_eq_ite]
  rw [sum_dite_const hcn.le]
  split_ifs with h0
  · subst h0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_one, one_mul,
      pow_succ]
    push_cast
    ring
  · rw [← cor14_factor hcn]
    push_cast
    ring

end Cor

/-- **Corollary 1.3** of the paper. -/
theorem corollary13 : Corollary13 := by
  intro n hn δ hδ φ hφ hsym g hg κ hκ
  obtain ⟨C, T₀, hC⟩ := partI n hn δ hδ φ hφ g hg κ hκ
  obtain ⟨K, hK⟩ := Cor.approx13 hn hφ hδ
  refine ⟨2 * Real.pi * |C| + ‖kOf g‖ * |K|, max T₀ 2, ?_⟩
  intro T hT a b hb hba hab σ hσ hK1 hK2 habκ hω
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := by linarith [le_max_right T₀ 2]
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hR : ‖R T ((a : ℝ) / b) φ g - mainTerm T a b φ g‖ ≤
      C * (T / Real.sqrt ((a : ℝ) * b) * primeWeight T a b) :=
    hC T hT₀ a b hb hba hab σ hσ hK1 hK2 habκ hω
  have hD := hK T hT1 a b hb hba hab σ hσ hK1 hK2
  have hcomb := Cor.comb13 hn hφ hsym (numPrimeFactors a) (numPrimeFactors b)
  have hω' : numPrimeFactors (a * b) = numPrimeFactors a + numPrimeFactors b := by
    unfold numPrimeFactors
    rw [Nat.Coprime.primeFactors_mul hab, Finset.card_union_of_disjoint hab.disjoint_primeFactors]
  have hmain : mainTerm T a b φ g =
      (N T : ℂ) * kOf g / (Real.sqrt ((a : ℝ) * b) : ℂ) * Cor.Dsum T a b φ := by
    unfold mainTerm
    rw [Cor.decomp hn hφ T ha hb]
  set P := primeWeight T a b with hPdef
  set s := numPrimeFactors a
  set t := numPrimeFactors b
  have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by
    have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero ha.ne' hb.ne')
    exact_mod_cast this
  have hsq : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2 (by linarith)
  have hP : 0 ≤ P := Finset.prod_nonneg fun q hq => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt.le)) hlogT.le
  have hlogab : 0 ≤ Real.log ((a : ℝ) * b) := Real.log_nonneg hab1
  have hN : 0 < N T := by unfold N; have := Real.pi_pos; positivity
  have hM : (-1 : ℂ) ^ (s + t) * (P : ℂ) * ((s.factorial : ℂ) * (t.factorial : ℂ)) * Cor.D0 s t φ
      = (P : ℂ) * Iterm (s + t) φ := by
    have h1 : (-1 : ℂ) ^ (s + t) * (-1) ^ (s + t) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : ℂ) ^ (s + t) * (P : ℂ) * ((s.factorial : ℂ) * (t.factorial : ℂ)) * Cor.D0 s t φ
        = (-1 : ℂ) ^ (s + t) * (P : ℂ) *
            (((s.factorial : ℂ) * (t.factorial : ℂ)) * Cor.D0 s t φ) := by ring
      _ = ((-1 : ℂ) ^ (s + t) * (-1) ^ (s + t)) * ((P : ℂ) * Iterm (s + t) φ) := by
          rw [hcomb]; ring
      _ = (P : ℂ) * Iterm (s + t) φ := by rw [h1, one_mul]
  rw [hM] at hD
  set Y := N T / Real.sqrt ((a : ℝ) * b) * P / Real.log T with hYdef
  have hY : 0 ≤ Y := by positivity
  have key : R T ((a : ℝ) / b) φ g - ((N T / Real.sqrt ((a : ℝ) * b) * P : ℝ) : ℂ)
        * (kOf g * Iterm (numPrimeFactors (a * b)) φ)
      = (R T ((a : ℝ) / b) φ g - mainTerm T a b φ g)
        + (N T : ℂ) * kOf g / (Real.sqrt ((a : ℝ) * b) : ℂ)
          * (Cor.Dsum T a b φ - (P : ℂ) * Iterm (s + t) φ) := by
    rw [hmain, hω']
    push_cast
    ring
  have e1 : ‖R T ((a : ℝ) / b) φ g - mainTerm T a b φ g‖ ≤ 2 * Real.pi * |C| * Y := by
    refine hR.trans ?_
    have hTY : T / Real.sqrt ((a : ℝ) * b) * P = 2 * Real.pi * Y := by
      rw [hYdef]
      unfold N
      field_simp
    have := Real.pi_pos
    rw [hTY]
    calc C * (2 * Real.pi * Y) ≤ |C| * (2 * Real.pi * Y) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = 2 * Real.pi * |C| * Y := by ring
  have e2 : ‖(N T : ℂ) * kOf g / (Real.sqrt ((a : ℝ) * b) : ℂ)
      * (Cor.Dsum T a b φ - (P : ℂ) * Iterm (s + t) φ)‖
      ≤ ‖kOf g‖ * |K| * Y * Real.log ((a : ℝ) * b) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hN, abs_of_pos hsq]
    have hW : 0 ≤ P * (Real.log ((a : ℝ) * b) / Real.log T) := by positivity
    calc N T * ‖kOf g‖ / Real.sqrt ((a : ℝ) * b) *
          ‖Cor.Dsum T a b φ - (P : ℂ) * Iterm (s + t) φ‖
        ≤ N T * ‖kOf g‖ / Real.sqrt ((a : ℝ) * b) *
            (|K| * (P * (Real.log ((a : ℝ) * b) / Real.log T))) :=
          mul_le_mul_of_nonneg_left (hD.trans
            (mul_le_mul_of_nonneg_right (le_abs_self K) hW)) (by positivity)
      _ = ‖kOf g‖ * |K| * Y * Real.log ((a : ℝ) * b) := by
          rw [hYdef]; ring
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add e1 e2).trans ?_)
  have hrhs : N T / Real.sqrt ((a : ℝ) * b) * P * ((1 + Real.log ((a : ℝ) * b)) / Real.log T)
      = Y * (1 + Real.log ((a : ℝ) * b)) := by
    rw [hYdef]; ring
  rw [hrhs]
  have h1 : 0 ≤ 2 * Real.pi * |C| := by have := Real.pi_pos; positivity
  have h2 : 0 ≤ ‖kOf g‖ * |K| := by positivity
  nlinarith [mul_nonneg (mul_nonneg h1 hY) hlogab, mul_nonneg h2 hY]

/-- **Corollary 1.4** of the paper. -/
theorem corollary14 : Corollary14 := by
  intro n hn δ hδ φ hφ hsym g hg κ hκ
  obtain ⟨C, T₀, hC⟩ := partI n hn δ hδ φ hφ g hg κ hκ
  refine ⟨C, max T₀ 2, ?_⟩
  intro T hT p hp σ hσ hK1 hK2 hpκ
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := by linarith [le_max_right T₀ 2]
  have hR := hC T hT₀ p 1 one_pos hp.one_lt.le (Nat.coprime_one_right p) σ hσ
    (by rwa [Nat.cast_one, div_one]) hK2 (by rwa [Nat.cast_one, mul_one])
    (by simp [numPrimeFactors, hp.primeFactors]; omega)
  have hmain : mainTerm T p 1 φ g = (N T : ℂ) * kOf g / (Real.sqrt p : ℂ)
      * ((Real.log p / Real.log T : ℝ) : ℂ) * cor14Sum T p φ := by
    unfold mainTerm
    rw [Cor.decomp hn hφ T hp.pos one_pos, Cor.glue14 hn hφ hsym hT1 hp, Nat.cast_one, mul_one,
      mul_assoc]
  rw [hmain, Nat.cast_one, div_one, mul_one, mul_one, hp.primeFactors,
    Finset.prod_singleton] at hR
  refine hR.trans (le_of_eq ?_)
  ring

/-- Corollaries 1.3 and 1.4, with the convergence of their integrals. -/
theorem corollaries : Corollaries :=
  ⟨corConvergence, corollary13, corollary14⟩

end TwistedCorrelations.Proof
