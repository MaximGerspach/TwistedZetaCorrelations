/-
  Section 4 of the paper, proof of Proposition 4.2 [LemmaD1]: the non-main configurations,
  `D₁` (`r₁ ≠ s₁`) and `D₂` (`r₃ + s₂ > 0`).

  By `Sec4.split_le`, the non-main sum is at most a sum over the `≤ 3^{r+s}` non-main type
  assignments of `sum1 · sum2(a) · sum2(b)`.  With `r_ℓ, s_ℓ` the numbers of entries of each
  type, `Sec4.sum1_le` and `Sec4.sum2_le` give
  `≪ (log T)^{e₁ + r₂ + s₃}/√(ab) · ∏_{p | ab} log p/log T`, where `e₁ = 2r₁` if `r₁ = s₁` and
  `e₁ = 2 min(r₁, s₁) - 2` otherwise (`∏_{p|a} · ∏_{p|b} = ∏_{p|ab}` as `(a, b) = 1`).  As in
  the paper, `e₁ + r₂ + s₃ ≤ r + s - 1`: if `r₁ = s₁` then `r₃ + s₂ ≥ 1`; if `r₁ ≠ s₁` then
  `e₁ ≤ r₁ + s₁ - 1` (also when `min(r₁, s₁) = 0`, where `e₁ = 0` in `ℕ`).
-/
import LeanAI.TwistedCorrelations.Proof.Sec4.Split
import LeanAI.TwistedCorrelations.Proof.Sec4.Bounds

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec4

namespace NonMainAux

/-- `r₀ + r₁ + r₂ = r`: the entries split by type. -/
lemma card_three {ι : Type} [Fintype ι] (f : ι → Fin 3) :
    Fintype.card {i // f i = 0} + Fintype.card {i // f i = 1} + Fintype.card {i // f i = 2} =
      Fintype.card ι := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma, Fin.sum_univ_three]

/-- The exponent count `e₁ + r₁ + s₂ ≤ r + s - 1` for non-main types. -/
lemma exp_le (r₀ r₁ r₂ s₀ s₁ s₂ r s : ℕ) (hr : r₀ + r₁ + r₂ = r) (hs : s₀ + s₁ + s₂ = s)
    (h : r₀ ≠ s₀ ∨ 0 < r₂ ∨ 0 < s₁) :
    (if r₀ = s₀ then 2 * r₀ else 2 * min r₀ s₀ - 2) + r₁ + s₂ ≤ r + s - 1 := by
  split_ifs <;> omega

/-- `sum1 ≥ 0`. -/
lemma sum1_nonneg (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (B : ℕ)
    (X : ℝ) : 0 ≤ sum1 ι κ B X := by
  unfold sum1
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- `sum2 ≥ 0`. -/
lemma sum2_nonneg (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a B : ℕ) : 0 ≤ sum2 ι κ a B := by
  unfold sum2
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split_ifs
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
  · exact le_rfl

end NonMainAux

open NonMainAux in
/-- The non-main configurations contribute `≪ (log T)^{r+s-1}/√(ab) · ∏_{p | ab} log p/log T`. -/
theorem nonmain_le (r s : ℕ) (K : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
      [DecidableEq κ], Fintype.card ι = r → Fintype.card κ = s →
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → (a : ℝ) * b ≤ T ^ K → ∀ B : ℕ,
        ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
          ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
            (if b * ∏ i, x i = a * ∏ j, y j ∧ (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ T ^ K ∧
                ¬ MainCfg a b x y then
              (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
                Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
            else 0) ≤
          C * Real.log T ^ (r + s - 1) / Real.sqrt ((a : ℝ) * b) *
            ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
  choose C1 hC1 using fun r s => sum1_le r s K
  choose C2 hC2 using fun r s => sum2_le r s K
  let S : Finset (ℕ × ℕ) := Finset.range (r + s + 1) ×ˢ Finset.range (r + s + 1)
  let M1 : ℝ := ∑ p ∈ S, |C1 p.1 p.2|
  let M2 : ℝ := ∑ p ∈ S, |C2 p.1 p.2|
  have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM2 : 0 ≤ M2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC1M : ∀ u v, u ≤ r + s → v ≤ r + s → C1 u v ≤ M1 := fun u v hu hv =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun p : ℕ × ℕ => |C1 p.1 p.2|)
      (fun _ _ => abs_nonneg _)
      (show (u, v) ∈ S from
        Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩))
  have hC2M : ∀ u v, u ≤ r + s → v ≤ r + s → C2 u v ≤ M2 := fun u v hu hv =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun p : ℕ × ℕ => |C2 p.1 p.2|)
      (fun _ _ => abs_nonneg _)
      (show (u, v) ∈ S from
        Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩))
  refine ⟨(3 : ℝ) ^ r * 3 ^ s * (M1 * M2 * M2), 3, ?_⟩
  intro T hT ι κ _ _ _ _ hι hκ a b ha hb hab habT B
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num; linarith)
  have hL0 : 0 ≤ Real.log T := zero_le_one.trans hL1
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have haT : (a : ℝ) ≤ T ^ K := le_trans (by nlinarith) habT
  have hbT : (b : ℝ) ≤ T ^ K := le_trans (by nlinarith) habT
  have hP : ∀ n : ℕ, 0 ≤ ∏ p ∈ n.primeFactors, Real.log p / Real.log T := fun n =>
    Finset.prod_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) hL0
  refine (split_le ι κ a b ha hb hab B (T ^ K)).trans ?_
  set c : ℝ := M1 * M2 * M2 * Real.log T ^ (r + s - 1) / Real.sqrt ((a : ℝ) * b) *
    ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T with hc_def
  have hc : 0 ≤ c := by
    have := hP (a * b)
    positivity
  have key : ∀ (tx : ι → Fin 3) (ty : κ → Fin 3), ¬ MainT tx ty →
      sum1 {i // tx i = 0} {j // ty j = 0} B (T ^ K) * sum2 {i // tx i = 1} {j // ty j = 1} a B *
        sum2 {j // ty j = 2} {i // tx i = 2} b B ≤ c := by
    intro tx ty hnm
    have hr := card_three tx
    have hs := card_three ty
    rw [hι] at hr
    rw [hκ] at hs
    set r₀ := Fintype.card {i // tx i = 0}
    set r₁ := Fintype.card {i // tx i = 1}
    set r₂ := Fintype.card {i // tx i = 2}
    set s₀ := Fintype.card {j // ty j = 0}
    set s₁ := Fintype.card {j // ty j = 1}
    set s₂ := Fintype.card {j // ty j = 2}
    have hcond : r₀ ≠ s₀ ∨ 0 < r₂ ∨ 0 < s₁ := by
      unfold MainT at hnm
      by_contra hcon
      push Not at hcon
      apply hnm
      refine ⟨hcon.1, fun i hi => ?_, fun j hj => ?_⟩
      · have : 0 < r₂ := Fintype.card_pos_iff.2 ⟨⟨i, hi⟩⟩
        omega
      · have : 0 < s₁ := Fintype.card_pos_iff.2 ⟨⟨j, hj⟩⟩
        omega
    have he := exp_le r₀ r₁ r₂ s₀ s₁ s₂ r s hr hs hcond
    have h1 := hC1 r₀ s₀ T hT2 {i // tx i = 0} {j // ty j = 0} rfl rfl B
    have h2 := hC2 r₁ s₁ T hT2 {i // tx i = 1} {j // ty j = 1} rfl rfl a ha haT B
    have h3 := hC2 s₂ r₂ T hT2 {j // ty j = 2} {i // tx i = 2} rfl rfl b hb hbT B
    have hLe := fun n => pow_nonneg hL0 n
    have h1' : sum1 {i // tx i = 0} {j // ty j = 0} B (T ^ K) ≤
        M1 * Real.log T ^ (if r₀ = s₀ then 2 * r₀ else 2 * min r₀ s₀ - 2) :=
      h1.trans (mul_le_mul_of_nonneg_right (hC1M _ _ (by omega) (by omega)) (hLe _))
    have h2' : sum2 {i // tx i = 1} {j // ty j = 1} a B ≤
        M2 * Real.log T ^ r₁ / Real.sqrt a * ∏ p ∈ a.primeFactors, Real.log p / Real.log T :=
      h2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC2M _ _ (by omega) (by omega)) (hLe _))
        (Real.sqrt_nonneg _)) (hP a))
    have h3' : sum2 {j // ty j = 2} {i // tx i = 2} b B ≤
        M2 * Real.log T ^ s₂ / Real.sqrt b * ∏ p ∈ b.primeFactors, Real.log p / Real.log T :=
      h3.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC2M _ _ (by omega) (by omega)) (hLe _))
        (Real.sqrt_nonneg _)) (hP b))
    calc _ ≤ (M1 * Real.log T ^ (if r₀ = s₀ then 2 * r₀ else 2 * min r₀ s₀ - 2)) *
          (M2 * Real.log T ^ r₁ / Real.sqrt a * ∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
          (M2 * Real.log T ^ s₂ / Real.sqrt b * ∏ p ∈ b.primeFactors, Real.log p / Real.log T) :=
          mul_le_mul (mul_le_mul h1' h2' (sum2_nonneg _ _ _ _) (mul_nonneg hM1 (hLe _))) h3'
            (sum2_nonneg _ _ _ _) (mul_nonneg (mul_nonneg hM1 (hLe _))
              (mul_nonneg (div_nonneg (mul_nonneg hM2 (hLe _)) (Real.sqrt_nonneg _)) (hP a)))
      _ = M1 * M2 * M2 *
            Real.log T ^ ((if r₀ = s₀ then 2 * r₀ else 2 * min r₀ s₀ - 2) + r₁ + s₂) /
            Real.sqrt ((a : ℝ) * b) * ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
          rw [hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors,
            Real.sqrt_mul (Nat.cast_nonneg _), pow_add, pow_add]
          ring
      _ ≤ c := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 he)
              (mul_nonneg (mul_nonneg hM1 hM2) hM2)) (Real.sqrt_nonneg _)) (hP _)
  calc _ ≤ ∑ tx : ι → Fin 3, ∑ ty : κ → Fin 3, c := by
        refine Finset.sum_le_sum fun tx _ => Finset.sum_le_sum fun ty _ => ?_
        split_ifs with h
        · exact hc
        · exact key tx ty h
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hι, hκ,
          nsmul_eq_mul, hc_def]
        push_cast
        ring

end TwistedCorrelations.Proof.Sec4
