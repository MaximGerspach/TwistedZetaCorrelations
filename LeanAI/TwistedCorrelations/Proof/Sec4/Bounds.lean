/-
  Section 4 of the paper, proof of Proposition 4.2 [LemmaD1]: bounds for the sums of (1apr.8)
  and (1apr.9)/(1apr.10).

  * `sum1_le`: (2apr.3), i.e. `RS_Lemma3_9`, after renumbering `ι ≃ Fin r`, `κ ≃ Fin s`.  The
    condition `∏x ∏y ≤ T^K` forces every entry to be `≤ T^K`.
  * `sum2_le`: the paper's identity
    `Σ_{∏x = a∏y, p | x_i y_j ⇒ p | a} ∏Λ/√(∏x∏y) = a^{-1/2} Σ_{p | k ⇒ p | a} Λ^{*r}(ak) Λ^{*s}(k)/k`
    (as an inequality: group by `k = ∏ y`, with `√(∏x ∏y) = √a · k`, and use
    `Sec4.sum_prod_vonMangoldt_le`), then [LemmaConvolution].  If `ω(a) > r` the sum is `0`,
    since `r` prime powers cannot cover the prime factors of `a ∏ y`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec4.Defs
import LeanAI.TwistedCorrelations.Proof.Sec4.Conv
import LeanAI.TwistedCorrelations.Proof.RudnickSarnak

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec4

namespace BoundsAux

/-! ### `sum1` -/

/-- Comparison of sums over two finsets, when the summand vanishes off the second one and is
nonnegative on it. -/
lemma sum_le_sum_of_ne_zero_mem {α : Type*} {s t : Finset α} {f : α → ℝ}
    (h : ∀ x ∈ s, f x ≠ 0 → x ∈ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  classical
  calc ∑ x ∈ s, f x = ∑ x ∈ s ∩ t, f x := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro x hx hxt
        by_contra hne
        exact hxt (Finset.mem_inter.2 ⟨hx, h x hx hne⟩)
    _ ≤ ∑ x ∈ t, f x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun x hx _ => hf x hx

/-- The summand of `sum1`. -/
def f1 {ι κ : Type} [Fintype ι] [Fintype κ] (X : ℝ) (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  if (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ X ∧ ∏ i, x i = ∏ j, y j then
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
      Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
  else 0

lemma f1_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (X : ℝ) (x : ι → ℕ) (y : κ → ℕ) :
    0 ≤ f1 X x y := by
  unfold f1
  split_ifs
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun j _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
  · exact le_rfl

lemma f1_ne_zero {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (X : ℝ)
    (x : ι → ℕ) (y : κ → ℕ) (h : f1 X x y ≠ 0) :
    x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 ⌊X⌋₊) ∧
      y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊X⌋₊) := by
  unfold f1 at h
  split_ifs at h with hc
  · set P := (∏ i, x i) * ∏ j, y j with hP
    have hP0 : P ≠ 0 := by
      intro h0
      apply h
      rw [h0]
      simp
    have hle : ∀ n : ℕ, n ∣ P → n ∈ Finset.Icc 1 ⌊X⌋₊ := by
      intro n hn
      have hn0 : n ≠ 0 := by rintro rfl; exact hP0 (Nat.eq_zero_of_zero_dvd hn)
      refine Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn0, Nat.le_floor ?_⟩
      exact le_trans (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hn) hc.1
    refine ⟨Fintype.mem_piFinset.2 fun i => hle _ ?_, Fintype.mem_piFinset.2 fun j => hle _ ?_⟩
    · exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  · exact absurd rfl h

lemma sum1_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (B : ℕ)
    (X : ℝ) :
    sum1 ι κ B X = ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B), f1 X x y := rfl

lemma sum1_le_floor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (B : ℕ) (X : ℝ) : sum1 ι κ B X ≤ sum1 ι κ ⌊X⌋₊ X := by
  rw [sum1_eq, sum1_eq]
  calc _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
        ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 ⌊X⌋₊), f1 X x y := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact sum_le_sum_of_ne_zero_mem (fun y _ hy => (f1_ne_zero X x y hy).2)
          fun y _ => f1_nonneg X x y
    _ ≤ _ := by
        refine sum_le_sum_of_ne_zero_mem (fun x _ hx => ?_)
          fun x _ => Finset.sum_nonneg fun y _ => f1_nonneg X x y
        obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        exact (f1_ne_zero X x y hy).1

lemma sum1_congr {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ'] (e : ι ≃ ι') (e' : κ ≃ κ')
    (B : ℕ) (X : ℝ) : sum1 ι κ B X = sum1 ι' κ' B X := by
  rw [sum1_eq, sum1_eq]
  refine Finset.sum_equiv (e.arrowCongr (Equiv.refl ℕ)) (fun x => ?_) (fun x _ => ?_)
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun h i => h _, fun h i => by simpa using h (e i)⟩
  refine Finset.sum_equiv (e'.arrowCongr (Equiv.refl ℕ)) (fun y => ?_) (fun y _ => ?_)
  · simp only [Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
      id_eq]
    exact ⟨fun h i => h _, fun h i => by simpa using h (e' i)⟩
  simp only [f1, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
  rw [Equiv.prod_comp e.symm (fun i => x i), Equiv.prod_comp e'.symm (fun j => y j),
    Equiv.prod_comp e.symm (fun i => vonMangoldt (x i)),
    Equiv.prod_comp e'.symm (fun j => vonMangoldt (y j))]

/-! ### `sum2` -/

lemma vonPow_nonneg (v n : ℕ) : 0 ≤ vonPow v n := by
  induction v generalizing n with
  | zero =>
    simp only [vonPow, pow_zero, one_apply]
    split_ifs <;> norm_num
  | succ v ih =>
    have : vonPow (v + 1) = vonPow v * vonMangoldt := by simp [vonPow, pow_succ]
    rw [this, mul_apply]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih _) vonMangoldt_nonneg

/-- The summand of `sum2`. -/
def f2 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ℕ) (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  if ∏ i, x i = a * ∏ j, y j ∧ (∀ i, ∀ p ∈ (x i).primeFactors, p ∣ a) ∧
      (∀ j, ∀ p ∈ (y j).primeFactors, p ∣ a) then
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
      Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
  else 0

lemma sum2_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a B : ℕ) :
    sum2 ι κ a B = ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B), f2 a x y := rfl

/-- If `ω(a) > |ι|`, the summand of `sum2` vanishes. -/
lemma f2_eq_zero {ι κ : Type} [Fintype ι] [Fintype κ] (a : ℕ)
    (ha : Fintype.card ι < a.primeFactors.card) (x : ι → ℕ) (y : κ → ℕ) : f2 a x y = 0 := by
  classical
  unfold f2
  split_ifs with h
  swap
  · rfl
  by_cases hx : ∏ i, vonMangoldt (x i) = 0
  · rw [hx, zero_mul, zero_div]
  exfalso
  have hpp : ∀ i, IsPrimePow (x i) := fun i =>
    vonMangoldt_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ i))
  have hsub : a.primeFactors ⊆ Finset.univ.image fun i => (x i).minFac := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpa := Nat.dvd_of_mem_primeFactors hp
    have hpx : p ∣ ∏ i, x i := h.1 ▸ Dvd.dvd.mul_right hpa _
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp'.prime _).1 hpx
    obtain ⟨q, m, hq, hm, hqm⟩ := (isPrimePow_nat_iff _).1 (hpp i)
    refine Finset.mem_image.2 ⟨i, Finset.mem_univ i, ?_⟩
    rw [← hqm] at hi ⊢
    rw [Nat.pow_minFac hm.ne', hq.minFac_eq]
    exact ((Nat.prime_dvd_prime_iff_eq hp' hq).1 (hp'.dvd_of_dvd_pow hi)).symm
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ] at this
  omega

/-- The bound for the summand of `sum2`: `√(∏x ∏y) = √a ∏y`, and the primes of `∏ y`
divide `a`. -/
def g2 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ℕ) (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  if ∏ i, x i = a * ∏ j, y j ∧ 0 < ∏ j, y j ∧ ∀ p ∈ (∏ j, y j).primeFactors, p ∣ a then
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / (Real.sqrt a * ∏ j, y j)
  else 0

lemma f2_le_g2 {ι κ : Type} [Fintype ι] [Fintype κ] (a : ℕ) (x : ι → ℕ) (y : κ → ℕ) :
    f2 a x y ≤ g2 a x y := by
  classical
  unfold f2 g2
  have hnn : 0 ≤ (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) :=
    mul_nonneg (Finset.prod_nonneg fun i _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun j _ => vonMangoldt_nonneg)
  split_ifs with h1 h2 h2
  · apply le_of_eq
    congr 1
    rw [h1.1]
    push_cast
    rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul_self (by positivity)]
  · rcases Nat.eq_zero_or_pos (∏ j, y j) with h0 | h0
    · rw [h0, mul_zero]; simp
    · exfalso
      apply h2
      refine ⟨h1.1, h0, fun p hp => ?_⟩
      have hp' := Nat.prime_of_mem_primeFactors hp
      obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hp'.prime _).1
        (Nat.dvd_of_mem_primeFactors hp)
      have hyj : y j ≠ 0 := fun h0' =>
        h0.ne' (Finset.prod_eq_zero (Finset.mem_univ j) h0')
      exact h1.2.2 j p (Nat.mem_primeFactors.2 ⟨hp', hj, hyj⟩)
  · exact div_nonneg hnn (by positivity)
  · exact le_rfl

/-- `h₂(k) = [k > 0, p | k ⇒ p | a] Λ^{*r}(ak)/(√a k)`. -/
def h2 (a r k : ℕ) : ℝ :=
  if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then vonPow r (a * k) / (Real.sqrt a * k) else 0

lemma h2_nonneg (a r k : ℕ) : 0 ≤ h2 a r k := by
  unfold h2
  split_ifs
  · exact div_nonneg (vonPow_nonneg _ _) (by positivity)
  · exact le_rfl

lemma sum_g2_le {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {r : ℕ}
    (hι : Fintype.card ι = r) (a B : ℕ) (y : κ → ℕ) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B), g2 a x y ≤
      h2 a r (∏ j, y j) * ∏ j, vonMangoldt (y j) := by
  subst hι
  unfold g2 h2
  by_cases hG : 0 < ∏ j, y j ∧ ∀ p ∈ (∏ j, y j).primeFactors, p ∣ a
  · have hy : 0 ≤ ∏ j, vonMangoldt (y j) := Finset.prod_nonneg fun j _ => vonMangoldt_nonneg
    have hden : 0 ≤ Real.sqrt a * ∏ j, (y j : ℝ) := by positivity
    simp only [eq_true hG.1, eq_true hG.2, and_self, and_true, ↓reduceIte]
    rw [← Finset.sum_filter, ← Finset.sum_div, ← Finset.sum_mul]
    push_cast
    calc (∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B) with ∏ i, x i = a * ∏ j, y j,
          ∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) / (Real.sqrt a * ∏ j, (y j : ℝ))
        ≤ vonPow (Fintype.card ι) (a * ∏ j, y j) * (∏ j, vonMangoldt (y j)) /
            (Real.sqrt a * ∏ j, (y j : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (sum_prod_vonMangoldt_le B _) hy) hden
      _ = _ := by ring
  · simp only [hG, and_false, ite_false, Finset.sum_const_zero, zero_mul, le_refl]

lemma sum_h2_le {κ : Type} [Fintype κ] [DecidableEq κ] {s : ℕ} (hκ : Fintype.card κ = s)
    (a r B : ℕ) :
    ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
        h2 a r (∏ j, y j) * ∏ j, vonMangoldt (y j) ≤
      ∑ k ∈ (Fintype.piFinset (fun _ : κ => Finset.Icc 1 B)).image (fun y => ∏ j, y j),
        h2 a r k * vonPow s k := by
  subst hκ
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : κ → ℕ => ∏ j, y j)
    (fun y hy => Finset.mem_image_of_mem _ hy)]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B) with ∏ j, y j = k,
        h2 a r (∏ j, y j) * ∏ j, vonMangoldt (y j)
      = ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B) with ∏ j, y j = k,
        h2 a r k * ∏ j, vonMangoldt (y j) :=
        Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2]
    _ = h2 a r k * ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B) with ∏ j, y j = k,
        ∏ j, vonMangoldt (y j) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_prod_vonMangoldt_le B k) (h2_nonneg a r k)

end BoundsAux

open BoundsAux in
/-- (2apr.3) for `sum1`. -/
theorem sum1_le (r s : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
      [DecidableEq κ], Fintype.card ι = r → Fintype.card κ = s → ∀ B : ℕ,
        sum1 ι κ B (T ^ K) ≤ C * Real.log T ^ (if r = s then 2 * r else 2 * min r s - 2) := by
  obtain ⟨C, hC⟩ := RS_Lemma3_9 r s K
  refine ⟨C, fun T hT ι κ _ _ _ _ hι hκ B => ?_⟩
  calc sum1 ι κ B (T ^ K) ≤ sum1 ι κ ⌊T ^ K⌋₊ (T ^ K) := sum1_le_floor B _
    _ = sum1 (Fin r) (Fin s) ⌊T ^ K⌋₊ (T ^ K) :=
        sum1_congr (Fintype.equivFinOfCardEq hι) (Fintype.equivFinOfCardEq hκ) _ _
    _ ≤ _ := hC T hT

open BoundsAux in
/-- [LemmaConvolution] for `sum2`. -/
theorem sum2_le (r s : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
      [DecidableEq κ], Fintype.card ι = r → Fintype.card κ = s →
      ∀ a : ℕ, 0 < a → (a : ℝ) ≤ T ^ K → ∀ B : ℕ,
        sum2 ι κ a B ≤
          C * Real.log T ^ r / Real.sqrt a * ∏ p ∈ a.primeFactors, Real.log p / Real.log T := by
  obtain ⟨C, hC⟩ := LemmaConvolution r s K
  refine ⟨max C 0, fun T hT ι κ _ _ _ _ hι hκ a ha haT B => ?_⟩
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hP : 0 ≤ ∏ p ∈ a.primeFactors, Real.log p / Real.log T :=
    Finset.prod_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) hlogT.le
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (by exact_mod_cast ha)
  by_cases hω : numPrimeFactors a ≤ r
  · obtain ⟨hsum, hle⟩ := hC T hT a ha hω haT
    set F : ℕ → ℝ := fun k => if 0 < k ∧ ∀ p ∈ k.primeFactors, p ∣ a then
      vonPow r (a * k) * vonPow s k / k else 0 with hF
    have hF0 : ∀ k, 0 ≤ F k := fun k => by
      simp only [hF]
      split_ifs
      · exact div_nonneg (mul_nonneg (vonPow_nonneg _ _) (vonPow_nonneg _ _)) (Nat.cast_nonneg _)
      · exact le_rfl
    have htsum : ∑' k, F k ≤
        max C 0 * Real.log T ^ r * ∏ p ∈ a.primeFactors, Real.log p / Real.log T := by
      have h1 := (div_le_iff₀ (pow_pos hlogT r)).1 hle
      calc ∑' k, F k
          ≤ C * (∏ p ∈ a.primeFactors, Real.log p / Real.log T) * Real.log T ^ r := h1
        _ ≤ max C 0 * (∏ p ∈ a.primeFactors, Real.log p / Real.log T) * Real.log T ^ r := by
          gcongr
          exact le_max_left _ _
        _ = _ := by ring
    calc sum2 ι κ a B
        = ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
            ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B), f2 a x y := sum2_eq a B
      _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
            ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B), g2 a x y :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => f2_le_g2 a x y
      _ = ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
            ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B), g2 a x y := Finset.sum_comm
      _ ≤ ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
            h2 a r (∏ j, y j) * ∏ j, vonMangoldt (y j) :=
          Finset.sum_le_sum fun y _ => sum_g2_le hι a B y
      _ ≤ ∑ k ∈ (Fintype.piFinset (fun _ : κ => Finset.Icc 1 B)).image (fun y => ∏ j, y j),
            h2 a r k * vonPow s k := sum_h2_le hκ a r B
      _ = (∑ k ∈ (Fintype.piFinset (fun _ : κ => Finset.Icc 1 B)).image (fun y => ∏ j, y j),
            F k) / Real.sqrt a := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [h2, hF]
          split_ifs
          · ring
          · simp
      _ ≤ (∑' k, F k) / Real.sqrt a :=
          div_le_div_of_nonneg_right (hsum.sum_le_tsum _ fun k _ => hF0 k) hsa.le
      _ ≤ (max C 0 * Real.log T ^ r * ∏ p ∈ a.primeFactors, Real.log p / Real.log T) /
            Real.sqrt a := div_le_div_of_nonneg_right htsum hsa.le
      _ = _ := by ring
  · push Not at hω
    have h0 : sum2 ι κ a B = 0 := by
      rw [sum2_eq]
      exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ =>
        f2_eq_zero a (by rw [hι]; exact hω) x y
    rw [h0]
    have := pow_pos hlogT r
    have := le_max_right C 0
    positivity

end TwistedCorrelations.Proof.Sec4
