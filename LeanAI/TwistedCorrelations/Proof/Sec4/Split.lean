/-
  Section 4 of the paper, proof of Proposition 4.2 [LemmaD1]: splitting the diagonal (1apr.5)
  `b ∏ x = a ∏ y` into the three identities (1apr.8)–(1apr.10).

  Only tuples of prime powers contribute (`Λ(x_i) ≠ 0`).  Since `(a, b) = 1`, each prime power
  is of type `0` (coprime to `ab`), `1` (its prime divides `a`) or `2` (its prime divides `b`).
  For fixed types `tx, ty`, write `x = (x₀, x₁, x₂)` and `y = (y₀, y₁, y₂)`.  By unique
  factorisation (compare the parts coprime to `ab`, the `a`-parts and the `b`-parts),
  `b ∏x = a ∏y` holds iff `∏x₀ = ∏y₀`, `∏x₁ = a ∏y₁` and `b ∏x₂ = ∏y₂`.  The weight
  `∏ Λ/√(∏x ∏y)` is the product of the three weights, and `∏x₀ ∏y₀ ≤ ∏x ∏y ≤ X`.  `MainCfg`
  holds iff `MainT tx ty` holds.  The map `(x, y) ↦ (tx, ty, x₀, y₀, x₁, y₁, x₂, y₂)` is
  injective, and all terms are `≥ 0`.
-/
import LeanAI.TwistedCorrelations.Proof.Sec4.Defs

open scoped BigOperators
open ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec4

namespace SplitAux

/-- The type of an entry: `1` if it shares a factor with `a`, else `2` if it shares a factor
with `b`, else `0`. -/
def typ (a b n : ℕ) : Fin 3 := if ¬ Nat.Coprime n a then 1 else if ¬ Nat.Coprime n b then 2 else 0

lemma typ_eq_zero {a b n : ℕ} : typ a b n = 0 ↔ Nat.Coprime n a ∧ Nat.Coprime n b := by
  unfold typ
  split_ifs <;> simp_all [Nat.coprime_iff_gcd_eq_one]

lemma typ_eq_one {a b n : ℕ} : typ a b n = 1 ↔ ¬ Nat.Coprime n a := by
  unfold typ
  split_ifs <;> simp_all [Nat.coprime_iff_gcd_eq_one]

lemma typ_eq_two {a b n : ℕ} : typ a b n = 2 ↔ Nat.Coprime n a ∧ ¬ Nat.Coprime n b := by
  unfold typ
  split_ifs <;> simp_all [Nat.coprime_iff_gcd_eq_one]

/-- A prime power sharing a factor with `a` is a power of a prime dividing `a`. -/
lemma pp_aux {a n : ℕ} (hn : IsPrimePow n) (h : ¬ Nat.Coprime n a) :
    (∀ c, Nat.Coprime a c → Nat.Coprime n c) ∧ ∀ p ∈ n.primeFactors, p ∣ a := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hn
  have hpa : p ∣ a := by
    rw [Nat.coprime_pow_left_iff hk, Nat.Prime.coprime_iff_not_dvd hp, not_not] at h
    exact h
  refine ⟨fun c hc => (Nat.Coprime.coprime_dvd_left hpa hc).pow_left k, ?_⟩
  rw [Nat.primeFactors_prime_pow hk.ne' hp]
  simpa using hpa

lemma prod_split3 {ι M : Type*} [Fintype ι] [CommMonoid M] (t : ι → Fin 3) (h : ι → M) :
    ∏ i, h i = (∏ i : {i // t i = 0}, h i) * (∏ i : {i // t i = 1}, h i) *
      ∏ i : {i // t i = 2}, h i := by
  rw [← Fintype.prod_fiberwise t h, Fin.prod_univ_three]

lemma factor {a b U₀ U₁ U₂ V₀ V₁ V₂ : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a)
    (hV₀ : 0 < V₀) (hV₁ : 0 < V₁)
    (cU₀ : Nat.Coprime U₀ a ∧ Nat.Coprime U₀ b) (cV₀ : Nat.Coprime V₀ a ∧ Nat.Coprime V₀ b)
    (cU₁ : ∀ c, Nat.Coprime a c → Nat.Coprime U₁ c) (cV₁ : ∀ c, Nat.Coprime a c → Nat.Coprime V₁ c)
    (cU₂ : ∀ c, Nat.Coprime b c → Nat.Coprime U₂ c) (cV₂ : ∀ c, Nat.Coprime b c → Nat.Coprime V₂ c)
    (h : b * (U₀ * U₁ * U₂) = a * (V₀ * V₁ * V₂)) :
    U₀ = V₀ ∧ U₁ = a * V₁ ∧ V₂ = b * U₂ := by
  have h1 : U₁ = a * V₁ := by
    apply Nat.dvd_antisymm
    · have hc : Nat.Coprime U₁ (V₀ * V₂) :=
        Nat.Coprime.mul_right (cU₁ _ cV₀.1.symm) (cU₁ _ (cV₂ a hab.symm).symm)
      refine hc.dvd_of_dvd_mul_right ⟨b * U₀ * U₂, ?_⟩
      calc a * V₁ * (V₀ * V₂) = a * (V₀ * V₁ * V₂) := by ring
        _ = b * (U₀ * U₁ * U₂) := h.symm
        _ = U₁ * (b * U₀ * U₂) := by ring
    · have hac : Nat.Coprime a (b * U₀ * U₂) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_right hab cU₀.1.symm) (cU₂ a hab.symm).symm
      have hc : Nat.Coprime (a * V₁) (b * U₀ * U₂) := Nat.Coprime.mul_left hac (cV₁ _ hac)
      refine hc.dvd_of_dvd_mul_right ⟨V₀ * V₂, ?_⟩
      calc U₁ * (b * U₀ * U₂) = b * (U₀ * U₁ * U₂) := by ring
        _ = a * (V₀ * V₁ * V₂) := h
        _ = a * V₁ * (V₀ * V₂) := by ring
  have h0 : U₀ = V₀ := by
    apply Nat.dvd_antisymm
    · have hc : Nat.Coprime U₀ (a * V₁ * V₂) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_right cU₀.1 (cV₁ _ cU₀.1.symm).symm)
          (cV₂ _ cU₀.2.symm).symm
      refine hc.dvd_of_dvd_mul_right ⟨b * U₁ * U₂, ?_⟩
      calc V₀ * (a * V₁ * V₂) = a * (V₀ * V₁ * V₂) := by ring
        _ = b * (U₀ * U₁ * U₂) := h.symm
        _ = U₀ * (b * U₁ * U₂) := by ring
    · have hc : Nat.Coprime V₀ (b * U₁ * U₂) :=
        Nat.Coprime.mul_right (Nat.Coprime.mul_right cV₀.2 (cU₁ _ cV₀.1.symm).symm)
          (cU₂ _ cV₀.2.symm).symm
      refine hc.dvd_of_dvd_mul_right ⟨a * V₁ * V₂, ?_⟩
      calc U₀ * (b * U₁ * U₂) = b * (U₀ * U₁ * U₂) := by ring
        _ = a * (V₀ * V₁ * V₂) := h
        _ = V₀ * (a * V₁ * V₂) := by ring
  refine ⟨h0, h1, ?_⟩
  subst h0 h1
  have hpos : 0 < a * U₀ * V₁ := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc a * U₀ * V₁ * V₂ = a * (U₀ * V₁ * V₂) := by ring
    _ = b * (U₀ * (a * V₁) * U₂) := h.symm
    _ = a * U₀ * V₁ * (b * U₂) := by ring

lemma val_eq (A₀ A₁ A₂ B₀ B₁ B₂ : ℝ) (U₀ U₁ U₂ V₀ V₁ V₂ : ℕ) :
    A₀ * A₁ * A₂ * (B₀ * B₁ * B₂) / Real.sqrt (((U₀ * U₁ * U₂) * (V₀ * V₁ * V₂) : ℕ) : ℝ) =
      A₀ * B₀ / Real.sqrt ((U₀ * V₀ : ℕ) : ℝ) * (A₁ * B₁ / Real.sqrt ((U₁ * V₁ : ℕ) : ℝ)) *
        (B₂ * A₂ / Real.sqrt ((V₂ * U₂ : ℕ) : ℝ)) := by
  have : (((U₀ * U₁ * U₂) * (V₀ * V₁ * V₂) : ℕ) : ℝ) =
      ((U₀ * V₀ : ℕ) : ℝ) * ((U₁ * V₁ : ℕ) : ℝ) * ((V₂ * U₂ : ℕ) : ℝ) := by
    push_cast; ring
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma mainCfg_of_mainT {a b : ℕ} (hab : Nat.Coprime a b) (x : ι → ℕ) (y : κ → ℕ)
    (hx : ∀ i, IsPrimePow (x i))
    (h : MainT (fun i => typ a b (x i)) (fun j => typ a b (y j))) : MainCfg a b x y := by
  obtain ⟨hc, h2, h1⟩ := h
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · rw [Fintype.card_subtype, Fintype.card_subtype] at hc
    convert hc using 2 <;> ext i <;> simp [typ_eq_zero, Nat.coprime_mul_iff_right]
  · by_cases hxa : Nat.Coprime (x i) a
    · have := h2 i
      rw [Ne, typ_eq_two] at this
      tauto
    · exact (pp_aux (hx i) hxa).1 b hab
  · have := h1 j
    rwa [Ne, typ_eq_one, not_not] at this

/-- The summand of the left-hand side. -/
def F (a b : ℕ) (X : ℝ) (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  if b * ∏ i, x i = a * ∏ j, y j ∧ (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ X ∧
      ¬ MainCfg a b x y then
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
      Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
  else 0

/-- The summand of `sum1`. -/
def g1 (X : ℝ) (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  if (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ X ∧ ∏ i, x i = ∏ j, y j then
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
      Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
  else 0

/-- The summand of `sum2`. -/
def g2 (a : ℕ) (x : ι → ℕ) (y : κ → ℕ) : ℝ :=
  if ∏ i, x i = a * ∏ j, y j ∧ (∀ i, ∀ p ∈ (x i).primeFactors, p ∣ a) ∧
      (∀ j, ∀ p ∈ (y j).primeFactors, p ∣ a) then
    (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
      Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
  else 0

lemma g1_nonneg (X : ℝ) (x : ι → ℕ) (y : κ → ℕ) : 0 ≤ g1 X x y := by
  unfold g1
  split_ifs
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
  · exact le_rfl

lemma g2_nonneg (a : ℕ) (x : ι → ℕ) (y : κ → ℕ) : 0 ≤ g2 a x y := by
  unfold g2
  split_ifs
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)) (Real.sqrt_nonneg _)
  · exact le_rfl

/-- A nonzero term of the left-hand side, with types `tx, ty`, is the product of the three
corresponding terms, and `tx, ty` is not a main type assignment. -/
lemma term {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (X : ℝ)
    (tx : ι → Fin 3) (ty : κ → Fin 3) (x : ι → ℕ) (y : κ → ℕ)
    (htx : ∀ i, typ a b (x i) = tx i) (hty : ∀ j, typ a b (y j) = ty j)
    (hF : F a b X x y ≠ 0) :
    ¬ MainT tx ty ∧ F a b X x y =
      g1 X (fun i : {i // tx i = 0} => x i) (fun j : {j // ty j = 0} => y j) *
        g2 a (fun i : {i // tx i = 1} => x i) (fun j : {j // ty j = 1} => y j) *
        g2 b (fun j : {j // ty j = 2} => y j) (fun i : {i // tx i = 2} => x i) := by
  have hF' := hF
  unfold F at hF'
  obtain ⟨⟨heq, hX, hM⟩, hv⟩ := ite_ne_right_iff.1 hF'
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 (div_ne_zero_iff.1 hv).1
  have hxpp : ∀ i, IsPrimePow (x i) := fun i =>
    vonMangoldt_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hA i (Finset.mem_univ i))
  have hypp : ∀ j, IsPrimePow (y j) := fun j =>
    vonMangoldt_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hB j (Finset.mem_univ j))
  refine ⟨?_, ?_⟩
  · obtain rfl : tx = fun i => typ a b (x i) := funext fun i => (htx i).symm
    obtain rfl : ty = fun j => typ a b (y j) := funext fun j => (hty j).symm
    exact fun hT => hM (mainCfg_of_mainT hab x y hxpp hT)
  have hsx := prod_split3 tx x
  have hsy := prod_split3 ty y
  have cU₀ : Nat.Coprime (∏ i : {i // tx i = 0}, x i) a ∧
      Nat.Coprime (∏ i : {i // tx i = 0}, x i) b :=
    ⟨Nat.coprime_fintype_prod_left_iff.2 fun i => (typ_eq_zero.1 ((htx i).trans i.2)).1,
      Nat.coprime_fintype_prod_left_iff.2 fun i => (typ_eq_zero.1 ((htx i).trans i.2)).2⟩
  have cV₀ : Nat.Coprime (∏ j : {j // ty j = 0}, y j) a ∧
      Nat.Coprime (∏ j : {j // ty j = 0}, y j) b :=
    ⟨Nat.coprime_fintype_prod_left_iff.2 fun j => (typ_eq_zero.1 ((hty j).trans j.2)).1,
      Nat.coprime_fintype_prod_left_iff.2 fun j => (typ_eq_zero.1 ((hty j).trans j.2)).2⟩
  have cU₁ : ∀ c, Nat.Coprime a c → Nat.Coprime (∏ i : {i // tx i = 1}, x i) c := fun c hc =>
    Nat.coprime_fintype_prod_left_iff.2 fun i =>
      (pp_aux (hxpp i) (typ_eq_one.1 ((htx i).trans i.2))).1 c hc
  have cV₁ : ∀ c, Nat.Coprime a c → Nat.Coprime (∏ j : {j // ty j = 1}, y j) c := fun c hc =>
    Nat.coprime_fintype_prod_left_iff.2 fun j =>
      (pp_aux (hypp j) (typ_eq_one.1 ((hty j).trans j.2))).1 c hc
  have cU₂ : ∀ c, Nat.Coprime b c → Nat.Coprime (∏ i : {i // tx i = 2}, x i) c := fun c hc =>
    Nat.coprime_fintype_prod_left_iff.2 fun i =>
      (pp_aux (hxpp i) (typ_eq_two.1 ((htx i).trans i.2)).2).1 c hc
  have cV₂ : ∀ c, Nat.Coprime b c → Nat.Coprime (∏ j : {j // ty j = 2}, y j) c := fun c hc =>
    Nat.coprime_fintype_prod_left_iff.2 fun j =>
      (pp_aux (hypp j) (typ_eq_two.1 ((hty j).trans j.2)).2).1 c hc
  have hV₀ : 0 < ∏ j : {j // ty j = 0}, y j := Finset.prod_pos fun j _ => (hypp j).pos
  have hV₁ : 0 < ∏ j : {j // ty j = 1}, y j := Finset.prod_pos fun j _ => (hypp j).pos
  have hpos : 0 < (∏ i, x i) * ∏ j, y j :=
    Nat.mul_pos (Finset.prod_pos fun i _ => (hxpp i).pos) (Finset.prod_pos fun j _ => (hypp j).pos)
  obtain ⟨e0, e1, e2⟩ := factor hab ha hV₀ hV₁ cU₀ cV₀ cU₁ cV₁ cU₂ cV₂ (by
    rw [hsx, hsy] at heq; exact heq)
  have hle : (∏ i : {i // tx i = 0}, x i) * (∏ j : {j // ty j = 0}, y j) ≤
      (∏ i, x i) * ∏ j, y j :=
    Nat.le_of_dvd hpos ⟨(∏ i : {i // tx i = 1}, x i) * (∏ i : {i // tx i = 2}, x i) *
      ((∏ j : {j // ty j = 1}, y j) * (∏ j : {j // ty j = 2}, y j)), by rw [hsx, hsy]; ring⟩
  simp only [F, g1, g2]
  rw [ite_eq_left ⟨heq, hX, hM⟩, ite_eq_left ⟨le_trans (Nat.cast_le.2 hle) hX, e0⟩,
    ite_eq_left ⟨e1, fun i => (pp_aux (hxpp i) (typ_eq_one.1 ((htx i).trans i.2))).2,
      fun j => (pp_aux (hypp j) (typ_eq_one.1 ((hty j).trans j.2))).2⟩,
    ite_eq_left ⟨e2, fun j => (pp_aux (hypp j) (typ_eq_two.1 ((hty j).trans j.2)).2).2,
      fun i => (pp_aux (hxpp i) (typ_eq_two.1 ((htx i).trans i.2)).2).2⟩,
    hsx, hsy, prod_split3 tx (fun i => vonMangoldt (x i)),
    prod_split3 ty (fun j => vonMangoldt (y j))]
  exact val_eq _ _ _ _ _ _ _ _ _ _ _ _

lemma mul_sum_prod {α β : Type*} (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ) :
    (∑ x ∈ s, f x) * (∑ y ∈ t, g y) = ∑ q ∈ s ×ˢ t, f q.1 * g q.2 := by
  rw [Finset.sum_mul_sum, Finset.sum_product]

lemma expand {α₀ β₀ α₁ β₁ α₂ β₂ : Type*} (s₀ : Finset α₀) (t₀ : Finset β₀) (s₁ : Finset α₁)
    (t₁ : Finset β₁) (s₂ : Finset α₂) (t₂ : Finset β₂) (f₀ : α₀ → β₀ → ℝ) (f₁ : α₁ → β₁ → ℝ)
    (f₂ : α₂ → β₂ → ℝ) :
    (∑ x ∈ s₀, ∑ y ∈ t₀, f₀ x y) * (∑ x ∈ s₁, ∑ y ∈ t₁, f₁ x y) *
        (∑ x ∈ s₂, ∑ y ∈ t₂, f₂ x y) =
      ∑ q ∈ ((s₀ ×ˢ t₀) ×ˢ (s₁ ×ˢ t₁)) ×ˢ (s₂ ×ˢ t₂),
        f₀ q.1.1.1 q.1.1.2 * f₁ q.1.2.1 q.1.2.2 * f₂ q.2.1 q.2.2 := by
  rw [← Finset.sum_product' s₀ t₀ f₀, ← Finset.sum_product' s₁ t₁ f₁,
    ← Finset.sum_product' s₂ t₂ f₂, mul_sum_prod, mul_sum_prod]

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

variable [DecidableEq ι] [DecidableEq κ]

/-- The bound for a fixed type assignment `tx, ty`. -/
lemma fiber_le {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) (B : ℕ) (X : ℝ)
    (tx : ι → Fin 3) (ty : κ → Fin 3) :
    ∑ p ∈ (Fintype.piFinset (fun _ : ι => Finset.Icc 1 B) ×ˢ
        Fintype.piFinset (fun _ : κ => Finset.Icc 1 B)).filter
        (fun p => ((fun i => typ a b (p.1 i)), (fun j => typ a b (p.2 j))) = (tx, ty)),
      F a b X p.1 p.2 ≤
    if ¬ MainT tx ty then
      sum1 {i // tx i = 0} {j // ty j = 0} B X * sum2 {i // tx i = 1} {j // ty j = 1} a B *
        sum2 {j // ty j = 2} {i // tx i = 2} b B
    else 0 := by
  set s := (Fintype.piFinset (fun _ : ι => Finset.Icc 1 B) ×ˢ
        Fintype.piFinset (fun _ : κ => Finset.Icc 1 B)).filter
        (fun p => ((fun i => typ a b (p.1 i)), (fun j => typ a b (p.2 j))) = (tx, ty)) with hs
  have key : ∀ p ∈ s, F a b X p.1 p.2 ≠ 0 → ¬ MainT tx ty ∧ F a b X p.1 p.2 =
      g1 X (fun i : {i // tx i = 0} => p.1 i) (fun j : {j // ty j = 0} => p.2 j) *
        g2 a (fun i : {i // tx i = 1} => p.1 i) (fun j : {j // ty j = 1} => p.2 j) *
        g2 b (fun j : {j // ty j = 2} => p.2 j) (fun i : {i // tx i = 2} => p.1 i) := by
    intro p hp hF
    have ht := (Finset.mem_filter.1 hp).2
    rw [Prod.mk.injEq] at ht
    exact term ha hab X tx ty p.1 p.2 (fun i => congrFun ht.1 i) (fun j => congrFun ht.2 j) hF
  by_cases hT : MainT tx ty
  · rw [ite_eq_right (not_not.2 hT)]
    refine le_of_eq (Finset.sum_eq_zero fun p hp => ?_)
    by_contra hF
    exact (key p hp hF).1 hT
  · rw [ite_eq_left hT]
    classical
    refine le_of_le_of_eq ?_ (expand (Fintype.piFinset fun _ : {i // tx i = 0} => Finset.Icc 1 B)
      (Fintype.piFinset fun _ : {j // ty j = 0} => Finset.Icc 1 B)
      (Fintype.piFinset fun _ : {i // tx i = 1} => Finset.Icc 1 B)
      (Fintype.piFinset fun _ : {j // ty j = 1} => Finset.Icc 1 B)
      (Fintype.piFinset fun _ : {j // ty j = 2} => Finset.Icc 1 B)
      (Fintype.piFinset fun _ : {i // tx i = 2} => Finset.Icc 1 B) (g1 X) (g2 a) (g2 b)).symm
    refine Finset.sum_le_sum_of_injOn (fun p : (ι → ℕ) × (κ → ℕ) =>
      (((fun i : {i // tx i = 0} => p.1 i, fun j : {j // ty j = 0} => p.2 j),
        (fun i : {i // tx i = 1} => p.1 i, fun j : {j // ty j = 1} => p.2 j)),
        (fun j : {j // ty j = 2} => p.2 j, fun i : {i // tx i = 2} => p.1 i))) ?_ ?_ ?_ ?_
    · intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨⟨h0, k0⟩, h1, k1⟩, k2, h2⟩ := h
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · rcases fin3_cases (tx i) with hi | hi | hi
        · exact congrFun h0 ⟨i, hi⟩
        · exact congrFun h1 ⟨i, hi⟩
        · exact congrFun h2 ⟨i, hi⟩
      · rcases fin3_cases (ty j) with hj | hj | hj
        · exact congrFun k0 ⟨j, hj⟩
        · exact congrFun k1 ⟨j, hj⟩
        · exact congrFun k2 ⟨j, hj⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      have hp' := (Finset.mem_filter.1 hp).1
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hp' ⊢
      exact ⟨⟨⟨fun i => hp'.1 i, fun j => hp'.2 j⟩, fun i => hp'.1 i, fun j => hp'.2 j⟩,
        fun j => hp'.2 j, fun i => hp'.1 i⟩
    · intro p hp
      dsimp only
      by_cases hF : F a b X p.1 p.2 = 0
      · rw [hF]
        exact mul_nonneg (mul_nonneg (g1_nonneg _ _ _) (g2_nonneg _ _ _)) (g2_nonneg _ _ _)
      · exact le_of_eq (key p hp hF).2
    · intro q _ _
      exact mul_nonneg (mul_nonneg (g1_nonneg _ _ _) (g2_nonneg _ _ _)) (g2_nonneg _ _ _)

end SplitAux

open SplitAux in
/-- The non-main part of the diagonal sum is at most the sum over the non-main type
assignments of the products of the sums for (1apr.8), (1apr.9) and (1apr.10). -/
theorem split_le (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (B : ℕ) (X : ℝ) :
    ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B),
        (if b * ∏ i, x i = a * ∏ j, y j ∧ (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ) ≤ X ∧
            ¬ MainCfg a b x y then
          (∏ i, vonMangoldt (x i)) * (∏ j, vonMangoldt (y j)) /
            Real.sqrt (((∏ i, x i) * ∏ j, y j : ℕ) : ℝ)
        else 0) ≤
      ∑ tx : ι → Fin 3, ∑ ty : κ → Fin 3,
        if ¬ MainT tx ty then
          sum1 {i // tx i = 0} {j // ty j = 0} B X * sum2 {i // tx i = 1} {j // ty j = 1} a B *
            sum2 {j // ty j = 2} {i // tx i = 2} b B
        else 0 := by
  change ∑ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc 1 B),
      ∑ y ∈ Fintype.piFinset (fun _ : κ => Finset.Icc 1 B), F a b X x y ≤ _
  rw [← Finset.sum_product', ← Finset.sum_fiberwise _
    (fun p : (ι → ℕ) × (κ → ℕ) => ((fun i => typ a b (p.1 i)), (fun j => typ a b (p.2 j)))),
    Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun tx _ => Finset.sum_le_sum fun ty _ => fiber_le ha hab B X tx ty

end TwistedCorrelations.Proof.Sec4
