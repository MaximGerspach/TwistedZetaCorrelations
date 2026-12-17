/-
  Section 5 of the paper: Proposition 5.2 [Prop4.2].

  Proof, following the paper.  By [LemmaD1],
  `C = N(T)/√(ab) Σ_𝒮 M(T; 𝒮, φ)(k(𝐡) + ε_𝒮) + O(errI)`.  By `Sec5.Mterm_eq`,
  `M(T; 𝒮, φ) = Σ_{𝓘,𝓙} Σ_{m₀} (−1/log T)^{|𝒮±|} ∏_{𝒜∪ℬ} Λ(m₀) · inner(m₀)`, and
  `(−1/log T)^{|𝒮±|} (log T)^{2u} ∏_{𝒜∪ℬ} Λ(m₀) = ∏_{𝒜∪ℬ} (−Λ(m₀)/log T)` since
  `|𝒮±| = |𝒜| + |ℬ| + 2u`.  By [LemmaMT.1], `inner(m₀) = (log T)^{2u} (oint(m₀) + O(1/log T))`,
  so `M(T; 𝒮, φ) = Σ_{𝓘,𝓙} Σ_{m₀} ∏_{𝒜∪ℬ} (−Λ(m₀)/log T) (oint(m₀) + O(1/log T))`.  The errors,
  and the terms with `ε_𝒮 = O(1/log T)`, are `≪ (1/log T) ∏_{p | ab} log p/log T` by
  `Sec5.weights_le` (`|oint| ≤ u! M`), which `N(T)/√(ab)` turns into `O(errI)`; this is the
  paper's "bounded by Lemma 4.1, as in the proof of Proposition 4.2".  The main terms add up
  to `k(𝐡) MPtil = k(𝐡) MP` (`Sec5.MPtil_eq`, with `σ ≤ 2 - δ < 2`).
-/
import LeanAI.TwistedCorrelations.Proof.RefiningDiagonal
import LeanAI.TwistedCorrelations.Proof.Sec5.LemmaMT1
import LeanAI.TwistedCorrelations.Proof.Sec5.MSplit
import LeanAI.TwistedCorrelations.Proof.Sec5.Regroup

open scoped ContDiff BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5.Prop42Aux

/-- `|𝒮±| = |𝒜| + |ℬ| + 2u` with `𝒜 = 𝒮₊ \ 𝓘`, `ℬ = 𝒮₋ \ 𝓙`. -/
theorem numS_eq_card {n : ℕ} (S : Fin n → Kind) (I J : Finset (Fin n))
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) (hIJ : I.card = J.card) :
    numS S = ((Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
        (Finset.univ.filter (fun j => S j = Kind.minus) \ J)).card + 2 * I.card := by
  have hd : Disjoint (Finset.univ.filter (fun i => S i = Kind.plus))
      (Finset.univ.filter (fun j => S j = Kind.minus)) := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
  have hu : Finset.univ.filter (fun j => S j ≠ Kind.zero) =
      Finset.univ.filter (fun i => S i = Kind.plus) ∪
        Finset.univ.filter (fun j => S j = Kind.minus) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases S j <;> simp
  have hIs : I ⊆ Finset.univ.filter (fun i => S i = Kind.plus) := fun i hi => by simp [hI i hi]
  have hJs : J ⊆ Finset.univ.filter (fun j => S j = Kind.minus) := fun j hj => by simp [hJ j hj]
  rw [numS, hu, Finset.card_union_of_disjoint hd,
    Finset.card_union_of_disjoint (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]
  have h1 := Finset.card_sdiff_add_card_eq_card hIs
  have h2 := Finset.card_sdiff_add_card_eq_card hJs
  omega

/-- `(-1/L)^{|s| + 2u} ∏_s f = ∏_s (-f/L) · L^{-2u}`. -/
theorem weight_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (L : ℝ) (u N : ℕ)
    (hN : N = s.card + 2 * u) :
    ((-1 / L : ℝ) : ℂ) ^ N * ∏ i ∈ s, ((f i : ℝ) : ℂ) =
      (∏ i ∈ s, ((-(f i / L) : ℝ) : ℂ)) * (1 / ((L ^ (2 * u) : ℝ) : ℂ)) := by
  subst hN
  have : ∀ i ∈ s, ((-(f i / L) : ℝ) : ℂ) = ((-1 / L : ℝ) : ℂ) * ((f i : ℝ) : ℂ) := by
    intro i _; push_cast; ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, pow_add]
  have h2 : ((-1 / L : ℝ) : ℂ) ^ (2 * u) = 1 / ((L ^ (2 * u) : ℝ) : ℂ) := by
    push_cast; rw [pow_mul, pow_mul]; ring
  rw [h2]; ring

/-- The bound for one triple `(𝒮, 𝓘, 𝓙)`. -/
theorem term_le {ι : Type*} (s : Finset ι) (X W inn oi : ι → ℂ) (k e : ℂ) {L c₁ c₂ B Q : ℝ}
    (hL : 1 ≤ L) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hB : 0 ≤ B)
    (hX : ∀ i ∈ s, X i = W i * inn i)
    (h1 : ∀ i ∈ s, ‖inn i - oi i‖ ≤ c₂ / L)
    (h2 : ∀ i ∈ s, ‖oi i‖ ≤ B)
    (he : ‖e‖ ≤ c₁ / L)
    (hW : ∑ i ∈ s, ‖W i‖ ≤ Q) :
    ‖(∑ i ∈ s, X i) * (k + e) - k * ∑ i ∈ s, W i * oi i‖ ≤
      Q * (c₂ * (‖k‖ + c₁) + B * c₁) / L := by
  have hL0 : 0 < L := by linarith
  have hK : 0 ≤ (c₂ * (‖k‖ + c₁) + B * c₁) / L :=
    div_nonneg (add_nonneg (mul_nonneg hc₂ (add_nonneg (norm_nonneg _) hc₁))
      (mul_nonneg hB hc₁)) hL0.le
  have heq : (∑ i ∈ s, X i) * (k + e) - k * ∑ i ∈ s, W i * oi i =
      ∑ i ∈ s, W i * ((inn i - oi i) * (k + e) + oi i * e) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hX i hi]; ring
  have hke : ‖k + e‖ ≤ ‖k‖ + c₁ := by
    have : c₁ / L ≤ c₁ := div_le_self hc₁ hL
    calc ‖k + e‖ ≤ ‖k‖ + ‖e‖ := norm_add_le _ _
      _ ≤ ‖k‖ + c₁ := by linarith
  rw [heq]
  calc ‖∑ i ∈ s, W i * ((inn i - oi i) * (k + e) + oi i * e)‖
      ≤ ∑ i ∈ s, ‖W i‖ * ((c₂ * (‖k‖ + c₁) + B * c₁) / L) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ‖(inn i - oi i) * (k + e) + oi i * e‖
            ≤ ‖inn i - oi i‖ * ‖k + e‖ + ‖oi i‖ * ‖e‖ := by
              refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
          _ ≤ c₂ / L * (‖k‖ + c₁) + B * (c₁ / L) :=
              add_le_add (mul_le_mul (h1 i hi) hke (norm_nonneg _) (div_nonneg hc₂ hL0.le))
                (mul_le_mul (h2 i hi) he (norm_nonneg _) hB)
          _ = (c₂ * (‖k‖ + c₁) + B * c₁) / L := by ring
    _ = (∑ i ∈ s, ‖W i‖) * ((c₂ * (‖k‖ + c₁) + B * c₁) / L) := by rw [Finset.sum_mul]
    _ ≤ Q * ((c₂ * (‖k‖ + c₁) + B * c₁) / L) := mul_le_mul_of_nonneg_right hW hK
    _ = Q * (c₂ * (‖k‖ + c₁) + B * c₁) / L := by ring

/-- `|oint| ≤ u! · M · vol([0,1]^u)`. -/
theorem norm_oint_le {n : ℕ} {M : ℝ} {ψ : (Fin n → ℝ) → ℂ} (hψ : ∀ ξ, ‖ψ ξ‖ ≤ M) (T : ℝ)
    (S : Fin n → Kind) (m₀ : Fin n → ℕ) (I J : Finset (Fin n)) :
    ‖oint T ψ S m₀ I J‖ ≤
      Fintype.card (I ≃ J) * (M * volume.real (Set.Icc (0 : I → ℝ) 1)) := by
  unfold oint
  calc ‖∑ e : I ≃ J, ∫ y in Set.Icc (0 : I → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) * ψ (Xtil T S m₀ e y)‖
      ≤ ∑ e : I ≃ J, ‖∫ y in Set.Icc (0 : I → ℝ) 1, ((∏ i, y i : ℝ) : ℂ) *
          ψ (Xtil T S m₀ e y)‖ := norm_sum_le _ _
    _ ≤ ∑ _e : I ≃ J, M * volume.real (Set.Icc (0 : I → ℝ) 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun y hy => ?_
        have h0 : 0 ≤ ∏ i, y i := Finset.prod_nonneg fun i _ => hy.1 i
        have h1 : ∏ i, y i ≤ 1 := Finset.prod_le_one (fun i _ => hy.1 i) fun i _ => hy.2 i
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
        calc (∏ i, y i) * ‖ψ (Xtil T S m₀ e y)‖ ≤ 1 * M :=
              mul_le_mul h1 (hψ _) (norm_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = Fintype.card (I ≃ J) * (M * volume.real (Set.Icc (0 : I → ℝ) 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- `Σ_{m₀} |∏_{𝒜∪ℬ} (-Λ(m₀)/log T)| ≤ C ∏_{p | ab} log p/log T` from the bound for
`Σ_{m₀} ∏_{𝒜∪ℬ} Λ(m₀)`. -/
theorem sum_norm_prod_le {ι κ : Type*} [DecidableEq κ] (D : Finset ι) (A B : Finset κ)
    (hAB : Disjoint A B) (f : ι → κ → ℝ) (hf : ∀ x i, 0 ≤ f x i) {L C P : ℝ} (hL : 0 < L)
    (hW : ∑ x ∈ D, ∏ i ∈ A ∪ B, f x i ≤ C * L ^ (A.card + B.card) * P) :
    ∑ x ∈ D, ‖∏ i ∈ A ∪ B, ((-(f x i / L) : ℝ) : ℂ)‖ ≤ C * P := by
  have h : ∀ x ∈ D, ‖∏ i ∈ A ∪ B, ((-(f x i / L) : ℝ) : ℂ)‖ =
      (∏ i ∈ A ∪ B, f x i) / L ^ (A.card + B.card) := by
    intro x _
    rw [norm_prod, ← Finset.card_union_of_disjoint hAB, ← Finset.prod_const,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_of_nonneg (hf x i),
      abs_of_pos hL]
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, div_le_iff₀ (by positivity)]
  calc _ ≤ C * L ^ (A.card + B.card) * P := hW
    _ = C * P * L ^ (A.card + B.card) := by ring

/-- The norm of a triple sum. -/
theorem norm_sum3_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (t : α → β → γ → ℂ)
    (K : α → β → γ → ℝ) (h : ∀ x y z, ‖t x y z‖ ≤ K x y z) :
    ‖∑ x, ∑ y, ∑ z, t x y z‖ ≤ ∑ x, ∑ y, ∑ z, K x y z :=
  (norm_sum_le _ _).trans <| Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans <|
    Finset.sum_le_sum fun y _ => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun z _ => h x y z

/-- The main terms: `Σ_𝒮 M(T; 𝒮, φ)(k + ε_𝒮) - k MPtil ≪ (1/log T) ∏_{p | ab} log p/log T`. -/
theorem err_le {n : ℕ} {T σ : ℝ} (hT : 1 < T) (hL1 : 1 ≤ Real.log T) {ψ : (Fin n → ℝ) → ℂ}
    (hs : SuppIn σ ψ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {M c₁ c₂ c₃ P : ℝ} (hM : ∀ ξ, ‖ψ ξ‖ ≤ M)
    (hM0 : 0 ≤ M) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hP0 : 0 ≤ P)
    (k : ℂ) (ε : (Fin n → Kind) → ℂ) (hε : ∀ S, ‖ε S‖ ≤ c₁ / Real.log T)
    (hMT : ∀ (S : Fin n → Kind) (I J : Finset (Fin n)), (∀ i ∈ I, S i = Kind.plus) →
      (∀ j ∈ J, S j = Kind.minus) → I.card = J.card → ∀ m₀ : Fin n → ℕ,
      ‖1 / ((Real.log T ^ (2 * I.card) : ℝ) : ℂ) * inner T a b ψ S I J m₀ - oint T ψ S m₀ I J‖ ≤
        c₂ / Real.log T)
    (hW : ∀ (S : Fin n → Kind) (I J : Finset (Fin n)),
      ∑ m₀ ∈ Dset S I J a b,
          ∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
              (Finset.univ.filter (fun j => S j = Kind.minus) \ J), vonMangoldt (m₀ i) ≤
        c₃ * Real.log T ^ ((Finset.univ.filter (fun i => S i = Kind.plus) \ I).card +
            (Finset.univ.filter (fun j => S j = Kind.minus) \ J).card) * P) :
    ‖∑ S, Mterm T a b ψ S * (k + ε S) - k * MPtil T a b ψ‖ ≤
      (∑ _S : Fin n → Kind, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        c₃ * (c₂ * (‖k‖ + c₁) +
          Fintype.card (I ≃ J) * (M * volume.real (Set.Icc (0 : I → ℝ) 1)) * c₁)) * P /
        Real.log T := by
  have hL0 : 0 < Real.log T := by linarith
  rw [MPtil]
  simp only [Mterm_eq hT hs ha hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine norm_sum3_le _ _ fun S I J => ?_
  have hB : (0 : ℝ) ≤ Fintype.card (I ≃ J) * (M * volume.real (Set.Icc (0 : I → ℝ) 1)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hM0 measureReal_nonneg)
  by_cases hc : (∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
    have hnum := numS_eq_card S I J hc.1 hc.2.1 hc.2.2
    have hdisj : Disjoint (Finset.univ.filter (fun i => S i = Kind.plus) \ I)
        (Finset.univ.filter (fun j => S j = Kind.minus) \ J) := by
      refine Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset ?_
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
    refine (term_le (Dset S I J a b) _
      (fun m₀ => ∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
          (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
        ((-(vonMangoldt (m₀ i) / Real.log T) : ℝ) : ℂ))
      (fun m₀ => 1 / ((Real.log T ^ (2 * I.card) : ℝ) : ℂ) * inner T a b ψ S I J m₀)
      (fun m₀ => oint T ψ S m₀ I J) k (ε S) (Q := c₃ * P) hL1 hc₁ hc₂ hB
      ?_ ?_ ?_ (hε S) ?_).trans_eq ?_
    · intro m₀ _
      rw [weight_eq _ _ _ I.card _ hnum, mul_assoc]
    · intro m₀ _
      exact hMT S I J hc.1 hc.2.1 hc.2.2 m₀
    · intro m₀ _
      exact norm_oint_le hM T S m₀ I J
    · refine sum_norm_prod_le (Dset S I J a b) _ _ hdisj
        (fun (m₀ : Fin n → ℕ) (i : Fin n) => vonMangoldt (m₀ i))
        (fun _ _ => vonMangoldt_nonneg) hL0 ?_
      exact hW S I J
    · ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    simp only [zero_mul, mul_zero, sub_zero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg hc₃ (add_nonneg (mul_nonneg hc₂
      (add_nonneg (norm_nonneg _) hc₁)) (mul_nonneg hB hc₁))) hP0) hL0.le

end TwistedCorrelations.Proof.Sec5.Prop42Aux

namespace TwistedCorrelations.Proof

open Sec5.Prop42Aux in
/-- **Proposition 5.2** [Prop4.2]: the asymptotic formula for the unrestricted twisted
correlation, uniformly over `ψ` with `Tame M ψ`. -/
theorem Prop4_2 {n : ℕ} (hn : 0 < n) {g : Fin n → ℝ → ℂ} (hg : AreWeights g) {δ : ℝ}
    (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ) (M : ℝ) :
    ∃ C T₀ : ℝ, ∀ T, T₀ ≤ T → ∀ ψ : (Fin n → ℝ) → ℂ, Tame M ψ →
      ∀ (a b : ℕ) (σ : ℝ), RatHyp δ κ T a b σ → SuppIn σ ψ →
        numPrimeFactors a + numPrimeFactors b ≤ n →
        ‖Cpsi T ((a : ℝ) / b) ψ g -
            (N T : ℂ) * kOf g / Real.sqrt ((a : ℝ) * b) * MP T a b ψ‖ ≤ C * errI T a b := by
  obtain ⟨C₁, T₁, hD1⟩ := LemmaD1 hn hg hδ hκ M
  obtain ⟨C₂, T₂, hMT⟩ := LemmaMT_1 hn hδ hκ M
  obtain ⟨C₃, hW3⟩ := Sec5.weights_le n 3
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∑ _S : Fin n → Kind, ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
      |C₃| * (|C₂| * (‖kOf g‖ + |C₁|) +
        Fintype.card (I ≃ J) * (|M| * volume.real (Set.Icc (0 : I → ℝ) 1)) * |C₁|) :=
    ⟨_, rfl⟩
  refine ⟨C₁ + Q / (2 * Real.pi), max (max T₁ T₂) (max κ 3), ?_⟩
  intro T hT ψ hψ a b σ hr hs hω
  simp only [max_le_iff] at hT
  obtain ⟨⟨hT1, hT2⟩, hTκ, hT3⟩ := hT
  have hT0 : 0 < T := by linarith
  have hT1' : 1 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < Real.log T := by linarith
  have hb : 0 < b := hr.b_pos
  have ha : 0 < a := lt_of_lt_of_le hb hr.b_le_a
  have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    nlinarith
  -- `σ ≤ 2 - δ < 2` by (K2), and `ab ≤ κ T^σ ≤ T³`
  have hσ2 : σ < 2 := by
    have h := hr.k2
    unfold K2 at h
    have : 0 ≤ Real.log ((a : ℝ) * b) / Real.log T := div_nonneg (Real.log_nonneg hab1) hL0.le
    linarith
  have hab3 : (a : ℝ) * b ≤ T ^ (3 : ℝ) := by
    calc (a : ℝ) * b ≤ κ * T ^ σ := hr.ab_le
      _ ≤ T * T ^ (2 : ℝ) :=
        mul_le_mul hTκ (Real.rpow_le_rpow_of_exponent_le hT1'.le hσ2.le) (by positivity) hT0.le
      _ = T ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = 1 + 2 by norm_num, Real.rpow_add hT0, Real.rpow_one]
  -- [LemmaD1]
  obtain ⟨ε, hε, hD⟩ := hD1 T hT1 ψ hψ a b σ hr hs hω
  have hM : ∀ ξ, ‖ψ ξ‖ ≤ |M| := fun ξ => (hψ.1 ξ).trans (le_abs_self M)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by
    rw [hP]; exact Finset.prod_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg _) hL0.le
  -- the main terms: [LemmaMT.1] and the weights
  have hE : ‖∑ S, Mterm T a b ψ S * (kOf g + ε S) - kOf g * Sec5.MPtil T a b ψ‖ ≤
      Q * P / Real.log T := by
    rw [hQ]
    refine err_le hT1' hL1 hs ha hb hM (abs_nonneg M) (abs_nonneg C₁) (abs_nonneg C₂)
      (abs_nonneg C₃) hP0 (kOf g) ε
      (fun S => (hε S).trans (div_le_div_of_nonneg_right (le_abs_self _) hL0.le)) ?_ ?_
    · intro S I J hI hJ hIJ m₀
      exact (hMT T hT2 ψ hψ a b σ hr hs hω S I J hI hJ hIJ m₀).trans
        (div_le_div_of_nonneg_right (le_abs_self _) hL0.le)
    · intro S I J
      refine (hW3 T (by linarith) a b ha hb hr.coprime hab3 S I J).trans ?_
      rw [← hP]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) hP0
  have hsplit : Cpsi T ((a : ℝ) / b) ψ g -
      (N T : ℂ) * kOf g / Real.sqrt ((a : ℝ) * b) * MP T a b ψ =
      (Cpsi T ((a : ℝ) / b) ψ g -
        (N T : ℂ) / Real.sqrt ((a : ℝ) * b) * ∑ S, Mterm T a b ψ S * (kOf g + ε S)) +
      (N T : ℂ) / Real.sqrt ((a : ℝ) * b) *
        (∑ S, Mterm T a b ψ S * (kOf g + ε S) - kOf g * Sec5.MPtil T a b ψ) := by
    rw [Sec5.MPtil_eq T a b hψ hs hσ2]; ring
  have hN0 : 0 ≤ N T := mul_nonneg (div_nonneg hT0.le (by positivity)) hL0.le
  have hsq : 0 < Real.sqrt ((a : ℝ) * b) := Real.sqrt_pos.2 (by linarith)
  have hnorm : ‖((N T : ℂ) / (Real.sqrt ((a : ℝ) * b) : ℂ))‖ =
      N T / Real.sqrt ((a : ℝ) * b) := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hN0, abs_of_pos hsq]
  rw [hsplit]
  calc _ ≤ ‖Cpsi T ((a : ℝ) / b) ψ g -
        (N T : ℂ) / Real.sqrt ((a : ℝ) * b) * ∑ S, Mterm T a b ψ S * (kOf g + ε S)‖ +
      ‖(N T : ℂ) / Real.sqrt ((a : ℝ) * b) *
        (∑ S, Mterm T a b ψ S * (kOf g + ε S) - kOf g * Sec5.MPtil T a b ψ)‖ := norm_add_le _ _
    _ ≤ C₁ * errI T a b + N T / Real.sqrt ((a : ℝ) * b) * (Q * P / Real.log T) := by
        rw [norm_mul, hnorm]
        exact add_le_add hD (mul_le_mul_of_nonneg_left hE (div_nonneg hN0 hsq.le))
    _ = (C₁ + Q / (2 * Real.pi)) * errI T a b := by
        have : errI T a b = T / Real.sqrt ((a : ℝ) * b) * P := by rw [hP]; rfl
        rw [this, N]; field_simp

end TwistedCorrelations.Proof
