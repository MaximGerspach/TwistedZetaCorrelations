/-
  Section 5 of the paper, proof of Proposition 5.2 [Prop4.2]: `M(T; 𝒮, φ)` (2apr.6) as a sum
  over the entries `m₀` outside `𝓘 ∪ 𝓙` of the sums of [LemmaMT.1], and a bound for the
  weights of these `m₀`.

  `Mterm_eq`: in (2apr.6) the conditions `∏_{𝒮₊\𝓘} m = a`, `∏_{𝒮₋\𝓙} m = b`, `m = 1` on `𝒮₀` and
  the weight `∏_{𝒮± \ (𝓘∪𝓙)} Λ(m_j)` only involve the entries outside `𝓘 ∪ 𝓙`; group the `m`
  by these entries `m₀` (taken `= 1` on `𝓘 ∪ 𝓙`).  Terms with `∏_{𝒮₊\𝓘} m = a` have
  `m_i ∣ a`, so `m₀ ∈ Dset`.  All sums over `m` are finite on the support of `ψ`.
  `𝒮± \ (𝓘 ∪ 𝓙) = (𝒮₊ \ 𝓘) ∪ (𝒮₋ \ 𝓙)`.

  `weights_le`: `Σ_{m₀ ∈ Dset} ∏_{𝒜 ∪ ℬ} Λ(m₀) = (Σ_{∏_𝒜 m = a} ∏ Λ)(Σ_{∏_ℬ m = b} ∏ Λ)
  ≤ Λ^{*|𝒜|}(a) Λ^{*|ℬ|}(b)` (`Sec4.sum_prod_vonMangoldt_le`), and
  `Λ^{*r}(a) ≤ (r+1)! ∏_{p | a} log p · (log a)^{r - ω(a)}` (`Sec4.ConvAux.key`, `0` if
  `ω(a) > r`), with `log a ≤ K log T`.  This is how the paper bounds the error of [LemmaMT.1]
  "by Lemma 4.1, as in the proof of Proposition 4.2".
-/
import LeanAI.TwistedCorrelations.Proof.Sec5.Defs
import LeanAI.TwistedCorrelations.Proof.Sec4.Conv
import LeanAI.TwistedCorrelations.Proof.Sec4.DSplit

open scoped BigOperators
open MeasureTheory ArithmeticFunction

noncomputable section

namespace TwistedCorrelations.Proof.Sec5

namespace MSplitAux

/-- On the support of `ψ ∘ X_𝒮`, with `m = 1` on `𝒮₀`: `m_j ≤ T^σ`. -/
lemma lt_of_psi_ne_zero {n : ℕ} {T σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ}
    (hs : SuppIn σ ψ) (S : Fin n → Kind) {m : Fin n → ℕ} (hψ : ψ (X T S m) ≠ 0)
    (h0 : ∀ j, S j = Kind.zero → m j = 1) (j : Fin n) : m j < ⌈T ^ σ⌉₊ + 2 := by
  by_cases hSj : S j = Kind.zero
  · rw [h0 j hSj]; omega
  rcases Nat.eq_zero_or_pos (m j) with h | hpos
  · omega
  have hξ : |X T S m j| ≤ σ := (Finset.single_le_sum (f := fun i => |X T S m i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)).trans (hs _ hψ)
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hm1 : (1:ℝ) ≤ m j := by exact_mod_cast hpos
  have hlm : 0 ≤ Real.log (m j) := Real.log_nonneg hm1
  have habs : |X T S m j| = Real.log (m j) / Real.log T := by
    cases hS : S j with
    | plus => simp [X, X1, hS, abs_div, abs_of_nonneg hlm, abs_of_pos hlogT]
    | minus => simp [X, X1, hS, abs_div, abs_of_nonneg hlm, abs_of_pos hlogT]
    | zero => exact absurd hS hSj
  rw [habs, div_le_iff₀ hlogT] at hξ
  have h1 : (m j : ℝ) ≤ T ^ σ := by
    rw [← Real.exp_log (by linarith : (0:ℝ) < m j), Real.rpow_def_of_pos (by linarith)]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : (m j : ℝ) ≤ ⌈T ^ σ⌉₊ := h1.trans (Nat.le_ceil _)
  have h3 : m j ≤ ⌈T ^ σ⌉₊ := by exact_mod_cast h2
  omega

/-- `m` with its entries on `𝓘 ∪ 𝓙` replaced by `1`. -/
def proj {n : ℕ} (I J : Finset (Fin n)) (m : Fin n → ℕ) : Fin n → ℕ :=
  fun j => if j ∈ I ∪ J then 1 else m j

variable {n : ℕ} {S : Fin n → Kind} {I J : Finset (Fin n)}

lemma notMem_of_A (hJ : ∀ j ∈ J, S j = Kind.minus) {j : Fin n}
    (h : j ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I) : j ∉ I ∪ J := by
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  simp only [Finset.mem_union, not_or]
  refine ⟨h.2, fun hj => ?_⟩
  have := hJ j hj; rw [h.1] at this; exact Kind.noConfusion this

lemma notMem_of_B (hI : ∀ i ∈ I, S i = Kind.plus) {j : Fin n}
    (h : j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J) : j ∉ I ∪ J := by
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h
  simp only [Finset.mem_union, not_or]
  refine ⟨fun hj => ?_, h.2⟩
  have := hI j hj; rw [h.1] at this; exact Kind.noConfusion this

lemma notMem_A_of_IJ {j : Fin n} (hJ : ∀ j ∈ J, S j = Kind.minus) (h : j ∈ I ∪ J) :
    j ∉ Finset.univ.filter (fun i => S i = Kind.plus) \ I := fun h' => notMem_of_A hJ h' h

lemma notMem_B_of_IJ {j : Fin n} (hI : ∀ i ∈ I, S i = Kind.plus) (h : j ∈ I ∪ J) :
    j ∉ Finset.univ.filter (fun j => S j = Kind.minus) \ J := fun h' => notMem_of_B hI h' h

lemma one_of_mem_Dset {a b : ℕ} {m₀ : Fin n → ℕ} (hm₀ : m₀ ∈ Dset S I J a b) {j : Fin n}
    (hA : j ∉ Finset.univ.filter (fun i => S i = Kind.plus) \ I)
    (hB : j ∉ Finset.univ.filter (fun j => S j = Kind.minus) \ J) : m₀ j = 1 := by
  have := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hm₀).1 j
  rw [ite_eq_right hA, ite_eq_right hB] at this
  exact Finset.mem_singleton.1 this

lemma zero_iff (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) (j : Fin n) :
    S j = Kind.zero ↔ j ∉ I ∪ J ∧ j ∉ Finset.univ.filter (fun i => S i = Kind.plus) \ I ∧
      j ∉ Finset.univ.filter (fun j => S j = Kind.minus) \ J := by
  constructor
  · intro hS
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases Finset.mem_union.1 h with h | h
      · have := hI j h; rw [hS] at this; exact Kind.noConfusion this
      · have := hJ j h; rw [hS] at this; exact Kind.noConfusion this
    · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h).1).2
      rw [hS] at this; exact Kind.noConfusion this
    · have := (Finset.mem_filter.1 (Finset.mem_sdiff.1 h).1).2
      rw [hS] at this; exact Kind.noConfusion this
  · rintro ⟨hIJ, hA, hB⟩
    simp only [Finset.mem_union, not_or, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
      true_and, not_and, not_not] at hIJ hA hB
    cases hS : S j
    · exact absurd (hA hS) hIJ.1
    · exact absurd (hB hS) hIJ.2
    · rfl

/-- A term of `inner` for `m₀ ∈ Dset` has `m₀ = proj m`. -/
lemma eq_proj {a b : ℕ} (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    {m₀ m : Fin n → ℕ} (hm₀ : m₀ ∈ Dset S I J a b) (h : ∀ j, j ∉ I ∪ J → m j = m₀ j) :
    m₀ = proj I J m := by
  funext j
  by_cases hj : j ∈ I ∪ J
  · rw [proj, ite_eq_left hj]
    exact one_of_mem_Dset hm₀ (notMem_A_of_IJ hJ hj) (notMem_B_of_IJ hI hj)
  · rw [proj, ite_eq_right hj, h j hj]

lemma prod_proj_A (hJ : ∀ j ∈ J, S j = Kind.minus) {M : Type*} [CommMonoid M] (f : ℕ → M)
    (m : Fin n → ℕ) :
    (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, f (proj I J m i)) =
      ∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, f (m i) :=
  Finset.prod_congr rfl fun i hi => by rw [proj, ite_eq_right (notMem_of_A hJ hi)]

lemma prod_proj_B (hI : ∀ i ∈ I, S i = Kind.plus) {M : Type*} [CommMonoid M] (f : ℕ → M)
    (m : Fin n → ℕ) :
    (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, f (proj I J m j)) =
      ∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, f (m j) :=
  Finset.prod_congr rfl fun i hi => by rw [proj, ite_eq_right (notMem_of_B hI hi)]

lemma proj_mem_Dset_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) (m : Fin n → ℕ) :
    proj I J m ∈ Dset S I J a b ↔
      (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
      (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b ∧
      (∀ j, S j = Kind.zero → m j = 1) := by
  have hPA := prod_proj_A (I := I) hJ (fun k => k) m
  have hPB := prod_proj_B (J := J) hI (fun k => k) m
  rw [Dset, Finset.mem_filter, Fintype.mem_piFinset, hPA, hPB]
  constructor
  · rintro ⟨hpi, hP, hQ⟩
    refine ⟨hP, hQ, fun j hj => ?_⟩
    obtain ⟨hIJ, hA, hB⟩ := (zero_iff hI hJ j).1 hj
    have := hpi j
    rw [ite_eq_right hA, ite_eq_right hB, Finset.mem_singleton, proj, ite_eq_right hIJ] at this
    exact this
  · rintro ⟨hP, hQ, h0⟩
    refine ⟨fun j => ?_, hP, hQ⟩
    by_cases hA : j ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I
    · rw [ite_eq_left hA, proj, ite_eq_right (notMem_of_A hJ hA)]
      exact Nat.mem_divisors.2 ⟨hP ▸ Finset.dvd_prod_of_mem _ hA, ha.ne'⟩
    rw [ite_eq_right hA]
    by_cases hB : j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J
    · rw [ite_eq_left hB, proj, ite_eq_right (notMem_of_B hI hB)]
      exact Nat.mem_divisors.2 ⟨hQ ▸ Finset.dvd_prod_of_mem _ hB, hb.ne'⟩
    rw [ite_eq_right hB, Finset.mem_singleton]
    by_cases hIJ : j ∈ I ∪ J
    · rw [proj, ite_eq_left hIJ]
    · rw [proj, ite_eq_right hIJ]
      exact h0 j ((zero_iff hI hJ j).2 ⟨hIJ, hA, hB⟩)

/-- The weight: `∏_{𝒜∪ℬ} Λ(proj m) = ∏_{𝒮± \ (𝓘∪𝓙)} Λ(m)`. -/
lemma weight_proj (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus)
    (m : Fin n → ℕ) :
    (∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
        (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
      ((vonMangoldt (proj I J m i) : ℝ) : ℂ)) =
    ∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J),
      ((vonMangoldt (m j) : ℝ) : ℂ) := by
  rw [Sec4.DSplitAux.sdiff_eq_union hI hJ, Finset.prod_union (Sec4.DSplitAux.disj_sdiff S I J),
    Finset.prod_union (Sec4.DSplitAux.disj_sdiff S I J),
    prod_proj_A hJ (fun k => ((vonMangoldt k : ℝ) : ℂ)),
    prod_proj_B hI (fun k => ((vonMangoldt k : ℝ) : ℂ))]

/-- The pointwise identity behind `Mterm_eq`, for fixed `m`. -/
lemma pointwise {T : ℝ} {ψ : (Fin n → ℝ) → ℂ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) (m : Fin n → ℕ) :
    (∑ m₀ ∈ Dset S I J a b,
      (∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
          (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
        ((vonMangoldt (m₀ i) : ℝ) : ℂ)) *
      (if (∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
          (∏ i ∈ I, m i) = (∏ j ∈ J, m j) then
        (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
      else 0)) =
    if (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
        (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b ∧
        (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
        (∏ i ∈ I, m i) = (∏ j ∈ J, m j) ∧
        (∀ j, S j = Kind.zero → m j = 1) then
      (∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J),
          ((vonMangoldt (m j) : ℝ) : ℂ)) *
        (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
    else 0 := by
  have hiff := proj_mem_Dset_iff ha hb hI hJ m
  by_cases hD : proj I J m ∈ Dset S I J a b
  · rw [Finset.sum_eq_single_of_mem _ hD]
    · obtain ⟨hP, hQ, h0⟩ := hiff.1 hD
      have hfst : ∀ j, j ∉ I ∪ J → m j = proj I J m j := fun j hj => by
        rw [proj, ite_eq_right hj]
      rw [weight_proj hI hJ m]
      by_cases hc : (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧ (∏ i ∈ I, m i) = (∏ j ∈ J, m j)
      · rw [ite_eq_left ⟨hfst, hc⟩, ite_eq_left ⟨hP, hQ, hc.1, hc.2, h0⟩]; ring
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right (fun h => hc ⟨h.2.2.1, h.2.2.2.1⟩),
          mul_zero]
    · intro m₀ hm₀ hne
      have : ¬ ((∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
          (∏ i ∈ I, m i) = (∏ j ∈ J, m j)) := fun h => hne (eq_proj hI hJ hm₀ h.1)
      rw [ite_eq_right this, mul_zero]
  · rw [Finset.sum_eq_zero]
    · refine (ite_eq_right fun h => hD (hiff.2 ⟨h.1, h.2.1, h.2.2.2.2⟩)).symm
    · intro m₀ hm₀
      have : ¬ ((∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
          (∏ i ∈ I, m i) = (∏ j ∈ J, m j)) := fun h => hD (eq_proj hI hJ hm₀ h.1 ▸ hm₀)
      rw [ite_eq_right this, mul_zero]

/-- `Mterm_eq` for a fixed pair `(𝓘, 𝓙)`. -/
lemma core {T σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hI : ∀ i ∈ I, S i = Kind.plus) (hJ : ∀ j ∈ J, S j = Kind.minus) :
    (∑' m : Fin n → ℕ,
        if (∏ i ∈ Finset.univ.filter (fun i => S i = Kind.plus) \ I, m i) = a ∧
            (∏ j ∈ Finset.univ.filter (fun j => S j = Kind.minus) \ J, m j) = b ∧
            (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
            (∏ i ∈ I, m i) = (∏ j ∈ J, m j) ∧
            (∀ j, S j = Kind.zero → m j = 1) then
          (∏ j ∈ Finset.univ.filter (fun j => S j ≠ Kind.zero) \ (I ∪ J),
              ((vonMangoldt (m j) : ℝ) : ℂ)) *
            (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
        else 0) =
      ∑ m₀ ∈ Dset S I J a b,
        (∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
            (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
          ((vonMangoldt (m₀ i) : ℝ) : ℂ)) * inner T a b ψ S I J m₀ := by
  set s : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range (⌈T ^ σ⌉₊ + 2)
  have hmem : ∀ m, ψ (X T S m) ≠ 0 → (∀ j, S j = Kind.zero → m j = 1) → m ∈ s :=
    fun m hψ h0 => Fintype.mem_piFinset.2 fun j =>
      Finset.mem_range.2 (lt_of_psi_ne_zero hT hs S hψ h0 j)
  have hinner : ∀ m₀ ∈ Dset S I J a b, inner T a b ψ S I J m₀ =
      ∑ m ∈ s, (if (∀ j, j ∉ I ∪ J → m j = m₀ j) ∧ (∀ j ∈ I ∪ J, Nat.Coprime (m j) (a * b)) ∧
          (∏ i ∈ I, m i) = (∏ j ∈ J, m j) then
        (∏ j ∈ I ∪ J, ((vonMangoldt (m j) / Real.sqrt (m j) : ℝ) : ℂ)) * ψ (X T S m)
      else 0) := by
    intro m₀ hm₀
    rw [inner, tsum_eq_sum]
    intro m hm
    split_ifs with hc
    · by_contra hne
      refine hm (hmem m (right_ne_zero_of_mul hne) fun j hj => ?_)
      obtain ⟨hIJ, hA, hB⟩ := (zero_iff hI hJ j).1 hj
      rw [hc.1 j hIJ]
      exact one_of_mem_Dset hm₀ hA hB
    · rfl
  rw [tsum_eq_sum (s := s)]
  · refine (Finset.sum_congr rfl fun m _ => (pointwise ha hb hI hJ m).symm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m₀ hm₀ => by rw [hinner m₀ hm₀, Finset.mul_sum]
  · intro m hm
    split_ifs with hc
    · by_contra hne
      exact hm (hmem m (right_ne_zero_of_mul hne) hc.2.2.2.2)
    · rfl

end MSplitAux

open MSplitAux in
/-- (2apr.6) grouped by the entries outside `𝓘 ∪ 𝓙`. -/
theorem Mterm_eq {n : ℕ} {T σ : ℝ} (hT : 1 < T) {ψ : (Fin n → ℝ) → ℂ} (hs : SuppIn σ ψ)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (S : Fin n → Kind) :
    Mterm T a b ψ S =
      ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        if (∀ i ∈ I, S i = Kind.plus) ∧ (∀ j ∈ J, S j = Kind.minus) ∧ I.card = J.card then
          ∑ m₀ ∈ Dset S I J a b,
            (((-1 / Real.log T : ℝ) : ℂ) ^ numS S *
              ∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
                  (Finset.univ.filter (fun j => S j = Kind.minus) \ J),
                ((vonMangoldt (m₀ i) : ℝ) : ℂ)) * inner T a b ψ S I J m₀
        else 0 := by
  rw [Mterm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_ite, mul_zero]
  split_ifs with hc
  · rw [core hT hs ha hb hc.1 hc.2.1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m₀ _ => by ring
  · rfl

namespace MSplitAux

/-- `Σ_{m₀} ∏_{𝒜∪ℬ} Λ(m₀) ≤ Λ^{*|𝒜|}(a) Λ^{*|ℬ|}(b)`. -/
lemma sum_le_vonPow {n : ℕ} {A B : Finset (Fin n)} (hAB : Disjoint A B) {a b : ℕ} :
    ∑ m₀ ∈ (Fintype.piFinset fun ℓ => if ℓ ∈ A then a.divisors else
          if ℓ ∈ B then b.divisors else {1}).filter
        (fun m => (∏ i ∈ A, m i) = a ∧ (∏ j ∈ B, m j) = b),
      ∏ i ∈ A ∪ B, vonMangoldt (m₀ i) ≤ vonPow A.card a * vonPow B.card b := by
  have hX := Sec4.sum_prod_vonMangoldt_le (ι := A) a a
  have hY := Sec4.sum_prod_vonMangoldt_le (ι := B) b b
  rw [Fintype.card_coe] at hX hY
  refine le_trans ?_ (mul_le_mul hX hY
    (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
    (Sec4.ConvAux.vonPow_nonneg _ _))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hone : ∀ m ∈ (Fintype.piFinset fun ℓ => if ℓ ∈ A then a.divisors else
          if ℓ ∈ B then b.divisors else {1}).filter
        (fun m => (∏ i ∈ A, m i) = a ∧ (∏ j ∈ B, m j) = b), ∀ ℓ, ℓ ∉ A → ℓ ∉ B → m ℓ = 1 := by
    intro m hm ℓ hA hB
    have := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hm).1 ℓ
    simpa [hA, hB] using this
  refine Finset.sum_le_sum_of_injOn
    (fun m => ((fun i : A => m i), (fun j : B => m j))) ?_ ?_ ?_ ?_
  · intro m₁ hm₁ m₂ hm₂ h
    simp only [Prod.mk.injEq] at h
    funext ℓ
    by_cases hA : ℓ ∈ A
    · exact congrFun h.1 ⟨ℓ, hA⟩
    by_cases hB : ℓ ∈ B
    · exact congrFun h.2 ⟨ℓ, hB⟩
    rw [hone m₁ hm₁ ℓ hA hB, hone m₂ hm₂ ℓ hA hB]
  · intro p hp
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
    have hm' := Finset.mem_filter.1 hm
    have hpi := Fintype.mem_piFinset.1 hm'.1
    simp only [Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨⟨fun i => ?_, ?_⟩, ⟨fun j => ?_, ?_⟩⟩
    · have := hpi i
      rw [ite_eq_left i.2] at this
      exact ⟨Nat.pos_of_mem_divisors this, Nat.divisor_le this⟩
    · rw [Finset.prod_coe_sort A (fun i => m i)]; exact hm'.2.1
    · have := hpi j
      rw [ite_eq_right (Finset.disjoint_right.1 hAB j.2), ite_eq_left j.2] at this
      exact ⟨Nat.pos_of_mem_divisors this, Nat.divisor_le this⟩
    · rw [Finset.prod_coe_sort B (fun j => m j)]; exact hm'.2.2
  · intro m _
    rw [Finset.prod_union hAB, ← Finset.prod_coe_sort A, ← Finset.prod_coe_sort B]
  · intro p _ _
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)
      (Finset.prod_nonneg fun _ _ => vonMangoldt_nonneg)

/-- `Λ^{*r}(a) ≤ (n+1)! K'^n (log T)^r ∏_{p | a} (log p / log T)` for `r ≤ n`, `log a ≤ K' log T`. -/
lemma vonPow_le {n r a : ℕ} (hr : r ≤ n) (ha : 0 < a) {K' T : ℝ} (hK : 1 ≤ K') (hT : 1 < T)
    (haT : Real.log a ≤ K' * Real.log T) :
    vonPow r a ≤ ((n + 1).factorial * K' ^ n) *
      (Real.log T ^ r * ∏ p ∈ a.primeFactors, Real.log p / Real.log T) := by
  set L := Real.log T with hL
  have hL0 : 0 < L := Real.log_pos hT
  set ω := a.primeFactors.card with hω
  set P := ∏ p ∈ a.primeFactors, Real.log p with hP
  have hP0 : 0 ≤ P := Sec4.ConvAux.prod_log_nonneg a
  have hprod : ∏ p ∈ a.primeFactors, Real.log p / L = P / L ^ ω := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [hprod]
  by_cases hrω : r < ω
  · rw [Sec4.ConvAux.vonPow_eq_zero r a hrω]
    positivity
  replace hrω := not_lt.1 hrω
  have hloga : 0 ≤ Real.log a := Sec4.ConvAux.log_nonneg_nat ha.ne'
  calc vonPow r a ≤ ((r + 1).factorial : ℝ) * P * Real.log a ^ (r - ω) :=
        Sec4.ConvAux.key r a ha
    _ ≤ ((r + 1).factorial : ℝ) * P * (K' * L) ^ (r - ω) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hloga haT _) (by positivity)
    _ ≤ ((n + 1).factorial : ℝ) * P * (K' ^ n * L ^ (r - ω)) := by
        rw [mul_pow]
        have h1 : ((r + 1).factorial : ℝ) ≤ (n + 1).factorial :=
          Nat.cast_le.2 (Nat.factorial_le (by omega))
        have h2 : K' ^ (r - ω) ≤ K' ^ n := pow_le_pow_right₀ hK (by omega)
        have h3 : 0 ≤ L ^ (r - ω) := by positivity
        have h4 : 0 ≤ K' ^ (r - ω) := by positivity
        gcongr
    _ = ((n + 1).factorial * K' ^ n) * (L ^ r * (P / L ^ ω)) := by
        have hLr : L ^ r = L ^ (r - ω) * L ^ ω := by rw [← pow_add, Nat.sub_add_cancel hrω]
        rw [hLr]
        have : L ^ ω ≠ 0 := by positivity
        field_simp

end MSplitAux

open MSplitAux in
/-- The weights of the `m₀`: `Σ_{m₀} ∏_{𝒜∪ℬ} Λ(m₀) ≪ (log T)^{|𝒜|+|ℬ|} ∏_{p | ab} log p/log T`. -/
theorem weights_le (n : ℕ) (K : ℝ) : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ (a b : ℕ), 0 < a → 0 < b →
    Nat.Coprime a b → (a : ℝ) * b ≤ T ^ K → ∀ (S : Fin n → Kind) (I J : Finset (Fin n)),
      ∑ m₀ ∈ Dset S I J a b,
          ∏ i ∈ (Finset.univ.filter (fun i => S i = Kind.plus) \ I) ∪
              (Finset.univ.filter (fun j => S j = Kind.minus) \ J), vonMangoldt (m₀ i) ≤
        C * Real.log T ^ ((Finset.univ.filter (fun i => S i = Kind.plus) \ I).card +
            (Finset.univ.filter (fun j => S j = Kind.minus) \ J).card) *
          ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T := by
  set K' := max K 1 with hK'
  have hK1 : 1 ≤ K' := le_max_right _ _
  refine ⟨((n + 1).factorial * K' ^ n) * ((n + 1).factorial * K' ^ n), ?_⟩
  intro T hT a b ha hb hab habT S I J
  set A := Finset.univ.filter (fun i => S i = Kind.plus) \ I with hA
  set B := Finset.univ.filter (fun j => S j = Kind.minus) \ J with hB
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos hT1
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlogK : Real.log (T ^ K) ≤ K' * Real.log T := by
    rw [Real.log_rpow hT0]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le
  have haT : Real.log a ≤ K' * Real.log T := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hlogK
    exact le_trans (by nlinarith) habT
  have hbT : Real.log b ≤ K' * Real.log T := by
    refine le_trans (Real.log_le_log (by positivity) ?_) hlogK
    exact le_trans (by nlinarith) habT
  have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hBn : B.card ≤ n := by simpa using Finset.card_le_univ B
  have h1 := sum_le_vonPow (a := a) (b := b) (Sec4.DSplitAux.disj_sdiff S I J)
  have h2 := vonPow_le hAn ha hK1 hT1 haT
  have h3 := vonPow_le hBn hb hK1 hT1 hbT
  have hprod : ∏ p ∈ (a * b).primeFactors, Real.log p / Real.log T =
      (∏ p ∈ a.primeFactors, Real.log p / Real.log T) *
        ∏ p ∈ b.primeFactors, Real.log p / Real.log T := by
    rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
  have hnn : ∀ N : ℕ, 0 ≤ ∏ p ∈ N.primeFactors, Real.log p / Real.log T := fun N =>
    Finset.prod_nonneg fun p hp => div_nonneg
      (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)) hL0.le
  calc _ ≤ vonPow A.card a * vonPow B.card b := h1
    _ ≤ (((n + 1).factorial * K' ^ n) *
          (Real.log T ^ A.card * ∏ p ∈ a.primeFactors, Real.log p / Real.log T)) *
        (((n + 1).factorial * K' ^ n) *
          (Real.log T ^ B.card * ∏ p ∈ b.primeFactors, Real.log p / Real.log T)) :=
        mul_le_mul h2 h3 (Sec4.ConvAux.vonPow_nonneg _ _)
          (by have := hnn a; positivity)
    _ = _ := by rw [hprod, pow_add]; ring

end TwistedCorrelations.Proof.Sec5
