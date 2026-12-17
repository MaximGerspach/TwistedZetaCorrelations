/-
  Section 3 of the paper: the two sums over `(M, N)` in the proof of [Lemma3.1], for
  `q = a/b` in lowest terms.

  * The diagonal `bM = aN`: then `M = ak`, `N = bk`, and
    `Σ_{MN ≤ X} 1/√(MN) = Σ_{k ≤ √(X/ab)} 1/(k √(ab)) ≤ (1 + log X)/√(ab)`.
  * The rest, `bM ≠ aN`, as `S₁ + S₂` in the paper.  On `S₂` (`bM/aN ∉ (1/2, 2)`),
    `|log| ≥ log 2` and `Σ_{MN ≤ X} 1/√(MN) ≤ 2√X (1 + log X)`.  On `S₁`, with
    `h = bM - aN ≠ 0`: `|log(bM/aN)| ≥ |h|/(2aN)` and `√(MN) ≥ N √(a/2b)`, so the term is
    `≤ 2√(2ab)/|h|`.  For fixed `h`, `N < √(2bX/a)` lies in one residue class mod `b`, so
    there are `≤ √(2X/ab) + 1` solutions.  Also `|h| < 2√(2abX)`, and
    `Σ_h 1/|h| ≪ 1 + log(abX)`.
  The sums run over `M, N ≤ K` for an arbitrary `K`; the bounds do not depend on `K`.
-/
import Mathlib

open scoped BigOperators

noncomputable section

namespace TwistedCorrelations.Proof.Sec3

namespace SumsRatAux

theorem sum_ite_le_of_inj {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (p : ι → Prop) [DecidablePred p] (v : ι → ℝ) (g : κ → ℝ) (i : ι → κ)
    (hg : ∀ y ∈ t, 0 ≤ g y)
    (hmap : ∀ x ∈ s, p x → i x ∈ t)
    (hle : ∀ x ∈ s, p x → v x ≤ g (i x))
    (hinj : ∀ x ∈ s, ∀ y ∈ s, p x → p y → i x = i y → x = y) :
    ∑ x ∈ s, (if p x then v x else 0) ≤ ∑ y ∈ t, g y := by
  rw [← Finset.sum_filter]
  calc ∑ x ∈ s.filter p, v x ≤ ∑ x ∈ s.filter p, g (i x) :=
        Finset.sum_le_sum fun x hx => by
          rw [Finset.mem_filter] at hx; exact hle x hx.1 hx.2
    _ = ∑ y ∈ (s.filter p).image i, g y := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        rw [Finset.coe_filter] at hx hy
        exact hinj x hx.1 y hy.1 hx.2 hy.2 hxy
    _ ≤ ∑ y ∈ t, g y := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          rw [Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          rw [Finset.mem_filter] at hx
          exact hmap x hx.1 hx.2
        · intro y hy _
          exact hg y hy

theorem sum_Icc_inv_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

theorem sum_Icc_inv_le_log {n : ℕ} {Y : ℝ} (hn : (n : ℝ) ≤ Y) (hY : 1 ≤ Y) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ)) ≤ 1 + Real.log Y := by
  refine (sum_Icc_inv_le n).trans ?_
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h, Real.log_nonneg hY]
  · have : Real.log n ≤ Real.log Y := Real.log_le_log (by exact_mod_cast h) hn
    linarith

theorem sum_Icc_inv_sqrt_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / Real.sqrt k) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    set s := Real.sqrt (n : ℝ) with hs_def
    set t := Real.sqrt ((n + 1 : ℕ) : ℝ) with ht_def
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have ht2 : t ^ 2 = n + 1 := by
      rw [ht_def, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have key : 1 / t ≤ 2 * t - 2 * s := by
      rw [div_le_iff₀ ht]; nlinarith [sq_nonneg (t - s)]
    linarith

theorem eq_mul_of_coprime {a b M N : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b)
    (h : b * M = a * N) : ∃ k, M = a * k ∧ N = b * k := by
  have hdvd : a ∣ M := hab.dvd_of_dvd_mul_left ⟨N, h⟩
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨k, rfl, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [← h]; ring

/-- The far part of the off-diagonal sum, before the factor `1/log 2`. -/
def farTerm (X : ℝ) (M N : ℕ) : ℝ :=
  if (M : ℝ) * N ≤ X then 1 / Real.sqrt ((M : ℝ) * N) else 0

/-- The near part `aN < bM < 2aN` of the off-diagonal sum, bounded termwise. -/
def nearTerm (a b : ℕ) (X : ℝ) (M N : ℕ) : ℝ :=
  if (M : ℝ) * N ≤ X ∧ a * N < b * M ∧ b * M < 2 * a * N then
    Real.sqrt (2 * a * b) / ((b * M - a * N : ℕ) : ℝ) else 0

theorem farTerm_nonneg (X : ℝ) (M N : ℕ) : 0 ≤ farTerm X M N := by
  unfold farTerm; split_ifs <;> positivity

theorem nearTerm_nonneg (a b : ℕ) (X : ℝ) (M N : ℕ) : 0 ≤ nearTerm a b X M N := by
  unfold nearTerm; split_ifs <;> positivity

theorem far_inner (M : ℕ) (hM : 1 ≤ M) (X : ℝ) (K : ℕ) :
    ∑ N ∈ Finset.Icc 1 K, farTerm X M N ≤
      2 * Real.sqrt (⌊X / M⌋₊ : ℝ) / Real.sqrt M := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  unfold farTerm
  calc _ ≤ ∑ N ∈ Finset.Icc 1 ⌊X / M⌋₊, (1 / Real.sqrt (N:ℝ)) / Real.sqrt M := by
        refine sum_ite_le_of_inj _ _ (fun N : ℕ => (M : ℝ) * N ≤ X)
          (fun N => 1 / Real.sqrt ((M : ℝ) * N)) _ id ?_ ?_ ?_ ?_
        · intros; positivity
        · intro N hN hMN
          rw [Finset.mem_Icc] at hN ⊢
          refine ⟨hN.1, Nat.le_floor ?_⟩
          show (N : ℝ) ≤ X / M
          rw [le_div_iff₀ hM0]; linarith [hMN]
        · intro N hN hMN
          simp only [id]
          rw [Real.sqrt_mul hM0.le, div_div, mul_comm]
        · intro x _ y _ _ _ h; exact h
    _ = (∑ N ∈ Finset.Icc 1 ⌊X / M⌋₊, (1 / Real.sqrt (N:ℝ))) / Real.sqrt M := by
        rw [Finset.sum_div]
    _ ≤ 2 * Real.sqrt (⌊X / M⌋₊ : ℝ) / Real.sqrt M := by
        gcongr
        exact sum_Icc_inv_sqrt_le _

theorem far_sum (X : ℝ) (hX : 1 ≤ X) (K : ℕ) :
    ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, farTerm X M N ≤
        2 * Real.sqrt X * (1 + Real.log X) := by
  calc _ ≤ ∑ M ∈ Finset.Icc 1 K, (if (M:ℝ) ≤ X then 2 * Real.sqrt X * (1 / (M:ℝ)) else 0) := by
        apply Finset.sum_le_sum
        intro M hM
        rw [Finset.mem_Icc] at hM
        have hM0 : (0:ℝ) < M := by exact_mod_cast hM.1
        refine (far_inner M hM.1 X K).trans ?_
        split_ifs with h
        · have h1 : Real.sqrt (⌊X / M⌋₊ : ℝ) ≤ Real.sqrt (X / M) :=
            Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
          rw [Real.sqrt_div (by linarith)] at h1
          have hsM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hM0
          calc 2 * Real.sqrt (⌊X / M⌋₊ : ℝ) / Real.sqrt M
              ≤ 2 * (Real.sqrt X / Real.sqrt M) / Real.sqrt M := by gcongr
            _ = 2 * Real.sqrt X * (1 / (M:ℝ)) := by
              rw [mul_div_assoc, div_div, Real.mul_self_sqrt hM0.le]; ring
        · have : ⌊X / M⌋₊ = 0 := Nat.floor_eq_zero.2 (by rw [div_lt_one hM0]; linarith)
          simp [this]
    _ ≤ ∑ M ∈ Finset.Icc 1 ⌊X⌋₊, 2 * Real.sqrt X * (1 / (M:ℝ)) := by
        refine sum_ite_le_of_inj _ _ (fun M : ℕ => (M:ℝ) ≤ X) _ _ id ?_ ?_ ?_ ?_
        · intros; positivity
        · intro M hM h; rw [Finset.mem_Icc] at hM ⊢; exact ⟨hM.1, Nat.le_floor h⟩
        · intros; exact le_rfl
        · intro x _ y _ _ _ h; exact h
    _ = 2 * Real.sqrt X * ∑ M ∈ Finset.Icc 1 ⌊X⌋₊, (1 / (M:ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.sqrt X * (1 + Real.log X) := by
        gcongr
        exact sum_Icc_inv_le_log (Nat.floor_le (by linarith)) hX

theorem log_ge_of_far {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 2 * y ≤ x ∨ 2 * x ≤ y) :
    Real.log 2 ≤ |Real.log (x / y)| := by
  rcases h with h | h
  · have : 2 ≤ x / y := by rw [le_div_iff₀ hy]; linarith
    calc Real.log 2 ≤ Real.log (x / y) := Real.log_le_log (by norm_num) this
      _ ≤ |Real.log (x / y)| := le_abs_self _
  · have : x / y ≤ 2⁻¹ := by rw [div_le_iff₀ hy]; linarith
    have h2 : Real.log (x / y) ≤ Real.log 2⁻¹ := Real.log_le_log (by positivity) this
    rw [Real.log_inv] at h2
    calc Real.log 2 ≤ -Real.log (x / y) := by linarith
      _ ≤ |Real.log (x / y)| := neg_le_abs _

theorem near_bound {x y P c : ℝ} (hy : 0 < y) (hxy : y < x) (hP : 0 < P)
    (hxP : x ^ 2 ≤ c * P) :
    1 / (Real.sqrt P * |Real.log (x / y)|) ≤ Real.sqrt c / (x - y) := by
  have hx : 0 < x := hy.trans hxy
  have hc : 0 < c := by
    by_contra hc
    rw [not_lt] at hc
    have : c * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hP.le
    nlinarith [sq_pos_of_pos hx]
  have hlog : (x - y) / x ≤ Real.log (x / y) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    rw [inv_div] at this
    calc (x - y) / x = 1 - y / x := by field_simp
      _ ≤ _ := this
  have hlogpos : 0 < Real.log (x / y) := lt_of_lt_of_le (div_pos (by linarith) hx) hlog
  rw [abs_of_pos hlogpos]
  have hxs : x ≤ Real.sqrt c * Real.sqrt P := by
    rw [← Real.sqrt_mul hc.le]
    exact (Real.le_sqrt hx.le (by positivity)).2 hxP
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  calc 1 * (x - y) = x * ((x - y) / x) := by field_simp
    _ ≤ (Real.sqrt c * Real.sqrt P) * Real.log (x / y) :=
        mul_le_mul hxs hlog (div_nonneg (by linarith) hx.le) (by positivity)
    _ = Real.sqrt c * (Real.sqrt P * Real.log (x / y)) := by ring

theorem pointwise (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (X : ℝ) (M N : ℕ) (hM : 1 ≤ M)
    (hN : 1 ≤ N) :
    (if (M : ℝ) * N ≤ X ∧ b * M ≠ a * N then
          1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((b * M : ℝ) / (a * N))|) else 0) ≤
      2 * farTerm X M N + nearTerm a b X M N + nearTerm b a X N M := by
  have h1 := nearTerm_nonneg a b X M N
  have h2 := nearTerm_nonneg b a X N M
  have h3 := farTerm_nonneg X M N
  split_ifs with hc
  swap
  · linarith
  obtain ⟨hMN, hne⟩ := hc
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hP : (0:ℝ) < M * N := mul_pos hM0 hN0
  have hx : (0:ℝ) < b * M := mul_pos hb0 hM0
  have hy : (0:ℝ) < a * N := mul_pos ha0 hN0
  have hsP : 0 < Real.sqrt ((M:ℝ) * N) := Real.sqrt_pos.2 hP
  have hfar : 2 * (b * M : ℝ) ≤ a * N ∨ 2 * (a * N : ℝ) ≤ b * M →
      1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((b * M : ℝ) / (a * N))|) ≤
        2 * farTerm X M N := by
    intro hfar
    have hl := log_ge_of_far hx hy hfar.symm
    have hl2 : (1/2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    rw [farTerm, ite_eq_left_of_eq_true _ _ (eq_true hMN)]
    calc 1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((b * M : ℝ) / (a * N))|)
        ≤ 1 / (Real.sqrt ((M : ℝ) * N) / 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
      _ = 2 * (1 / Real.sqrt ((M : ℝ) * N)) := by rw [one_div_div]; ring
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · -- `b * M < a * N`
    have hltR : (b * M : ℝ) < a * N := by exact_mod_cast hlt
    by_cases h2' : a * N < 2 * b * M
    · have h2R : (a * N : ℝ) < 2 * b * M := by exact_mod_cast h2'
      have hcond : (N : ℝ) * M ≤ X ∧ b * M < a * N ∧ a * N < 2 * b * M :=
        ⟨by rw [mul_comm]; exact hMN, hlt, h2'⟩
      have hval : nearTerm b a X N M = Real.sqrt (2 * b * a) / ((a * N : ℝ) - b * M) := by
        rw [nearTerm, ite_eq_left_of_eq_true _ _ (eq_true hcond), Nat.cast_sub hlt.le]
        push_cast; ring
      have habs : |Real.log ((b * M : ℝ) / (a * N))| = |Real.log ((a * N : ℝ) / (b * M))| := by
        rw [← inv_div, Real.log_inv, abs_neg]
      rw [habs]
      have := near_bound (c := 2 * b * a) hx hltR hP
        (by nlinarith [mul_le_mul_of_nonneg_left h2R.le hy.le])
      linarith
    · have h2R : 2 * (b * M : ℝ) ≤ a * N := by
        have : ((2 * b * M : ℕ) : ℝ) ≤ (a * N : ℕ) := by exact_mod_cast not_lt.1 h2'
        push_cast at this; linarith
      have := hfar (Or.inl h2R)
      linarith
  · -- `a * N < b * M`
    have hltR : (a * N : ℝ) < b * M := by exact_mod_cast hlt
    by_cases h2' : b * M < 2 * a * N
    · have h2R : (b * M : ℝ) < 2 * a * N := by exact_mod_cast h2'
      have hcond : (M : ℝ) * N ≤ X ∧ a * N < b * M ∧ b * M < 2 * a * N := ⟨hMN, hlt, h2'⟩
      have hval : nearTerm a b X M N = Real.sqrt (2 * a * b) / ((b * M : ℝ) - a * N) := by
        rw [nearTerm, ite_eq_left_of_eq_true _ _ (eq_true hcond), Nat.cast_sub hlt.le]
        push_cast; ring
      have := near_bound (c := 2 * a * b) hy hltR hP
        (by nlinarith [mul_le_mul_of_nonneg_left h2R.le hx.le])
      linarith
    · have h2R : 2 * (a * N : ℝ) ≤ b * M := by
        have : ((2 * a * N : ℕ) : ℝ) ≤ (b * M : ℕ) := by exact_mod_cast not_lt.1 h2'
        push_cast at this; linarith
      have := hfar (Or.inr h2R)
      linarith

theorem near_sum (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (X : ℝ)
    (hX : 1 ≤ X) (K : ℕ) :
    ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, nearTerm a b X M N ≤
      (Real.sqrt (2 * X) + Real.sqrt (2 * a * b)) * (1 + Real.log (2 * a * b * X)) := by
  classical
  set H := ⌊2 * (a:ℝ) * b * X⌋₊ with hH
  set Q := ⌊Real.sqrt (X / (a * b))⌋₊ with hQ
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  rw [← Finset.sum_product']
  calc _ ≤ ∑ y ∈ Finset.Icc 1 H ×ˢ Finset.range (Q + 1),
          Real.sqrt (2 * a * b) / (y.1 : ℝ) := by
        unfold nearTerm
        refine sum_ite_le_of_inj _ _
          (fun x : ℕ × ℕ => (x.1 : ℝ) * x.2 ≤ X ∧ a * x.2 < b * x.1 ∧ b * x.1 < 2 * a * x.2)
          (fun x => Real.sqrt (2 * a * b) / ((b * x.1 - a * x.2 : ℕ) : ℝ)) _
          (fun x => (b * x.1 - a * x.2, x.2 / b)) ?_ ?_ ?_ ?_
        · intros; positivity
        · rintro ⟨M, N⟩ hx ⟨hMN, hlt, hlt2⟩
          dsimp only at hMN hlt hlt2 ⊢
          simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hx ⊢
          have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hx.1.1
          have hN0 : (1:ℝ) ≤ N := by exact_mod_cast hx.2.1
          have hltR : (a * N : ℝ) < b * M := by exact_mod_cast hlt
          have hlt2R : (b * M : ℝ) < 2 * a * N := by exact_mod_cast hlt2
          refine ⟨⟨by omega, Nat.le_floor ?_⟩, Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
          · rw [Nat.cast_sub hlt.le]
            push_cast
            have hbM1 : (1:ℝ) ≤ b * M := by nlinarith
            calc (b:ℝ) * M - a * N ≤ b * M := by nlinarith
              _ ≤ (b * M) * (b * M) := by nlinarith
              _ ≤ (b * M) * (2 * a * N) := by gcongr
              _ = 2 * a * b * (M * N) := by ring
              _ ≤ 2 * a * b * X := by gcongr
          · set q : ℕ := N / b with hq_def
            have hq : (q:ℝ) * b ≤ N := by
              have := Nat.div_mul_le_self N b; exact_mod_cast this
            have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
            rw [Real.le_sqrt hq0 (by positivity), le_div_iff₀ (by positivity)]
            have e1 : ((q:ℝ) * b) ^ 2 ≤ (N:ℝ) ^ 2 := by gcongr
            have e2 : (a:ℝ) * N * N ≤ b * M * N := by nlinarith
            have e3 : (b:ℝ) * (M * N) ≤ b * X := by gcongr
            have e4 : (b:ℝ) * ((q:ℝ) ^ 2 * (a * b)) ≤ b * X := by nlinarith
            exact le_of_mul_le_mul_left e4 hb0
        · intros; exact le_rfl
        · rintro ⟨M, N⟩ hx ⟨M', N'⟩ hx' ⟨-, hlt, -⟩ ⟨-, hlt', -⟩ heq
          dsimp only at hlt hlt'
          simp only [Prod.mk.injEq] at heq ⊢
          obtain ⟨e0, e1⟩ := heq
          have e2 : b * M + a * N' = b * M' + a * N := by omega
          have hmod : a * N' ≡ a * N [MOD b] := by
            unfold Nat.ModEq
            rw [← Nat.mul_add_mod b M (a * N'), e2, Nat.mul_add_mod]
          have hmod' : N' ≡ N [MOD b] := Nat.ModEq.cancel_left_of_coprime hab.symm hmod
          unfold Nat.ModEq at hmod'
          have e3 := Nat.div_add_mod N b
          have e4 := Nat.div_add_mod N' b
          rw [e1] at e3
          have hN : N = N' := by omega
          subst hN
          refine ⟨Nat.eq_of_mul_eq_mul_left hb (by omega), rfl⟩
    _ = ((Q + 1 : ℕ) : ℝ) * (Real.sqrt (2 * a * b) * ∑ h ∈ Finset.Icc 1 H, (1 / (h:ℝ))) := by
        rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ (Real.sqrt (2 * X) + Real.sqrt (2 * a * b)) * (1 + Real.log (2 * a * b * X)) := by
        have hab1 : (1:ℝ) ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
        have habX : (1:ℝ) ≤ a * b * X := one_le_mul_of_one_le_of_one_le hab1 hX
        have h2abX : (1:ℝ) ≤ 2 * a * b * X := by nlinarith
        have hsum := sum_Icc_inv_le_log (n := H) (Nat.floor_le (by positivity)) h2abX
        have hS : 0 ≤ ∑ h ∈ Finset.Icc 1 H, (1 / (h:ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hQ1 : (Q:ℝ) ≤ Real.sqrt (X / (a * b)) := Nat.floor_le (Real.sqrt_nonneg _)
        have hQ2 : (Q:ℝ) ^ 2 ≤ X / (a * b) := by
          calc (Q:ℝ) ^ 2 ≤ (Real.sqrt (X / (a * b))) ^ 2 := by gcongr
            _ = X / (a * b) := Real.sq_sqrt (by positivity)
        have hQ3 : (Q:ℝ) ^ 2 * (a * b) ≤ X := by rwa [le_div_iff₀ (by positivity)] at hQ2
        have hQ' : (Q:ℝ) * Real.sqrt (2 * a * b) ≤ Real.sqrt (2 * X) := by
          rw [Real.le_sqrt (by positivity) (by positivity), mul_pow,
            Real.sq_sqrt (by positivity)]
          nlinarith
        calc ((Q + 1 : ℕ) : ℝ) * (Real.sqrt (2 * a * b) * ∑ h ∈ Finset.Icc 1 H, (1 / (h:ℝ)))
            = ((Q:ℝ) * Real.sqrt (2 * a * b) + Real.sqrt (2 * a * b)) *
                ∑ h ∈ Finset.Icc 1 H, (1 / (h:ℝ)) := by push_cast; ring
          _ ≤ (Real.sqrt (2 * X) + Real.sqrt (2 * a * b)) *
                ∑ h ∈ Finset.Icc 1 H, (1 / (h:ℝ)) := by gcongr
          _ ≤ (Real.sqrt (2 * X) + Real.sqrt (2 * a * b)) * (1 + Real.log (2 * a * b * X)) := by
              gcongr

end SumsRatAux

open SumsRatAux in
/-- The diagonal sum `Σ_{bM = aN, MN ≤ X} 1/√(MN) ≤ (1 + log X)/√(ab)`. -/
theorem diag_sum_le (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (X : ℝ)
    (hX : 1 ≤ X) (K : ℕ) :
    ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
      (if (M : ℝ) * N ≤ X ∧ b * M = a * N then 1 / Real.sqrt ((M : ℝ) * N) else 0) ≤
        (1 + Real.log X) / Real.sqrt ((a : ℝ) * b) := by
  classical
  have hab0 : (0:ℝ) < (a:ℝ) * b := by positivity
  have hsab : 0 < Real.sqrt ((a:ℝ) * b) := Real.sqrt_pos.2 hab0
  rw [← Finset.sum_product']
  calc _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (1 / (k:ℝ)) / Real.sqrt ((a:ℝ) * b) := by
        refine sum_ite_le_of_inj _ _
          (fun x : ℕ × ℕ => (x.1 : ℝ) * x.2 ≤ X ∧ b * x.1 = a * x.2)
          (fun x => 1 / Real.sqrt ((x.1 : ℝ) * x.2)) _ (fun x => x.1 / a) ?_ ?_ ?_ ?_
        · intros; positivity
        · rintro ⟨M, N⟩ hx ⟨hMN, hbM⟩
          obtain ⟨k, rfl, rfl⟩ := eq_mul_of_coprime ha hab hbM
          simp only [Finset.mem_product, Finset.mem_Icc] at hx
          simp only [Finset.mem_Icc, Nat.mul_div_cancel_left _ ha]
          refine ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos k with hk | hk
            · simp [hk] at hx
            · exact hk
          · apply Nat.le_floor
            rw [Real.le_sqrt (by positivity) (by linarith)]
            push_cast at hMN
            have : (1:ℝ) ≤ a * b := by exact_mod_cast Nat.mul_pos ha hb
            nlinarith [sq_nonneg (k:ℝ)]
        · rintro ⟨M, N⟩ hx ⟨hMN, hbM⟩
          obtain ⟨k, rfl, rfl⟩ := eq_mul_of_coprime ha hab hbM
          simp only [Nat.mul_div_cancel_left _ ha]
          push_cast
          rw [show (a:ℝ) * k * (b * k) = (a * b) * k ^ 2 by ring, Real.sqrt_mul hab0.le,
            Real.sqrt_sq (by positivity), div_div, mul_comm]
        · rintro ⟨M, N⟩ hx ⟨M', N'⟩ hx' ⟨hMN, hbM⟩ ⟨hMN', hbM'⟩ heq
          obtain ⟨k, rfl, rfl⟩ := eq_mul_of_coprime ha hab hbM
          obtain ⟨k', rfl, rfl⟩ := eq_mul_of_coprime ha hab hbM'
          simp only [Nat.mul_div_cancel_left _ ha] at heq
          rw [heq]
    _ = (∑ k ∈ Finset.Icc 1 ⌊Real.sqrt X⌋₊, (1 / (k:ℝ))) / Real.sqrt ((a:ℝ) * b) := by
        rw [Finset.sum_div]
    _ ≤ (1 + Real.log X) / Real.sqrt ((a:ℝ) * b) := by
        gcongr
        apply sum_Icc_inv_le_log _ hX
        refine (Nat.floor_le (Real.sqrt_nonneg _)).trans ?_
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith

open SumsRatAux in
/-- The off-diagonal sum `Σ_{bM ≠ aN, MN ≤ X} 1/(√(MN) |log(bM/aN)|) ≪ (√X + √(ab)) log(abX)`. -/
theorem offdiag_sum_le : ∃ C : ℝ, ∀ (a b : ℕ), 0 < a → 0 < b → Nat.Coprime a b →
    ∀ X : ℝ, 1 ≤ X → ∀ K : ℕ,
      ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
        (if (M : ℝ) * N ≤ X ∧ b * M ≠ a * N then
          1 / (Real.sqrt ((M : ℝ) * N) * |Real.log ((b * M : ℝ) / (a * N))|) else 0) ≤
        C * (Real.sqrt X + Real.sqrt ((a : ℝ) * b)) * (1 + Real.log ((a : ℝ) * b * X)) := by
  refine ⟨12, ?_⟩
  intro a b ha hb hab X hX K
  have hX0 : (0:ℝ) < X := by linarith
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hab1 : (1:ℝ) ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
  have hcomm : ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, nearTerm b a X N M =
      ∑ N ∈ Finset.Icc 1 K, ∑ M ∈ Finset.Icc 1 K, nearTerm b a X N M := Finset.sum_comm
  calc _ ≤ ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K,
          (2 * farTerm X M N + nearTerm a b X M N + nearTerm b a X N M) := by
        apply Finset.sum_le_sum; intro M hM
        apply Finset.sum_le_sum; intro N hN
        rw [Finset.mem_Icc] at hM hN
        exact pointwise a b ha hb X M N hM.1 hN.1
    _ = 2 * (∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, farTerm X M N) +
          ∑ M ∈ Finset.Icc 1 K, ∑ N ∈ Finset.Icc 1 K, nearTerm a b X M N +
          ∑ N ∈ Finset.Icc 1 K, ∑ M ∈ Finset.Icc 1 K, nearTerm b a X N M := by
        rw [← hcomm]
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (2 * Real.sqrt X * (1 + Real.log X)) +
          (Real.sqrt (2 * X) + Real.sqrt (2 * a * b)) * (1 + Real.log (2 * a * b * X)) +
          (Real.sqrt (2 * X) + Real.sqrt (2 * b * a)) * (1 + Real.log (2 * b * a * X)) := by
        gcongr
        · exact far_sum X hX K
        · exact near_sum a b ha hb hab X hX K
        · exact near_sum b a hb ha hab.symm X hX K
    _ ≤ 12 * (Real.sqrt X + Real.sqrt ((a : ℝ) * b)) * (1 + Real.log ((a : ℝ) * b * X)) := by
        rw [show (2:ℝ) * b * a = 2 * a * b by ring]
        set s := Real.sqrt X with hs_def
        set r := Real.sqrt ((a:ℝ) * b) with hr_def
        set L := Real.log ((a:ℝ) * b * X) with hL_def
        have hs : 0 ≤ s := Real.sqrt_nonneg _
        have hr : 0 ≤ r := Real.sqrt_nonneg _
        have habX : (1:ℝ) ≤ a * b * X := one_le_mul_of_one_le_of_one_le hab1 hX
        have hL0 : 0 ≤ L := Real.log_nonneg habX
        have hlX0 : 0 ≤ Real.log X := Real.log_nonneg hX
        have hlX : Real.log X ≤ L := Real.log_le_log hX0 (by nlinarith)
        have h2X : Real.sqrt (2 * X) ≤ 2 * s := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, hs_def, Real.sq_sqrt hX0.le]; linarith
        have h2ab : Real.sqrt (2 * a * b) ≤ 2 * r := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, hr_def, Real.sq_sqrt (by positivity)]
          linarith
        have hl2 : Real.log (2 * a * b * X) ≤ 1 + L := by
          rw [show (2:ℝ) * a * b * X = 2 * (a * b * X) by ring,
            Real.log_mul (by norm_num) (by positivity)]
          have := Real.log_two_lt_d9
          linarith
        have hl20 : 0 ≤ Real.log (2 * a * b * X) := Real.log_nonneg (by nlinarith)
        have hA : (Real.sqrt (2 * X) + Real.sqrt (2 * a * b)) * (1 + Real.log (2 * a * b * X)) ≤
            (2 * (s + r)) * (2 * (1 + L)) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        have hF : 2 * (2 * s * (1 + Real.log X)) ≤ 4 * s * (1 + L) := by
          have : s * (1 + Real.log X) ≤ s * (1 + L) := by gcongr
          linarith
        nlinarith [mul_nonneg hr hL0, mul_nonneg hs hL0]

end TwistedCorrelations.Proof.Sec3
