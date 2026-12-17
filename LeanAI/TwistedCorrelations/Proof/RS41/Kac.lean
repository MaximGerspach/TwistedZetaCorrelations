/-
  [RS1, Proposition 4.3]: `X_Q = (-1)^{|Q|-1} Y_Q` on `U_Q` when `Σ_{ℓ ∈ Q} |u_ℓ| < 2`.

  Outline (numbering `Q` increasingly, everything is done on `Fin k`, in the namespace `Kac`):
  * `Vord_le`: the range of a closed walk is at most half its total variation [RS1, (4.30)], so
    `max(0, 1 - V) = 1 - V`;
  * `Vord_eq`: for a closed walk, `V(v) = M(v) + M(-v)`, where `M` is the maximum of the partial
    sums (including `0`); `Vord_rot`: `V` is invariant under rotations, and `sum_perm_rot` turns
    the sum over the cyclic orders into `1/k` times the sum over all orderings;
  * `kac`: Kac's identity `Σ_σ M(v ∘ σ) = Σ_A (|A|-1)! (n-|A|)! max(0, Σ_A v)`, by induction on
    `n`: both sides satisfy `L(v) = (n-1)! max(0, Σ v) + Σ_p L(v without p)` (`kacL_succ`,
    `kacR_succ`); on the left, split off the first step of the walk if `Σ v > 0` and the last one
    if `Σ v ≤ 0`;
  * `sum_kc_abs`: pairing `A` with its complement [RS1, (4.42)]; `fin_core` is (4.35);
  * `fin_YX`, `Yloc_eq_Xloc`: the bookkeeping with the signs `μ(|A|) μ(|Q∖A|)`.
-/
import LeanAI.TwistedCorrelations.Proof.RS41.Defs

open scoped BigOperators

noncomputable section

namespace TwistedCorrelations.Proof.RS41

variable {c : ℕ}

namespace Kac

/-! ## Partial sums -/

theorem psum_zero {k : ℕ} (v : Fin k → ℝ) : psum v 0 = 0 := by
  simp [psum]

theorem psum_succ {n : ℕ} (v : Fin (n + 1) → ℝ) (j : ℕ) :
    psum v (j + 1) = v 0 + psum (Fin.tail v) j := by
  simp only [psum, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.tail]
  simp

theorem psum_of_le {k : ℕ} (v : Fin k → ℝ) {j : ℕ} (hj : k ≤ j) : psum v j = ∑ i, v i := by
  unfold psum
  rw [Finset.filter_true_of_mem fun i _ => lt_of_lt_of_le i.isLt hj]

theorem psum_neg {k : ℕ} (v : Fin k → ℝ) (j : ℕ) : psum (fun i => -v i) j = -psum v j := by
  simp [psum, Finset.sum_neg_distrib]

/-! ## The maximum of the partial sums -/

/-- `M(v) = max_{0 ≤ j ≤ k} Σ_{i<j} v_i` (the maximum of the walk with increments `v`, including
its starting point `0`), defined through the recursion `M(v) = max(0, v₀ + M(v₁, …, v_{k-1}))`. -/
def Mx : {k : ℕ} → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, v => max 0 (v 0 + Mx (Fin.tail v))

@[simp] theorem Mx_zero (v : Fin 0 → ℝ) : Mx v = 0 := rfl

theorem Mx_succ {n : ℕ} (v : Fin (n + 1) → ℝ) : Mx v = max 0 (v 0 + Mx (Fin.tail v)) := rfl

/-- `M(v)` is the maximum of the partial sums `Σ_{i<j} v_i`, `0 ≤ j ≤ k`. -/
theorem Mx_spec : ∀ {k : ℕ} (v : Fin k → ℝ), (∀ j, psum v j ≤ Mx v) ∧ ∃ j ≤ k, psum v j = Mx v
  | 0, v => by
    refine ⟨fun j => ?_, 0, le_rfl, ?_⟩ <;> simp [psum]
  | n + 1, v => by
    obtain ⟨h1, j, hj, h2⟩ := Mx_spec (Fin.tail v)
    refine ⟨fun i => ?_, ?_⟩
    · rcases i with _ | i
      · rw [psum_zero, Mx_succ]; exact le_max_left _ _
      · rw [psum_succ, Mx_succ]; exact le_max_of_le_right (by linarith [h1 i])
    · by_cases h : v 0 + Mx (Fin.tail v) ≤ 0
      · exact ⟨0, Nat.zero_le _, by rw [psum_zero, Mx_succ, max_eq_left h]⟩
      · exact ⟨j + 1, by omega, by rw [psum_succ, Mx_succ, max_eq_right (by linarith), h2]⟩

theorem Mx_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ Mx v := by
  simpa [psum_zero] using (Mx_spec v).1 0

theorem sum_le_Mx {k : ℕ} (v : Fin k → ℝ) : ∑ i, v i ≤ Mx v := by
  rw [← psum_of_le v le_rfl]; exact (Mx_spec v).1 k

/-- Splitting off the last step: `M(v) = max(M(v₀, …, v_{k-2}), Σ v)`. -/
theorem Mx_succ_init : ∀ {n : ℕ} (v : Fin (n + 1) → ℝ), Mx v = max (Mx (Fin.init v)) (∑ i, v i)
  | 0, v => by simp [Mx_succ]
  | n + 1, v => by
    rw [Mx_succ, Mx_succ_init (Fin.tail v), Mx_succ (Fin.init v), Fin.tail_init_eq_init_tail,
      Fin.sum_univ_succ v, ← max_add_add_left, max_assoc]
    rfl

/-- Rotating a closed walk by one step translates it: `M(v₁, …, v_{k-1}, v₀) = M(v) - v₀`. -/
theorem Mx_rot {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : ∑ i, x i = 0) :
    Mx (fun i => x (finRotate (n + 1) i)) = Mx x - x 0 := by
  have h1 : Fin.init (fun i => x (finRotate (n + 1) i)) = Fin.tail x := by
    funext i; simp [Fin.init, Fin.tail, Fin.coeSucc_eq_succ]
  have h2 : ∑ i, x (finRotate (n + 1) i) = 0 := by rw [Equiv.sum_comp (finRotate (n + 1)) x, hx]
  have h3 := sum_le_Mx (Fin.tail x)
  rw [Fin.sum_univ_succ] at hx
  simp only [Fin.tail] at h3
  rw [Mx_succ_init, h1, h2, max_eq_left (Mx_nonneg _), Mx_succ x, max_eq_right]
  · ring
  · linarith

/-! ## The range of a closed walk -/

theorem walkRange_eq {f : ℕ → ℝ} {K : ℕ} {a b : ℝ} (ha : ∀ i ≤ K, f (i + 1) ≤ a)
    (ha' : ∃ i ≤ K, f (i + 1) = a) (hb : ∀ i ≤ K, b ≤ f (i + 1))
    (hb' : ∃ i ≤ K, f (i + 1) = b) : walkRange f K = a - b := by
  unfold walkRange
  congr 1
  · apply le_antisymm
    · exact Finset.sup'_le _ _ fun i hi =>
        ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    · obtain ⟨i, hi, rfl⟩ := ha'
      exact Finset.le_sup' (fun i => f (i + 1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · apply le_antisymm
    · obtain ⟨i, hi, rfl⟩ := hb'
      exact Finset.inf'_le (fun i => f (i + 1)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    · exact Finset.le_inf' _ _ fun i hi =>
        hb i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- For a closed walk, the maximum `M(v)` is attained at one of the steps `1, …, k`. -/
theorem exists_psum_eq_Mx {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∑ i, v i = 0) :
    ∃ i ≤ n, psum v (i + 1) = Mx v := by
  obtain ⟨j, hj, h⟩ := (Mx_spec v).2
  rcases j with _ | j
  · refine ⟨n, le_rfl, ?_⟩
    rw [← h, psum_zero, psum_of_le v le_rfl, hv]
  · exact ⟨j, by omega, h⟩

/-- [RS1, (4.31)–(4.33)]: for a closed walk, `V(v) = max_j S_j - min_j S_j = M(v) + M(-v)`. -/
theorem Vord_eq {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : ∑ i, v i = 0) :
    Vord v = Mx v + Mx (fun i => -v i) := by
  have hv' : ∑ i, -v i = 0 := by rw [Finset.sum_neg_distrib, hv, neg_zero]
  show walkRange (psum v) n = _
  rw [walkRange_eq (a := Mx v) (b := -Mx (fun i => -v i))]
  · ring
  · exact fun i _ => (Mx_spec v).1 _
  · obtain ⟨i, hi, h⟩ := exists_psum_eq_Mx v hv
    exact ⟨i, hi, h⟩
  · intro i _
    have := (Mx_spec (fun i => -v i)).1 (i + 1)
    rw [psum_neg] at this; linarith
  · obtain ⟨i, hi, h⟩ := exists_psum_eq_Mx _ hv'
    refine ⟨i, hi, ?_⟩
    rw [psum_neg] at h; linarith

/-- The range of a closed walk is invariant under rotation of its steps. -/
theorem Vord_rot {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : ∑ i, x i = 0) :
    Vord (fun i => x (finRotate (n + 1) i)) = Vord x := by
  have hx' : ∑ i, -x i = 0 := by rw [Finset.sum_neg_distrib, hx, neg_zero]
  have h2 : ∑ i, x (finRotate (n + 1) i) = 0 := by rw [Equiv.sum_comp (finRotate (n + 1)) x, hx]
  rw [Vord_eq _ h2, Vord_eq _ hx, Mx_rot x hx, Mx_rot (fun i => -x i) hx']
  ring

/-- [RS1, (4.30)]: for a closed walk, `|S_a - S_b| ≤ (Σ_i |v_i|)/2`. -/
theorem psum_sub_psum_le {k : ℕ} (v : Fin k → ℝ) (hv : ∑ i, v i = 0) (a b : ℕ) :
    psum v a - psum v b ≤ (∑ i, |v i|) / 2 := by
  unfold psum
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  have h0 : ∑ i, (if a < b then v i else 0) = 0 := by
    split_ifs
    · exact hv
    · simp
  calc ∑ i : Fin k, ((if (i : ℕ) < a then v i else 0) - if (i : ℕ) < b then v i else 0)
      = ∑ i : Fin k, (((if (i : ℕ) < a then v i else 0) - if (i : ℕ) < b then v i else 0) +
          if a < b then v i else 0) := by rw [Finset.sum_add_distrib, h0, add_zero]
    _ ≤ ∑ i : Fin k, (|v i| + v i) / 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases abs_cases (v i) with ⟨h, _⟩ | ⟨h, _⟩ <;> split_ifs <;>
          first | omega | linarith
    _ = (∑ i, |v i|) / 2 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hv, add_zero]

/-- [RS1, (4.30)]: `V(v) ≤ (Σ_i |v_i|)/2` for a closed walk. -/
theorem Vord_le {k : ℕ} (v : Fin k → ℝ) (hv : ∑ i, v i = 0) : Vord v ≤ (∑ i, |v i|) / 2 := by
  unfold Vord walkRange
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun i => psum v (i + 1))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun i => psum v (i + 1))
  rw [hi, hj]
  exact psum_sub_psum_le v hv _ _

/-! ## Sums over orderings -/

/-- Averaging over rotations: if `f(σ ∘ rot) = f(σ)`, then the sum of `f` over all orderings is
`n + 1` times its sum over the orderings that start with `0` (one per cyclic order). -/
theorem sum_perm_rot {n : ℕ} (f : Equiv.Perm (Fin (n + 1)) → ℝ)
    (hf : ∀ σ, f (σ * finRotate (n + 1)) = f σ) :
    ∑ σ, f σ = (n + 1) * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0),
      f σ := by
  have hpow : ∀ (k : ℕ) σ, f (σ * finRotate (n + 1) ^ k) = f σ := by
    intro k; induction k with
    | zero => intro σ; simp
    | succ k ih => intro σ; rw [pow_succ, ← mul_assoc, hf, ih]
  have hrot : ∀ (k : ℕ) (hk : k < n + 1), (finRotate (n + 1) ^ k) 0 = ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), finRotate_of_lt (by omega)]
  have hr : ∀ r : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ r = 0 then f σ else 0) =
      ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ 0 = 0 then f σ else 0) := fun r =>
    Fintype.sum_equiv (Equiv.mulRight (finRotate (n + 1) ^ (r : ℕ))) _ _ fun σ => by
      simp [Equiv.Perm.mul_apply, hrot _ r.isLt, hpow]
  calc ∑ σ, f σ = ∑ σ : Equiv.Perm (Fin (n + 1)), ∑ r, (if σ r = 0 then f σ else 0) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h : ∀ r, (σ r = 0 ↔ r = σ.symm 0) := fun r => (Equiv.eq_symm_apply σ).symm
        simp only [h]
        rw [Finset.sum_ite_eq']
        simp
    _ = ∑ r : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ r = 0 then f σ else 0) :=
        Finset.sum_comm
    _ = ∑ r : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 1)), (if σ 0 = 0 then f σ else 0) :=
        Finset.sum_congr rfl fun r _ => hr r
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_filter]
        push_cast; ring

/-! ## Kac's identity -/

/-- The coefficient `(k-1)! (N-k)!` of Kac's identity. -/
def kc (N k : ℕ) : ℕ := (k - 1).factorial * (N - k).factorial

/-- `Σ_σ M(v ∘ σ)`, the left side of Kac's identity. -/
def kacL (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), Mx (fun i => v (σ i))

/-- `Σ_A (|A|-1)! (n-|A|)! max(0, Σ_{i ∈ A} v_i)`, the right side of Kac's identity. -/
def kacR (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), (kc n A.card : ℝ) * max 0 (∑ i ∈ A, v i)

/-- `v` with the entry `p` removed (and the entry `0` moved to position `p`). -/
def dropAt {n : ℕ} (v : Fin (n + 1) → ℝ) (p : Fin (n + 1)) : Fin n → ℝ :=
  fun i => v (Equiv.swap 0 p i.succ)

theorem kacL_tail {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), Mx (Fin.tail fun i => v (σ i)) =
      ∑ p, kacL n (dropAt v p) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun e _ => ?_
  congr 1; funext i; simp [Fin.tail, dropAt]

/-- The recursion for the left side of Kac's identity: split off the first step of the walk if
`Σ v > 0`, the last one if `Σ v ≤ 0`. -/
theorem kacL_succ {n : ℕ} (v : Fin (n + 1) → ℝ) :
    kacL (n + 1) v = n.factorial * max 0 (∑ i, v i) + ∑ p, kacL n (dropAt v p) := by
  rw [← kacL_tail]
  by_cases hS : 0 < ∑ i, v i
  · have h1 : ∀ σ : Equiv.Perm (Fin (n + 1)),
        Mx (fun i => v (σ i)) = v (σ 0) + Mx (Fin.tail fun i => v (σ i)) := by
      intro σ
      rw [Mx_succ, max_eq_right]
      have := sum_le_Mx (Fin.tail fun i => v (σ i))
      have h2 : ∑ i, v (σ i) = ∑ i, v i := Equiv.sum_comp σ v
      rw [Fin.sum_univ_succ] at h2
      simp only [Fin.tail] at this ⊢
      linarith
    have h3 : ∑ σ : Equiv.Perm (Fin (n + 1)), v (σ 0) = n.factorial * ∑ i, v i := by
      rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Finset.mul_sum]
    unfold kacL
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib, h3, max_eq_right hS.le]
  · replace hS := not_lt.mp hS
    have hrs : ∀ i : Fin n, (finRotate (n + 1)).symm i.succ = i.castSucc := fun i => by
      rw [Equiv.symm_apply_eq, finRotate_apply, Fin.coeSucc_eq_succ]
    have h1 : ∀ σ : Equiv.Perm (Fin (n + 1)), Mx (fun i => v (σ i)) =
        Mx (Fin.tail fun i => v ((σ * (finRotate (n + 1)).symm) i)) := by
      intro σ
      rw [Mx_succ_init, max_eq_left]
      · congr 1; funext i; simp [Fin.init, Fin.tail, hrs]
      · calc ∑ i, v (σ i) = ∑ i, v i := Equiv.sum_comp σ v
          _ ≤ 0 := hS
          _ ≤ _ := Mx_nonneg _
    unfold kacL
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, max_eq_left hS, mul_zero, zero_add]
    exact Fintype.sum_equiv (Equiv.mulRight (finRotate (n + 1)).symm) _ _ fun σ => rfl

/-- Sums over the subsets of `Fin n`, transported along an embedding `f` with image `t`. -/
theorem sum_finset_map {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (t : Finset β) (ht : ∀ y, y ∈ t ↔ ∃ a, f a = y) (G : Finset β → ℝ) :
    ∑ A : Finset α, G (A.map f) = ∑ B ∈ t.powerset, G B := by
  refine Finset.sum_nbij' (fun A => A.map f) (fun B => Finset.univ.filter (fun a => f a ∈ B))
    ?_ ?_ ?_ ?_ ?_
  · intro A _
    rw [Finset.mem_powerset]
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hy
    exact (ht _).mpr ⟨a, rfl⟩
  · intro B _; exact Finset.mem_univ _
  · intro A _; ext a; simp
  · intro B hB
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hy
      obtain ⟨a, rfl⟩ := (ht y).mp (Finset.mem_powerset.mp hB hy)
      exact ⟨a, hy, rfl⟩
  · intro A _; rfl

theorem kc_succ {n k : ℕ} (hk : k ≤ n + 1) :
    kc (n + 1) k = (n + 1 - k) * kc n k + if k = n + 1 then n.factorial else 0 := by
  unfold kc
  rcases Nat.lt_or_ge k (n + 1) with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [ite_eq_right (by omega), show k + d + 1 - k = d + 1 by omega,
      show k + d - k = d by omega, Nat.factorial_succ]
    ring
  · obtain rfl : k = n + 1 := le_antisymm hk h
    simp

/-- The recursion for the right side of Kac's identity. -/
theorem kacR_succ {n : ℕ} (v : Fin (n + 1) → ℝ) :
    kacR (n + 1) v = n.factorial * max 0 (∑ i, v i) + ∑ p, kacR n (dropAt v p) := by
  classical
  set g : Finset (Fin (n + 1)) → ℝ := fun B => (kc n B.card : ℝ) * max 0 (∑ i ∈ B, v i) with hg
  have h1 : ∀ p, kacR n (dropAt v p) = ∑ B, if p ∉ B then g B else 0 := by
    intro p
    let f : Fin n ↪ Fin (n + 1) := (Fin.succEmb n).trans (Equiv.swap 0 p).toEmbedding
    have hf : ∀ y, y ∈ Finset.univ.erase p ↔ ∃ a, f a = y := by
      intro y
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, f, Function.Embedding.trans_apply,
        Fin.coe_succEmb, Equiv.coe_toEmbedding]
      constructor
      · intro hy
        obtain ⟨a, ha⟩ := Fin.exists_succ_eq.mpr (show Equiv.swap 0 p y ≠ 0 by
          rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact hy)
        exact ⟨a, by rw [ha, Equiv.swap_apply_self]⟩
      · rintro ⟨a, rfl⟩ h
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h
        exact Fin.succ_ne_zero a h
    have e2 : (∑ B, if p ∉ B then g B else 0) = ∑ B ∈ (Finset.univ.erase p).powerset, g B := by
      rw [← Finset.sum_filter]
      congr 1
      ext B
      simp [Finset.subset_erase]
    rw [e2, ← sum_finset_map f (Finset.univ.erase p) hf g]
    unfold kacR
    refine Finset.sum_congr rfl fun A _ => ?_
    simp [hg, f, dropAt, Finset.sum_map]
  have h2 : ∀ B : Finset (Fin (n + 1)),
      ∑ p, (if p ∉ B then g B else 0) = ((n + 1 - B.card : ℕ) : ℝ) * g B := by
    intro B
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [show Finset.univ.filter (fun p => p ∉ B) = Bᶜ by ext; simp, Finset.card_compl,
      Fintype.card_fin]
  rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_comm, Finset.sum_congr rfl fun B _ => h2 B]
  have h3 : (n.factorial : ℝ) * max 0 (∑ i, v i) =
      ∑ B : Finset (Fin (n + 1)), if B = Finset.univ then (n.factorial : ℝ) * max 0 (∑ i ∈ B, v i)
        else 0 := by
    rw [Finset.sum_ite_eq']; simp
  rw [h3, ← Finset.sum_add_distrib]
  unfold kacR
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : B.card ≤ n + 1 := by simpa using Finset.card_le_univ B
  have hBu : B = Finset.univ ↔ B.card = n + 1 := by
    rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  rw [kc_succ hB, hg]
  by_cases h : B.card = n + 1
  · rw [ite_eq_left (hBu.mpr h), ite_eq_left h]; simp [h]
  · rw [ite_eq_right (fun h' => h (hBu.mp h')), ite_eq_right h]; push_cast [Nat.cast_sub hB]; ring

/-- **Kac's identity** [RS1, footnote 3]: `Σ_σ M(v ∘ σ) = Σ_A (|A|-1)!(n-|A|)! max(0, Σ_A v)`. -/
theorem kac : ∀ (n : ℕ) (v : Fin n → ℝ), kacL n v = kacR n v
  | 0, v => by
    unfold kacL kacR
    simp only [Mx_zero, Finset.sum_const_zero]
    refine (Finset.sum_eq_zero fun A _ => ?_).symm
    rw [Finset.eq_empty_of_isEmpty A]; simp
  | n + 1, v => by
    rw [kacL_succ, kacR_succ]
    simp only [kac n]

/-! ## The identity (4.35) -/

theorem max_zero_add_max_zero_neg (y : ℝ) : max 0 y + max 0 (-y) = |y| := by
  rcases le_total 0 y with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]

/-- [RS1, (4.34)–(4.41)]: the sum of the ranges of a closed walk over all orderings of its steps
is `Σ_A (|A|-1)! (n-|A|)! |Σ_{i ∈ A} w_i|` (Kac's identity applied to `w` and `-w`). -/
theorem sum_Vord {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 0) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), Vord (fun i => w (σ i)) =
      ∑ B : Finset (Fin (n + 1)), (kc (n + 1) B.card : ℝ) * |∑ i ∈ B, w i| := by
  have h1 : ∀ σ : Equiv.Perm (Fin (n + 1)), Vord (fun i => w (σ i)) =
      Mx (fun i => w (σ i)) + Mx (fun i => -w (σ i)) := fun σ =>
    Vord_eq _ ((Equiv.sum_comp σ w).trans hw)
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib]
  have h2 := kac (n + 1) w
  have h3 := kac (n + 1) (fun i => -w i)
  unfold kacL at h2 h3
  rw [h2, h3]
  unfold kacR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_neg_distrib, ← mul_add, max_zero_add_max_zero_neg]

theorem kc_pair {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    kc (n + 1) k + kc (n + 1) (n + 1 - k) = (n + 1) * kc n k := by
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + 1 + b := ⟨n - (a + 1), by omega⟩
  unfold kc
  rw [show a + 1 + b + 1 - (a + 1) = b + 1 by omega, show b + 1 - 1 = b by omega,
    show a + 1 + b + 1 - (b + 1) = a + 1 by omega, show a + 1 - 1 = a by omega,
    show a + 1 + b - (a + 1) = b by omega, Nat.factorial_succ b, Nat.factorial_succ a]
  ring

/-- [RS1, (4.42)]: pairing each `A` with its complement (`|Σ_{Aᶜ} w| = |Σ_A w|` as `Σ w = 0`). -/
theorem sum_kc_abs {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 0) :
    ∑ B : Finset (Fin (n + 1)), (kc (n + 1) B.card : ℝ) * |∑ i ∈ B, w i| =
      (n + 1) * ∑ B ∈ Finset.univ.filter
        (fun B : Finset (Fin (n + 1)) => 0 ∈ B ∧ B ≠ Finset.univ),
        (kc n B.card : ℝ) * |∑ i ∈ B, w i| := by
  set g : Finset (Fin (n + 1)) → ℝ := fun B => (kc (n + 1) B.card : ℝ) * |∑ i ∈ B, w i|
    with hg
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun B : Finset (Fin (n + 1)) => 0 ∈ B)]
  have hc : ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin (n + 1)) => ¬ 0 ∈ B), g B =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin (n + 1)) => 0 ∈ B), g Bᶜ :=
    Finset.sum_nbij' compl compl (by simp) (by simp) (by simp) (by simp) (by simp)
  rw [hc, ← Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  by_cases h0 : (0 : Fin (n + 1)) ∈ B
  · by_cases hu : B = Finset.univ
    · subst hu; simp [hg, hw]
    · rw [ite_eq_left h0, ite_eq_left ⟨h0, hu⟩]
      have hk1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hk2 : B.card ≤ n := by
        have := (Finset.card_lt_iff_ne_univ B).mpr hu
        rw [Fintype.card_fin] at this; omega
      have hcard : Bᶜ.card = n + 1 - B.card := by rw [Finset.card_compl, Fintype.card_fin]
      have hsum : ∑ i ∈ Bᶜ, w i = -∑ i ∈ B, w i := by
        have := Finset.sum_compl_add_sum B w; linarith
      have key : (kc (n + 1) B.card : ℝ) + kc (n + 1) (n + 1 - B.card) = (n + 1) * kc n B.card :=
        by exact_mod_cast kc_pair hk1 hk2
      simp only [hg, hcard, hsum, abs_neg]
      rw [← add_mul, key]; ring
  · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1), mul_zero]

/-- [RS1, (4.35)], with the count of [RS1, Lemma 4.3]: summing `1 - V` over the orderings
starting with `0` (one per cyclic order) gives `n! - Σ_{0 ∈ A ≠ univ} (|A|-1)! (n-|A|)! |Y_A|`. -/
theorem fin_core {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 0) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) => σ 0 = 0),
        (1 - Vord (fun i => w (σ i))) =
      n.factorial - ∑ B ∈ Finset.univ.filter
        (fun B : Finset (Fin (n + 1)) => 0 ∈ B ∧ B ≠ Finset.univ),
        (kc n B.card : ℝ) * |∑ i ∈ B, w i| := by
  have hrot := sum_perm_rot (fun σ => 1 - Vord (fun i => w (σ i))) (fun σ => by
    have hx : ∑ i, w (σ i) = 0 := (Equiv.sum_comp σ w).trans hw
    show 1 - Vord (fun i => (fun j => w (σ j)) (finRotate (n + 1) i)) = _
    rw [Vord_rot _ hx])
  rw [Finset.sum_sub_distrib, sum_Vord w hw, sum_kc_abs w hw] at hrot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.factorial_succ] at hrot
  push_cast at hrot
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination -hrot

/-- [RS1, Proposition 4.3] for a closed walk `w` on `Fin k`, with the orderings and subsets
anchored at `0`. -/
theorem fin_YX {k : ℕ} (hk : 0 < k) (w : Fin k → ℝ) (hw : ∑ i, w i = 0)
    (h2 : ∑ i, |w i| < 2) :
    (-1) ^ (k - 1) * ∑ σ ∈ Finset.univ.filter
        (fun σ : Equiv.Perm (Fin k) => σ ⟨0, hk⟩ = ⟨0, hk⟩),
        max 0 (1 - Vord (fun i => w (σ i))) =
      ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin k) => ⟨0, hk⟩ ∈ B),
        ((mu1 B.card * mu1 (k - B.card) : ℤ) : ℝ) *
          (if B = Finset.univ then 1 else |∑ i ∈ B, w i|) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hz : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
  simp only [hz, Nat.add_sub_cancel]
  have hmax : ∀ σ : Equiv.Perm (Fin (n + 1)),
      max 0 (1 - Vord (fun i => w (σ i))) = 1 - Vord (fun i => w (σ i)) := by
    intro σ
    apply max_eq_right
    have h1 := Vord_le (fun i => w (σ i)) ((Equiv.sum_comp σ w).trans hw)
    have h3 : ∑ i, |w (σ i)| = ∑ i, |w i| := Equiv.sum_comp σ (fun i => |w i|)
    rw [h3] at h1; linarith
  rw [Finset.sum_congr rfl fun σ _ => hmax σ, fin_core w hw]
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem
    (s := Finset.univ.filter (fun B : Finset (Fin (n + 1)) => 0 ∈ B)) (i := Finset.univ)
    (by simp)]
  have hset : Finset.univ.filter (fun B : Finset (Fin (n + 1)) => 0 ∈ B) \ {Finset.univ} =
      Finset.univ.filter (fun B : Finset (Fin (n + 1)) => 0 ∈ B ∧ B ≠ Finset.univ) := by
    ext B; simp
  rw [hset, ite_eq_left rfl, Finset.card_univ, Fintype.card_fin, Nat.sub_self, mul_sub,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [mu1]
  · refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨h0, hu⟩ := (Finset.mem_filter.mp hB).2
    rw [ite_eq_right hu]
    have hk1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hk2 : B.card ≤ n := by
      have := (Finset.card_lt_iff_ne_univ B).mpr hu
      rw [Fintype.card_fin] at this; omega
    obtain ⟨a, ha⟩ : ∃ a, B.card = a + 1 := ⟨B.card - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n = a + b + 1 := ⟨n - a - 1, by omega⟩
    have e1 : n + 1 - (a + 1) = b + 1 := by omega
    have e2 : n - (a + 1) = b := by omega
    have e3 : (-1 : ℝ) ^ n = (-1) ^ (a + b) * (-1) := by rw [hb, pow_succ]
    unfold kc mu1
    rw [ha, e1, e2, e3]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

end Kac

/-- **[RS1, Proposition 4.3]**. -/
theorem Yloc_eq_Xloc {Q : Finset (Fin c)} (hQ : Q.Nonempty) {u : Fin c → ℝ}
    (h0 : bsum Q u = 0) (h2 : ∑ ℓ ∈ Q, |u ℓ| < 2) : Yloc Q u = Xloc Q u := by
  classical
  have hK : 0 < Q.card := Finset.card_pos.mpr hQ
  -- number the elements of `Q` increasingly, so that `0 ↦ min Q`
  set emb : Fin Q.card ↪o Fin c := Q.orderEmbOfFin rfl with hemb
  set e : Fin Q.card ≃o Q := Q.orderIsoOfFin rfl with he
  have hee : ∀ i, ((e i : Q) : Fin c) = emb i := fun i => Finset.coe_orderIsoOfFin_apply _ _ _
  have hz : emb ⟨0, hK⟩ = Q.min' hQ := Finset.orderEmbOfFin_zero rfl hK
  have hmemQ : ∀ x, x ∈ Q ↔ ∃ i, emb i = x := by
    intro x
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin Q rfl, Set.mem_range]
  set w : Fin Q.card → ℝ := fun i => u (emb i) with hw_def
  have hsumQ : ∀ g : Fin c → ℝ, ∑ i, g (emb i) = ∑ ℓ ∈ Q, g ℓ := by
    intro g
    rw [← Finset.sum_coe_sort Q g]
    exact Fintype.sum_equiv e.toEquiv _ _ fun i => by simp [hee]
  have hw : ∑ i, w i = 0 := (hsumQ u).trans h0
  have hw2 : ∑ i, |w i| < 2 := (hsumQ fun ℓ => |u ℓ|).trans_lt h2
  -- the left side: orderings of `Q` starting with `min Q` ↔ permutations of `Fin |Q|` fixing `0`
  have hY : Yloc Q u = (-1) ^ (Q.card - 1) * ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin Q.card) => σ ⟨0, hK⟩ = ⟨0, hK⟩),
      max 0 (1 - Vord (fun i => w (σ i))) := by
    unfold Yloc
    congr 1
    refine Finset.sum_nbij' (fun θ => θ.trans e.toEquiv.symm) (fun σ => σ.trans e.toEquiv)
      ?_ ?_ ?_ ?_ ?_
    · intro θ hθ
      simp only [ordsMin, Finset.mem_filter, Finset.mem_univ, true_and] at hθ ⊢
      obtain ⟨h, h0', hθ⟩ := hθ
      rw [Equiv.trans_apply, Equiv.symm_apply_eq]
      apply Subtype.ext
      rw [OrderIso.coe_toEquiv, hee, hz]
      exact hθ
    · intro σ hσ
      simp only [ordsMin, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      refine ⟨hQ, hK, ?_⟩
      rw [Equiv.trans_apply, hσ, OrderIso.coe_toEquiv, hee, hz]
    · intro θ _; ext i; simp
    · intro σ _; ext i; simp
    · intro θ _
      have : (fun i => u (θ i)) = fun i => w ((θ.trans e.toEquiv.symm) i) := by
        funext i
        simp [hw_def, ← hee]
      rw [this]
  rw [hY, Kac.fin_YX hK w hw hw2]
  -- the right side: subsets of `Q` containing `min Q` ↔ subsets of `Fin |Q|` containing `0`
  unfold Xloc
  have hsub : ∀ B : Finset (Fin Q.card), B.map emb.toEmbedding ⊆ Q := fun B x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.orderEmbOfFin_mem Q rfl i
  refine Finset.sum_nbij' (fun B => B.map emb.toEmbedding)
    (fun A => Finset.univ.filter (fun i => emb i ∈ A)) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hB ⊢
    refine ⟨hsub B, hQ, ?_⟩
    rw [← hz]
    exact Finset.mem_map_of_mem _ hB
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hA ⊢
    obtain ⟨-, h, hA⟩ := hA
    rw [hz]
    exact hA
  · intro B _; ext i; simp
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_powerset] at hA
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := (hmemQ x).mp (hA.1 hx)
      exact ⟨i, hx, rfl⟩
  · intro B _
    have hcard : (Q \ B.map emb.toEmbedding).card = Q.card - B.card := by
      rw [Finset.card_sdiff_of_subset (hsub B), Finset.card_map]
    have hYB : bsum (B.map emb.toEmbedding) u = ∑ i ∈ B, w i := by
      simp [bsum, Finset.sum_map, hw_def]
    have hYB' : bsum (Q \ B.map emb.toEmbedding) u = -∑ i ∈ B, w i := by
      unfold bsum
      rw [Finset.sum_sdiff_eq_sub (hsub B), ← bsum, h0, ← bsum, hYB, zero_sub]
    have hiff : B.map emb.toEmbedding = Q ↔ B = Finset.univ := by
      constructor
      · intro h
        refine Finset.eq_univ_iff_forall.mpr fun i => ?_
        have : emb i ∈ B.map emb.toEmbedding := by rw [h]; exact Finset.orderEmbOfFin_mem Q rfl i
        simpa using this
      · rintro rfl
        ext x
        simp [hmemQ]
    rw [Finset.card_map, hcard, hYB, hYB', abs_neg, add_self_div_two]
    by_cases hBu : B = Finset.univ
    · rw [ite_eq_left hBu, ite_eq_left (hiff.mpr hBu)]
    · rw [ite_eq_right hBu, ite_eq_right (fun h => hBu (hiff.mp h))]

end TwistedCorrelations.Proof.RS41
