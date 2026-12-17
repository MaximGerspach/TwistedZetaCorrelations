/-
  LeanAI.Basic — smoke test.

  If this file compiles with no errors, your Lean + Mathlib install works.
  `import Mathlib.Tactic` pulls in the whole tactic library (ring, linarith,
  norm_num, field_simp, positivity, omega, ...).  Importing all of `Mathlib`
  is also fine once the cache is downloaded, just slower to load.
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Real.Irrational

namespace LeanAI

/-- Pure algebra: `ring` closes commutative-ring identities. -/
theorem binomial_square (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

/-- Numeric goals: `norm_num` evaluates. -/
theorem small_arith : (2 : ℕ) ^ 10 = 1024 := by
  norm_num

/-- Induction, written by hand. -/
theorem sum_first_n (n : ℕ) : 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

/-- Inequalities: `nlinarith` / `positivity` do the heavy lifting. -/
theorem amgm_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- Reusing a real Mathlib result. -/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) :=
  irrational_sqrt_two

end LeanAI
