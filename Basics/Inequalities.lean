import Mathlib

/-!
# Simple inequalities

* `Basics.two_mul_le_add_sq`: `2 * a * b ≤ a ^ 2 + b ^ 2` over `ℝ`.
* `Basics.bernoulli`: `1 + n * x ≤ (1 + x) ^ n` for `x ≥ -1`, by induction.

Mathlib has `two_mul_le_add_sq` and `one_add_mul_le_pow`.
-/

namespace Basics

/-- Since `(a - b) ^ 2 ≥ 0` and `(a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b`. -/
theorem two_mul_le_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h' : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b := by ring
  rw [h'] at h
  linarith

/-- Bernoulli's inequality. Induction on `n`; the step multiplies the hypothesis by
`1 + x ≥ 0` and drops the nonnegative term `n * x ^ 2`. -/
theorem bernoulli (x : ℝ) (hx : -1 ≤ x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n := by
  have hx' : 0 ≤ 1 + x := by linarith
  induction n with
  | zero => simp
  | succ k ih =>
    -- multiply `ih` by `1 + x`
    have h1 : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih hx'
    have h2 : 0 ≤ k * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    -- `(1 + k x)(1 + x) = 1 + (k + 1) x + k x ^ 2`
    have h3 : (1 + k * x) * (1 + x) = 1 + (k + 1) * x + k * x ^ 2 := by ring
    rw [pow_succ]
    push_cast
    linarith

end Basics
