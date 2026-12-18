import Mathlib

/-!
# Sums: Gauss and geometric series

* `Basics.gauss_sum`: `2 * (0 + 1 + ... + n) = n * (n + 1)`, by induction.
* `Basics.gauss_sum_div`: the same statement with an (exact) division by `2`.
* `Basics.geom_sum_mul`: `(q - 1) * (1 + q + ... + q ^ (n - 1)) = q ^ n - 1` over `ℝ`.
* `Basics.geom_sum_eq_div`: the fraction form when `q ≠ 1`.

These results already exist in Mathlib (`Finset.sum_range_id_mul_two`,
`Finset.sum_range_id`, `mul_geom_sum`, `geom_sum_eq`); they are re-proved here as exercises.
-/

namespace Basics

/-- Gauss's formula, in the multiplied form (no division). Induction on `n`. -/
theorem gauss_sum (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    -- peel off the last term, use the hypothesis, then both sides are polynomial in `k`
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Gauss's formula with a division. The division in `ℕ` is truncated, so it is only
meaningful because `n * (n + 1)` is even; here this follows from `gauss_sum`, since the
numerator is `2 * s` and `2 * s / 2 = s`. -/
theorem gauss_sum_div (n : ℕ) : ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) / 2 := by
  have h := gauss_sum n
  rw [← h]
  -- `2 * s / 2 = s`
  exact (Nat.mul_div_cancel_left _ (by norm_num)).symm

/-- Geometric sum, multiplied form, over `ℝ`. Induction on `n`. -/
theorem geom_sum_mul (q : ℝ) (n : ℕ) : (q - 1) * ∑ i ∈ Finset.range n, q ^ i = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Geometric sum as a fraction, valid when `q ≠ 1`. -/
theorem geom_sum_eq_div (q : ℝ) (hq : q ≠ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i = (q ^ n - 1) / (q - 1) := by
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  -- multiply out: `x = a / b` iff `b * x = a`, for `b ≠ 0`
  rw [eq_div_iff hne, mul_comm]
  exact geom_sum_mul q n

end Basics
