import Mathlib

/-!
# Task 03: solution

Idea: put the sum over the common denominator `y * x > 0`, then use `(x - y) ^ 2 ≥ 0`.
-/

theorem Task03.solution (x y : ℝ) (h : 0 < x * y) : 2 ≤ x / y + y / x := by
  -- `x` and `y` are nonzero, otherwise the product would be `0`
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hyx : 0 < y * x := by rw [mul_comm]; exact h
  rw [div_add_div _ _ hy hx, le_div_iff₀ hyx]
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  have hexp : (x - y) ^ 2 = x * x + y * y - 2 * (y * x) := by ring
  linarith
