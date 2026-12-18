import Mathlib

/-!
# Task 03: `x / y + y / x ≥ 2` for reals of the same sign

Informal statement: if `x` and `y` are nonzero real numbers of the same sign, then
`x / y + y / x ≥ 2`.

Formalisation choices and pitfalls:
* "Same sign and nonzero" is `0 < x * y`.
* With `0 ≤ x * y` the statement is false: for `x = 0`, `y = 1`, Lean's `y / 0 = 0` and
  `0 / y = 0`, so the sum is `0 < 2`. Division by zero is total in Lean, so nonvanishing
  must be part of the hypothesis.
-/

set_option warn.sorry false in
theorem Task03.statement (x y : ℝ) (h : 0 < x * y) : 2 ≤ x / y + y / x := by
  sorry
