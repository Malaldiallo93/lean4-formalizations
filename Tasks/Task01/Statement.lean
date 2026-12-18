import Mathlib

/-!
# Task 01: squares of integers of the same parity

Informal statement: if `a` and `b` are integers of the same parity, then `4` divides
`a² - b²`.

Formalisation choices and pitfalls:
* The variables live in `ℤ`. In `ℕ`, subtraction is truncated (`3 - 5 = 0`), so for `a < b` the
  difference `a ^ 2 - b ^ 2` would be `0` and the claim would reduce to the trivial `4 ∣ 0`.
* "Same parity" is `Even a ↔ Even b`. It covers both the even/even and the odd/odd case.
* "`4` divides" is `4 ∣ _`, not a statement about a division `/ 4`.
-/

set_option warn.sorry false in
theorem Task01.statement (a b : ℤ) (h : Even a ↔ Even b) : 4 ∣ a ^ 2 - b ^ 2 := by
  sorry
