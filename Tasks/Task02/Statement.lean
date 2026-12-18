import Mathlib

/-!
# Task 02: `n (n + 1) (2 n + 1) / 6` is an integer

Informal statement: for every natural number `n`, the number `n (n + 1) (2 n + 1) / 6` is an
integer (it equals `0² + 1² + ... + n²`).

Formalisation choices and pitfalls:
* The literal Lean text `n * (n + 1) * (2 * n + 1) / 6 : ℕ` is a truncated division, which is
  always a natural number. A statement about it would say nothing, so it would be vacuous.
* The correct content is exact divisibility: `6 ∣ n * (n + 1) * (2 * n + 1)`.
-/

set_option warn.sorry false in
theorem Task02.statement (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  sorry
