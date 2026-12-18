import Mathlib

/-!
# Parity

* `Basics.even_mul_succ`: `n * (n + 1)` is even for `n : ℕ`.
* `Basics.even_sq_iff`: `n ^ 2` is even iff `n` is even, for `n : ℤ`.

Mathlib has `Nat.even_mul_succ_self` and `Int.even_pow'`.
-/

namespace Basics

/-- Of two consecutive naturals one is even, so their product is even. -/
theorem even_mul_succ (n : ℕ) : Even (n * (n + 1)) := by
  -- case split on the parity of `n`
  rcases Nat.even_or_odd n with h | h
  · exact h.mul_right (n + 1)
  · -- `n` odd implies `n + 1` even
    have h1 : Even (n + 1) := h.add_one
    exact h1.mul_left n

/-- A square is even iff its root is. -/
theorem even_sq_iff (n : ℤ) : Even (n ^ 2) ↔ Even n := by
  constructor
  · -- contrapositive: an odd number has an odd square
    intro h
    by_contra hn
    have hodd : Odd n := Int.not_even_iff_odd.mp hn
    have : Odd (n ^ 2) := hodd.pow
    exact (Int.not_even_iff_odd.mpr this) h
  · intro h
    -- `n ^ 2 = n * n`
    rw [pow_two]
    exact h.mul_right n

end Basics
