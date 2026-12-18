import Mathlib

/-!
# Task 02: solution

Idea: `6 ∣ m` is equivalent to `(m : ZMod 6) = 0`. Casting reduces the claim to a polynomial
identity over the finite ring `ZMod 6`, which `decide` checks for all six residues.
-/

theorem Task02.solution (n : ℕ) : 6 ∣ n * (n + 1) * (2 * n + 1) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  -- only the residue of `n` modulo 6 matters
  generalize (n : ZMod 6) = x
  revert x
  decide
