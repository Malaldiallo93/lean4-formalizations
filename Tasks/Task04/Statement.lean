import Mathlib

/-!
# Task 04: a positive continuous function on `[a, b]` has a positive lower bound

Informal statement: if `f` is continuous and strictly positive on the closed interval
`[a, b]`, then there is a constant `m > 0` with `f x ≥ m` for all `x ∈ [a, b]`.

Formalisation choices and pitfalls:
* `ContinuousOn f (Set.Icc a b)` is continuity of the restriction to the interval. Using
  `Continuous f` would be a stronger, different hypothesis.
* Order of quantifiers: `m` is chosen before `x` (`∃ m > 0, ∀ x, ...`). The weaker
  `∀ x, ∃ m > 0, m ≤ f x` is just positivity.
* The interval must be closed (compact). On `(0, 1]` the function `x ↦ x` is positive and
  continuous but has no positive lower bound.
* No hypothesis `a ≤ b` is needed: if `a > b` the interval is empty and the claim holds
  vacuously (take `m = 1`).
-/

set_option warn.sorry false in
theorem Task04.statement (f : ℝ → ℝ) (a b : ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f x) : ∃ m > 0, ∀ x ∈ Set.Icc a b, m ≤ f x := by
  sorry
