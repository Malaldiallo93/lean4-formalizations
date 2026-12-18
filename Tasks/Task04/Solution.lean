import Mathlib

/-!
# Task 04: solution

Idea: a continuous function on a compact set attains its minimum (extreme value theorem,
`IsCompact.exists_isMinOn`). That minimum is positive, so it is the constant `m`.
-/

theorem Task04.solution (f : ℝ → ℝ) (a b : ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (hpos : ∀ x ∈ Set.Icc a b, 0 < f x) : ∃ m > 0, ∀ x ∈ Set.Icc a b, m ≤ f x := by
  rcases (Set.Icc a b).eq_empty_or_nonempty with hempty | hne
  · -- empty interval: any `m > 0` works vacuously
    refine ⟨1, one_pos, fun x hx => ?_⟩
    rw [hempty] at hx
    exact absurd hx (Set.notMem_empty x)
  · -- the minimum point `x₀` exists by compactness of `[a, b]`
    obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
    -- `hmin : IsMinOn f (Icc a b) x₀` unfolds to `∀ x ∈ Icc a b, f x₀ ≤ f x`
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩
