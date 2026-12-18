import Mathlib

/-!
# Task 01: solution

Idea: write each integer as `k + k` or `2 * k + 1`. The mixed cases contradict the hypothesis;
in the two remaining cases an explicit quotient is given.
-/

theorem Task01.solution (a b : ℤ) (h : Even a ↔ Even b) : 4 ∣ a ^ 2 - b ^ 2 := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · -- both even: `a = k + k`, `b = m + m`
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨k ^ 2 - m ^ 2, by rw [hk, hm]; ring⟩
  · -- `a` even and `b` odd contradicts `h`
    exact absurd (h.mp ha) (Int.not_even_iff_odd.mpr hb)
  · -- `a` odd and `b` even contradicts `h`
    exact absurd (h.mpr hb) (Int.not_even_iff_odd.mpr ha)
  · -- both odd: `a = 2 * k + 1`, `b = 2 * m + 1`
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨k ^ 2 + k - m ^ 2 - m, by rw [hk, hm]; ring⟩
