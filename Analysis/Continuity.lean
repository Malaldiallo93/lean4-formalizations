import Mathlib

/-!
# Continuity of `x ↦ x ^ 2`

* `Analysis.sq_epsilon_delta`: an explicit epsilon-delta proof, with
  `δ = min 1 (ε / (2 * |a| + 1))`.
* `Analysis.continuous_sq'`: `Continuous (fun x : ℝ => x ^ 2)`, deduced from the previous result.
  (Mathlib: `continuous_pow`.)
-/

namespace Analysis

/-- Idea: `|x ^ 2 - a ^ 2| = |x - a| * |x + a|`. With `δ ≤ 1` we get `|x + a| < 2 |a| + 1`,
and `|x - a| < ε / (2 |a| + 1)` finishes. -/
theorem sq_epsilon_delta (a : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ, |x - a| < δ → |x ^ 2 - a ^ 2| < ε := by
  have hK : 0 < 2 * |a| + 1 := by positivity
  refine ⟨min 1 (ε / (2 * |a| + 1)), lt_min one_pos (div_pos hε hK), ?_⟩
  intro x hx
  have hx1 : |x - a| < 1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : |x - a| < ε / (2 * |a| + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  -- bound on `|x + a|`
  have hxa : |x| < |a| + 1 := by
    have : |x| ≤ |x - a| + |a| := by
      calc |x| = |(x - a) + a| := by rw [sub_add_cancel]
        _ ≤ |x - a| + |a| := abs_add_le _ _
    linarith
  have hsum : |x + a| < 2 * |a| + 1 := by
    have : |x + a| ≤ |x| + |a| := abs_add_le _ _
    linarith
  -- factor and combine
  have hfac : x ^ 2 - a ^ 2 = (x - a) * (x + a) := by ring
  calc |x ^ 2 - a ^ 2| = |x - a| * |x + a| := by rw [hfac, abs_mul]
    _ ≤ |x - a| * (2 * |a| + 1) := mul_le_mul_of_nonneg_left hsum.le (abs_nonneg _)
    _ < ε / (2 * |a| + 1) * (2 * |a| + 1) := mul_lt_mul_of_pos_right hx2 hK
    _ = ε := div_mul_cancel₀ ε hK.ne'

/-- Continuity of `x ↦ x ^ 2`, using Mathlib's ε-δ characterisation `Metric.continuous_iff`
and the explicit result above. -/
theorem continuous_sq' : Continuous (fun x : ℝ => x ^ 2) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  obtain ⟨δ, hδ, h⟩ := sq_epsilon_delta a ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  exact h x hx

end Analysis
