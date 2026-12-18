import Mathlib

/-!
# Limits of real sequences

`Analysis.SeqLimit u l` is the epsilon-N definition of `u n → l`.

* `Analysis.seqLimit_one_div`: `1 / (n + 1) → 0`.
* `Analysis.SeqLimit.unique`: limits are unique.
* `Analysis.seqLimit_iff_tendsto`: agreement with Mathlib's `Filter.Tendsto`.
-/

namespace Analysis

/-- `u n` tends to `l`: for every `ε > 0` the terms are eventually within `ε` of `l`. -/
def SeqLimit (u : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - l| < ε

/-- `1 / (n + 1) → 0`. Choose `N > 1 / ε` (Archimedean property). -/
theorem seqLimit_one_div : SeqLimit (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- `1 / ε < n + 1`, hence `1 / (n + 1) < ε`
  have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
  have h2 : 1 / ((n : ℝ) + 1) < ε := (one_div_lt hpos hε).mpr h1
  rw [sub_zero, abs_of_pos (by positivity)]
  exact h2

/-- Uniqueness of limits. If `l₁ ≠ l₂`, take `ε = |l₁ - l₂| / 2` and a term close to both. -/
theorem SeqLimit.unique {u : ℕ → ℝ} {l₁ l₂ : ℝ} (h₁ : SeqLimit u l₁) (h₂ : SeqLimit u l₂) :
    l₁ = l₂ := by
  by_contra hne
  have hd : 0 < |l₁ - l₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N₁, hN₁⟩ := h₁ (|l₁ - l₂| / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (|l₁ - l₂| / 2) (by positivity)
  -- a term beyond both thresholds is within `ε` of both limits
  have hn₁ := hN₁ (max N₁ N₂) (le_max_left _ _)
  have hn₂ := hN₂ (max N₁ N₂) (le_max_right _ _)
  -- triangle inequality: `|l₁ - l₂| ≤ |l₁ - u n| + |u n - l₂|`
  have htri : |l₁ - l₂| ≤ |u (max N₁ N₂) - l₁| + |u (max N₁ N₂) - l₂| := by
    calc |l₁ - l₂| ≤ |l₁ - u (max N₁ N₂)| + |u (max N₁ N₂) - l₂| := abs_sub_le _ _ _
      _ = |u (max N₁ N₂) - l₁| + |u (max N₁ N₂) - l₂| := by rw [abs_sub_comm l₁]
  linarith

/-- The ε-N definition agrees with Mathlib's filter-based `Tendsto`. -/
theorem seqLimit_iff_tendsto (u : ℕ → ℝ) (l : ℝ) :
    SeqLimit u l ↔ Filter.Tendsto u Filter.atTop (nhds l) := by
  rw [Metric.tendsto_atTop]
  simp only [SeqLimit, Real.dist_eq]

end Analysis
