import Mathlib

/-!
# Divisibility

`Basics.dvd_linear_combination`: if `a ∣ b` and `a ∣ c` then `a ∣ x * b + y * c` over `ℤ`.
The proof uses explicit witnesses. (Mathlib: `Dvd.dvd.linear_comb`.)
-/

namespace Basics

/-- A common divisor of `b` and `c` divides every integer linear combination of them. -/
theorem dvd_linear_combination (a b c x y : ℤ) (hb : a ∣ b) (hc : a ∣ c) :
    a ∣ x * b + y * c := by
  -- unpack the witnesses: `b = a * k` and `c = a * m`
  obtain ⟨k, hk⟩ := hb
  obtain ⟨m, hm⟩ := hc
  -- the quotient of `x * b + y * c` by `a` is `x * k + y * m`
  refine ⟨x * k + y * m, ?_⟩
  rw [hk, hm]
  ring

end Basics
