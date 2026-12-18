import Mathlib

/-!
# `√2` is irrational

* `NumberTheory.sq_ne_two_mul_sq`: a hand proof that `p ^ 2 = 2 * q ^ 2` is impossible for
  coprime naturals `p`, `q`.
* `NumberTheory.irrational_sqrt_two'`: `√2` is irrational, deduced from the previous result.
* A final `example` gets the same statement from Mathlib's `Nat.Prime.irrational_sqrt`.
  (Mathlib already states `irrational_sqrt_two`.)
-/

namespace NumberTheory

/-- If `p ^ 2 = 2 * q ^ 2` then `2` divides both `p` and `q`, contradicting coprimality. -/
theorem sq_ne_two_mul_sq (p q : ℕ) (hcop : p.Coprime q) : p ^ 2 ≠ 2 * q ^ 2 := by
  intro h
  -- `2 ∣ p ^ 2`, so `2 ∣ p` as `2` is prime
  have hp2 : 2 ∣ p := by
    have : 2 ∣ p ^ 2 := ⟨q ^ 2, h⟩
    exact Nat.prime_two.dvd_of_dvd_pow this
  -- write `p = 2 * k`; then `2 * k ^ 2 = q ^ 2`, so `2 ∣ q ^ 2`
  obtain ⟨k, hk⟩ := hp2
  have hq2 : 2 ∣ q := by
    have h' : q ^ 2 = 2 * k ^ 2 := by
      rw [hk] at h
      -- `(2 * k) ^ 2 = 4 * k ^ 2 = 2 * q ^ 2`
      have : 2 * (2 * k ^ 2) = 2 * q ^ 2 := by rw [← h]; ring
      exact (Nat.eq_of_mul_eq_mul_left (by norm_num) this).symm
    exact Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, h'⟩
  -- so `2` divides `gcd p q = 1`
  have hdvd : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨k, hk⟩ hq2
  -- `Nat.Coprime p q` is by definition `Nat.gcd p q = 1`, so it can be used to rewrite
  rw [hcop] at hdvd
  have := Nat.dvd_one.mp hdvd
  omega

/-- `√2` is irrational. If `√2` were a rational `r = p / q` in lowest terms, then
`p ^ 2 = 2 * q ^ 2`, which `sq_ne_two_mul_sq` excludes. -/
theorem irrational_sqrt_two' : Irrational (√2) := by
  -- `Irrational x` means that `x` is not the image of a rational number `r`
  rintro ⟨r, hr⟩
  -- `r ^ 2 = 2`, first in `ℝ`, then in `ℚ`
  have hsq : r ^ 2 = 2 := by
    have h : (r : ℝ) ^ 2 = 2 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
    exact_mod_cast h
  -- clear the denominator, using `r * r.den = r.num`
  have hq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    rw [← hsq, ← mul_pow, Rat.mul_den_eq_num]
  have hz : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  -- the numerator is an integer; pass to its absolute value to work in `ℕ`
  have hn : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    zify
    rw [sq_abs]
    exact hz
  -- `r.reduced` says that numerator and denominator are coprime
  exact sq_ne_two_mul_sq _ _ r.reduced hn

/-- The same result by reusing Mathlib: `√p` is irrational for every prime `p`. This is how
Mathlib itself proves `irrational_sqrt_two`. -/
example : Irrational (√2) := by
  simpa using Nat.prime_two.irrational_sqrt

end NumberTheory
