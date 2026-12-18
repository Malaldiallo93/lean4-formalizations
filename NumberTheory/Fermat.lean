import Mathlib

/-!
# Fermat's little theorem

Both forms are derived from Mathlib's `Int.ModEq.pow_card_sub_one_eq_one`.

* `NumberTheory.fermat_little`: `a ^ (p - 1) ≡ 1 [ZMOD p]` when `p` does not divide `a`.
* `NumberTheory.pow_prime_modEq`: `a ^ p ≡ a [ZMOD p]` for every integer `a`.
  (Mathlib: `Int.ModEq.pow_prime_eq_self`.)
-/

namespace NumberTheory

/-- Fermat's little theorem. The Mathlib lemma wants `IsCoprime a p`; for a prime `p` this is
equivalent to `¬ p ∣ a`. -/
theorem fermat_little (p : ℕ) (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    a ^ (p - 1) ≡ 1 [ZMOD p] := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (p : ℤ) a := hpz.irreducible.coprime_iff_not_dvd.mpr ha
  exact Int.ModEq.pow_card_sub_one_eq_one hp hcop.symm

/-- `a ^ p ≡ a` for every `a`: split on whether `p ∣ a`. -/
theorem pow_prime_modEq (p : ℕ) (hp : p.Prime) (a : ℤ) : a ^ p ≡ a [ZMOD p] := by
  by_cases ha : (p : ℤ) ∣ a
  · -- both sides are `≡ 0`, because `p ∣ a` and `p ∣ a ^ p`
    have h1 : a ≡ 0 [ZMOD p] := (Int.modEq_zero_iff_dvd).mpr ha
    have h2 : a ^ p ≡ 0 [ZMOD p] :=
      (Int.modEq_zero_iff_dvd).mpr (dvd_pow ha hp.ne_zero)
    exact h2.trans h1.symm
  · -- multiply `a ^ (p - 1) ≡ 1` by `a`, and use `a ^ (p - 1) * a = a ^ p`
    have h := (fermat_little p hp a ha).mul_right a
    have hpow : a ^ (p - 1) * a = a ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    rw [hpow, one_mul] at h
    exact h

end NumberTheory
