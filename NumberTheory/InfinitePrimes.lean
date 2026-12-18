import Mathlib

/-!
# There are infinitely many primes

Euclid's argument: the smallest prime factor of `n ! + 1` is larger than `n`.
This is also the argument behind Mathlib's proof; it is written out step by step here.
Mathlib has `Nat.exists_infinite_primes` and `Nat.infinite_setOfPred_prime`.
-/

namespace NumberTheory

/-- For every `n` there is a prime `p > n`. Take `p = minFac (n ! + 1)`. -/
theorem exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  -- `n ! + 1 ≠ 1` because `n ! > 0`, so its smallest factor is prime
  have hne : n.factorial + 1 ≠ 1 := by
    have := Nat.factorial_pos n
    omega
  have hp : (n.factorial + 1).minFac.Prime := Nat.minFac_prime hne
  refine ⟨(n.factorial + 1).minFac, ?_, hp⟩
  -- suppose `p ≤ n`; then `p ∣ n !`, and also `p ∣ n ! + 1`, hence `p ∣ 1`
  by_contra hle
  have hle' : (n.factorial + 1).minFac ≤ n := not_lt.mp hle
  have h1 : (n.factorial + 1).minFac ∣ n.factorial := Nat.dvd_factorial hp.pos hle'
  have h2 : (n.factorial + 1).minFac ∣ n.factorial + 1 := Nat.minFac_dvd _
  have h3 : (n.factorial + 1).minFac ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

/-- The set of primes is infinite: it has an element above every bound. -/
theorem infinite_primes : {p : ℕ | p.Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  obtain ⟨p, hnp, hp⟩ := exists_prime_gt n
  exact ⟨p, hp, hnp⟩

end NumberTheory
