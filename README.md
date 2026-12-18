# lean4-formalizations

[![CI](https://github.com/Malaldiallo93/lean4-formalizations/actions/workflows/ci.yml/badge.svg)](https://github.com/Malaldiallo93/lean4-formalizations/actions/workflows/ci.yml)

A small collection of Lean 4 formalizations on top of Mathlib: elementary sums and
inequalities, number theory, basic analysis, and a few "tasks" in the format
informal statement / Lean statement / separate solution.

Many results below already exist in Mathlib. They are **re-proved as exercises** (with short,
readable proofs), not offered as new contributions. The Mathlib name of the equivalent result is
given in the table; these names were checked with `#check` against the pinned Mathlib.

## Versions and reproducibility

| Component | Version |
| --- | --- |
| Lean | `v4.37.1` (see `lean-toolchain`) |
| Mathlib | `v4.37.1` (see `lakefile.toml` and `lake-manifest.json`) |

```sh
lake exe cache get          # download the prebuilt Mathlib cache
lake build --wfail          # build everything; any warning is an error
lake env lean scripts/Audit.lean   # run the audit described below
```

The audit reads compiled files, so run it after `lake build`. A `sorry` fails the build everywhere
except in `Tasks/*/Statement.lean`, where the warning is disabled on purpose; the audit checks
that the solutions do not depend on `sorry`.

CI runs the same build and the audit on every push to `main` and on every pull request.

## Layout

* `Basics/`, `NumberTheory/`, `Analysis/`: the theorems below, one namespace per directory
  (`Basics`, `NumberTheory`, `Analysis`) to avoid clashes with Mathlib names.
* `Tasks/TaskNN/Statement.lean` and `Solution.lean`: see "Tasks".
* `Basics.lean`, `NumberTheory.lean`, `Analysis.lean`, `Tasks.lean`: roots that only import.
* `scripts/Audit.lean`: consistency checks, outside the libraries.

## Theorems

| File | Declaration | Content | Mathlib equivalent |
| --- | --- | --- | --- |
| [Basics/Sums](Basics/Sums.lean) | `gauss_sum` | `2 * ∑ i ∈ range (n+1), i = n*(n+1)` (induction) | `Finset.sum_range_id_mul_two` (different form) |
| | `gauss_sum_div` | same with `/ 2` | `Finset.sum_range_id` (different indexing) |
| | `geom_sum_mul` | `(q-1) * ∑ i ∈ range n, q^i = q^n - 1` on `ℝ` | `mul_geom_sum` |
| | `geom_sum_eq_div` | fraction form, `q ≠ 1` | `geom_sum_eq` |
| [Basics/Divisibility](Basics/Divisibility.lean) | `dvd_linear_combination` | `a ∣ b → a ∣ c → a ∣ x*b + y*c` on `ℤ` | `Dvd.dvd.linear_comb` |
| [Basics/Parity](Basics/Parity.lean) | `even_mul_succ` | `Even (n*(n+1))` on `ℕ` | `Nat.even_mul_succ_self` |
| | `even_sq_iff` | `Even (n^2) ↔ Even n` on `ℤ` | `Int.even_pow'` |
| [Basics/Inequalities](Basics/Inequalities.lean) | `two_mul_le_add_sq` | `2*a*b ≤ a^2 + b^2` on `ℝ` | `two_mul_le_add_sq` |
| | `bernoulli` | `1 + n*x ≤ (1+x)^n` for `-1 ≤ x` | `one_add_mul_le_pow` (needs only `-2 ≤ x`) |
| [NumberTheory/InfinitePrimes](NumberTheory/InfinitePrimes.lean) | `exists_prime_gt`, `infinite_primes` | Euclid via `minFac (n ! + 1)` | `Nat.exists_infinite_primes`, `Nat.infinite_setOfPred_prime` |
| [NumberTheory/SqrtTwo](NumberTheory/SqrtTwo.lean) | `sq_ne_two_mul_sq` | `Coprime p q → p^2 ≠ 2*q^2`, by hand | none directly |
| | `irrational_sqrt_two'` | `Irrational √2`, deduced from the previous line | `irrational_sqrt_two` |
| [NumberTheory/Fermat](NumberTheory/Fermat.lean) | `fermat_little` | `a^(p-1) ≡ 1 [ZMOD p]` if `¬ p ∣ a` | `Int.ModEq.pow_card_sub_one_eq_one` (used) |
| | `pow_prime_modEq` | `a^p ≡ a [ZMOD p]` | `Int.ModEq.pow_prime_eq_self` |
| [Analysis/Sequences](Analysis/Sequences.lean) | `SeqLimit` | `∀ ε > 0, ∃ N, ∀ n ≥ N, \|u n - l\| < ε` | `Filter.Tendsto` |
| | `seqLimit_one_div` | `1/(n+1) → 0` | `tendsto_one_div_add_atTop_nhds_zero_nat` |
| | `SeqLimit.unique` | uniqueness of limits | `tendsto_nhds_unique` |
| | `seqLimit_iff_tendsto` | `SeqLimit u l ↔ Tendsto u atTop (𝓝 l)` | `Metric.tendsto_atTop` (used) |
| [Analysis/Continuity](Analysis/Continuity.lean) | `sq_epsilon_delta` | explicit ε-δ for `x²`, `δ = min 1 (ε/(2\|a\|+1))` | none directly |
| | `continuous_sq'` | `Continuous (fun x : ℝ => x^2)` from the above | `continuous_pow` |

## Formalization choices

* `ℕ` versus `ℤ`/`ℝ`: natural subtraction and division are truncated, so statements involving
  `-` or `/` are placed over `ℤ` or `ℝ`, or written as divisibility. There are two deliberate
  exceptions. In `gauss_sum_div` the division by `2` is exact, which follows from `gauss_sum`.
  In `fermat_little` the exponent `p - 1` is a natural subtraction, which is not truncated
  because a prime satisfies `1 ≤ p`.
* Sums use `Finset.range n`, which is `{0, ..., n-1}`; hence `range (n+1)` for Gauss and `range n`
  for the geometric sum.
* `SeqLimit` is a plain definition with the usual quantifiers, and is related to Mathlib's
  `Tendsto` by a separate theorem rather than being replaced by it.
* Fermat's little theorem is stated with `¬ (p : ℤ) ∣ a`, converted to the `IsCoprime`
  hypothesis that Mathlib expects.
* `autoImplicit` is disabled, so all variables are bound explicitly.

## Tasks

Each task has `Statement.lean` (informal statement in a comment, the Lean statement proved by
`sorry`, with the formalization pitfalls) and `Solution.lean` (the same statement, written out
again, with a proof). `Solution` does not import `Statement`. The audit checks that the two
types are identical.

| Task | Informal statement | Lean statement | Pitfall |
| --- | --- | --- | --- |
| [01](Tasks/Task01/Statement.lean) | same parity implies `4 ∣ a² - b²` | `(a b : ℤ) (h : Even a ↔ Even b) : 4 ∣ a^2 - b^2` | truncated subtraction on `ℕ` |
| [02](Tasks/Task02/Statement.lean) | `n(n+1)(2n+1)/6` is an integer | `(n : ℕ) : 6 ∣ n*(n+1)*(2*n+1)` | `ℕ` division is always an integer, so the literal statement is empty |
| [03](Tasks/Task03/Statement.lean) | `x/y + y/x ≥ 2` for same-sign reals | `(h : 0 < x*y) : 2 ≤ x/y + y/x` | with `0 ≤ x*y` it is false at `x = 0` since `y/0 = 0` |
| [04](Tasks/Task04/Statement.lean) | positive continuous `f` on `[a,b]` has a positive lower bound | `ContinuousOn f (Icc a b)`, `∃ m > 0, ∀ x ∈ Icc a b, m ≤ f x` | `ContinuousOn`, quantifier order, closed interval needed, `a ≤ b` not needed |

## What the audit does and does not guarantee

`lake env lean scripts/Audit.lean` fails (nonzero exit code) if:

* a declaration in the four libraries depends on an axiom other than `propext`,
  `Classical.choice`, `Quot.sound`, outside the `Tasks.*.Statement` modules (so, no `sorry`
  in solutions);
* a task has a statement without a solution or the converse, one of the two
  theorems is declared in the wrong module, or their types differ (structural comparison of the
  terms and of the universe parameters);
* a `.lean` file under the four directories is not imported by the roots (`lake build` would still compile it, but
  the axiom check would not see it).

It does **not** check that a Lean statement is a faithful formalization of its informal text.
That has to be reviewed by reading the statements and the notes in each `Statement.lean`.
