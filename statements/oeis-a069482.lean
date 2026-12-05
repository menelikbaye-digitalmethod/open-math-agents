import Mathlib

/-!
# A069482: a(n) = prime(n+1)^2 - prime(n)^2

Source: https://oeis.org/A069482
Credit: @gaudinfrederic

Conjecture (Richard R. Forberg, in the entry): "The sum of prime factors with
repetition (sopfr) applied to a(n), A001414(a(n)), covers all integers covered
by sopfr, except 2,3,4,6,7,10,13,15." (The entry also notes that sopfr itself,
defined for `m ≥ 2`, does not cover 0 and 1. A second informal conjecture about
unbounded tallies is not formalized here.)

## Encoding

* `prime i` is the `i`-th prime, 1-indexed (`Nat.nth Nat.Prime (i - 1)`), and
  `a n = (prime (n + 1))^2 - (prime n)^2`; the squares increase, so `ℕ`
  subtraction is exact.
* `sopfr m` is the sum of the prime factors of `m` counted with multiplicity,
  `Nat.primeFactorsList m |>.sum` (OEIS A001414).
* `m` is "covered by sopfr" when `m = sopfr k` for some `k ≥ 2`; the conjecture
  says every such `m` outside `{2,3,4,6,7,10,13,15}` is `sopfr (a n)` for some
  `n ≥ 1`. The data starts `a 1 = 5, a 2 = 16, a 3 = 24, a 4 = 72, a 5 = 48`.
-/

namespace OMA.S_oeis_a069482

/-- The `i`-th prime, 1-indexed. -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- `a n = prime (n + 1) ^ 2 - prime n ^ 2`. -/
noncomputable def a (n : ℕ) : ℕ := (prime (n + 1)) ^ 2 - (prime n) ^ 2

/-- `sopfr m`: the sum of the prime factors of `m` with repetition. -/
def sopfr (m : ℕ) : ℕ := (Nat.primeFactorsList m).sum

/-- The set of excluded values in the conjecture. -/
def excluded : Finset ℕ := {2, 3, 4, 6, 7, 10, 13, 15}

/-- The conjecture on A069482. -/
theorem main : ∀ m : ℕ, (∃ k : ℕ, 2 ≤ k ∧ m = sopfr k) → m ∉ excluded →
    ∃ n : ℕ, 1 ≤ n ∧ sopfr (a n) = m := by
  sorry

end OMA.S_oeis_a069482
