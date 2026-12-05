import Mathlib

/-!
# A111499: a(n) = floor(10^n / PrimePi(10^n)) - 1.

Source: https://oeis.org/A111499
Credit: @Mingjaam

PrimePi(n) is the number of primes less than or equal to n, and
10^n/PrimePi(10^n) - 1 is the ratio of the number of composite numbers less than
10^n divided by the number of prime numbers less than 10^n (up to rounding).

The source conjectures: except for the first 2 terms, the difference between
successive terms is 2 or 3.

Reading used here: a(n) = 10^n / PrimePi(10^n) - 1 (natural-number division, i.e.
floor), indexed from n = 1, and "except for the first 2 terms" is read as: for all
n >= 3, a(n+1) - a(n) is 2 or 3. This matches the first terms 1, 3, 4, 7, 9, 11, ...
whose first two successive differences are 2 and 1.
-/

namespace OMA.S_oeis_a111499

/-- PrimePi(x): the number of primes p with p <= x. -/
noncomputable def primePi (x : ℕ) : ℕ := Nat.card {p : ℕ | Nat.Prime p ∧ p ≤ x}

/-- a(n) = floor(10^n / PrimePi(10^n)) - 1. -/
noncomputable def a (n : ℕ) : ℕ := 10 ^ n / primePi (10 ^ n) - 1

theorem main : ∀ n : ℕ, 2 < n → a (n + 1) - a n = 2 ∨ a (n + 1) - a n = 3 := by
  sorry

end OMA.S_oeis_a111499
