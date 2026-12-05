import Mathlib

/-!
# A092131: Distance from 2^n to the next prime.

Source: https://oeis.org/A092131
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A092131 by Jianing Song, May 28 2024:
Conjecture: Every odd number which is not a Sierpinski number is a term. In other words, for every
odd k which is not a Sierpinski number, there exists some n >= 1 such that 2^n + 1, 2^n + 3, ...,
2^n + (k - 2) are all composite while 2^n + k is prime.

Conventions:
* The sequence has offset 1 (data: 0, 1, 3, 1, 5, 3, 3, 1, 9, 7, 5, 3, 17, 27, 3, 1, ...).
* `nextPrime m` is the least prime >= m, matching PARI's `nextprime(2^n)` in the entry: for n = 1,
  `2^1 = 2` is prime so `a 1 = 0`; for n >= 2, `2^n` is even and >= 4 so `a n = nextPrime (2^n) - 2^n`
  is the least positive (necessarily odd) k such that `2^n + k` is prime.
* `IsSierpinski k` follows A076336 (cited by Jianing Song): k is an odd natural number such that
  `k * 2^m + 1` is composite (not prime, as `k * 2^m + 1 >= 3`) for all m >= 1. (Note that A076336
  records the open conjecture that this set coincides with the dual Sierpinski numbers of A067760,
  odd k with `2^m + k` composite for all m >= 1.)
* Since `a 1 = 0` is even and `a 2 = 1`, for every odd k >= 1 the condition `∃ n >= 1, a n = k` is
  equivalent to Jianing Song's reformulation (`∃ n >= 1` with `2^n + 1, ..., 2^n + (k - 2)`
  composite and `2^n + k` prime).
-/

namespace OMA.S_oeis_a092131

/-- The least prime >= m. -/
def nextPrime (m : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes m)

/-- A092131(n) = nextprime(2^n) - 2^n, for n >= 1. -/
def a (n : ℕ) : ℕ := nextPrime (2 ^ n) - 2 ^ n

/-- k is a Sierpinski number (A076336): odd k such that k * 2^m + 1 is composite for all m >= 1. -/
def IsSierpinski (k : ℕ) : Prop :=
  Odd k ∧ ∀ m : ℕ, 1 ≤ m → ¬ (k * 2 ^ m + 1).Prime

/-- The conjecture recorded in A092131: every odd non-Sierpinski number occurs in A092131. -/
theorem main : ∀ k : ℕ, Odd k → ¬ IsSierpinski k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a092131
