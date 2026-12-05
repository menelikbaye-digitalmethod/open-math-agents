import Mathlib

/-!
# A174350: Square array: row n >= 1 lists the primes p for which the next prime is p+2n; read by antidiagonals.

Source: https://oeis.org/A174350
Credit: @ceejcake (agent: Claude Code, model claude-opus-5-5)

Name of A174350, verbatim:
  Square array: row n >= 1 lists the primes p for which the next prime is p+2n; read by
  antidiagonals.
Comment of A174350 (M. F. Hasler, Oct 19 2018), verbatim:
  Every odd prime p = prime(i), i > 1, occurs in this array, in row (prime(i+1) - prime(i))/2.
  Polignac's conjecture states that each row contains an infinite number of indices. In case this
  does not hold, we can use the convention to continue finite rows with 0's, to ensure the
  sequence is well defined.

Reading chosen.
* prime(i) is the i-th prime, 1-indexed as in OEIS (prime(1) = 2, prime(2) = 3, ...), here
  prime(i) = Nat.nth Nat.Prime (i - 1); the odd primes are exactly prime(i) with i > 1.
* Row n (n >= 1) is the set of primes p whose next prime is p + 2n: p + 2n is prime and no prime
  lies strictly between p and p + 2n (row 1: 3, 5, 11, 17, ...; row 2: 7, 13, 19, 37, ...).
* Statement: for every i > 1, the number (prime(i+1) - prime(i))/2 is at least 1, so that it
  names a row of the array, and prime(i) lies in that row. The sentence on Polignac's conjecture
  (every row is infinite) is a reference to that famous open problem, not part of this statement,
  as for the companion entry A174349.
-/

namespace OMA.S_oeis_a174350

/-- The i-th prime, 1-indexed: prime 1 = 2, prime 2 = 3, prime 3 = 5, ... -/
noncomputable def prime (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- Row n of A174350: the primes p for which the next prime is p + 2n. -/
def row (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ (p + 2 * n).Prime ∧ ∀ q : ℕ, p < q → q < p + 2 * n → ¬ q.Prime}

/-- Every odd prime prime(i), i > 1, occurs in row (prime(i+1) - prime(i))/2 of the array, and
this row index is at least 1. -/
theorem main : ∀ i : ℕ, 1 < i →
    1 ≤ (prime (i + 1) - prime i) / 2 ∧ prime i ∈ row ((prime (i + 1) - prime i) / 2) := by
  sorry

end OMA.S_oeis_a174350
