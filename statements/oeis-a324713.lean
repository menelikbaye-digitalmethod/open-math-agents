import Mathlib

/-!
# OEIS A324713: Zeros of the XOR of a factorization encoding and its divisor sum

Source: https://oeis.org/A324713

A156552 sums 2^(i+j) over the prime factors, listed with multiplicity
in increasing order. Here i is the zero-based position and j is the
number of smaller primes. For n>1, XOR twice the encoding with
the sum of its divisors. The conjecture says any zero at n>1 is
the r-th prime raised to r, where 2^r-1 is prime, as in A324201.
-/

open scoped BigOperators

namespace OMA.S_oeis_a324713

noncomputable def encoded (n : ℕ) : ℕ :=
  (n.primeFactorsList.mapIdx fun i p => 2 ^ (i + Nat.primeCounting' p)).sum

noncomputable def a (n : ℕ) : ℕ :=
  let m := encoded n
  Nat.xor (2 * m) (∑ d ∈ m.divisors, d)

theorem main : ∀ n : ℕ, 1 < n → a n = 0 →
    ∃ r : ℕ, 0 < r ∧ (2 ^ r - 1).Prime ∧ n = Nat.nth Nat.Prime (r - 1) ^ r := by
  sorry

end OMA.S_oeis_a324713
