import Mathlib

/-!
# A247791: Primes p such that there is a prime q for which sigma(sigma(2*q-1)) = p.

Source: https://oeis.org/A247791
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A247791 (Jaroslav Krizek, Sep 28 2014), first
conjecture: Conjecture: Subsequence of Mersenne primes.

Conventions:
* The sequence has offset 1 (data 7, 131071, 524287, ...).
* sigma(m) is the sum of the divisors of m (`∑ d ∈ m.divisors, d`); a Mersenne prime is a prime of
  the form 2^m - 1.
* The terms are the primes p = sigma(sigma(2q - 1)) with q prime; the conjecture says that each of
  them is of the form 2^m - 1.
-/

namespace OMA.S_oeis_a247791

/-- The conjecture recorded in A247791. -/
theorem main : ∀ q : ℕ, q.Prime → (∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d).Prime →
    ∃ m : ℕ, ∑ d ∈ (∑ e ∈ (2 * q - 1).divisors, e).divisors, d = 2 ^ m - 1 := by
  sorry

end OMA.S_oeis_a247791
