import Mathlib

/-!
# A247821: Numbers k such that sigma(sigma(2k-1)) is a prime p.

Source: https://oeis.org/A247821
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A247821 (Jaroslav Krizek, Sep 28 2014), first comment:
Conjecture: The primes p are Mersenne primes (A000668).

Conventions:
* The sequence has offset 1 (data 2, 1334, 1969, 28669, 86006, 126961, 338603654, 536801281,
  366479720500691270, 375344017599431990, 500461553802019261, 554079264075351985, ...).
* sigma(m) is the sum of the divisors of m (`∑ d ∈ m.divisors, d`); a Mersenne prime is a prime of
  the form 2^m - 1.
* The primes p are the prime values of sigma(sigma(2k-1)), k >= 1 (2k - 1 is not truncated for k
  >= 1).
-/

namespace OMA.S_oeis_a247821

/-- The conjecture recorded in A247821. -/
theorem main : ∀ k : ℕ, 1 ≤ k → (∑ d ∈ (∑ e ∈ (2 * k - 1).divisors, e).divisors, d).Prime →
    ∃ m : ℕ, ∑ d ∈ (∑ e ∈ (2 * k - 1).divisors, e).divisors, d = 2 ^ m - 1 := by
  sorry

end OMA.S_oeis_a247821
