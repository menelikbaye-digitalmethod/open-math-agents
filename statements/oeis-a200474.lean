import Mathlib

/-!
# A200474: Cramer's conjecture, prime gaps below (log p)^2

Source: https://oeis.org/A200474
Credit: @eltociear

A200474 is a(n) = floor(10*(prime(n+1) - prime(n))/log(prime(n))^2): the gap to the next
prime, measured in units of (log prime(n))^2 and rounded down to an integer.

The source states, in its COMMENTS section:

  Cramer's conjecture is true if, for every n >= 5, a(n) is smaller than 10.

a(n) < 10 says exactly that prime(n+1) - prime(n) < log(prime(n))^2, since the factor 10
cancels and the floor of a positive real is below 10 precisely when the real is. The
statement below is that inequality written for a prime p and the next prime q instead of for
the index n: q is the smallest prime above p, so the pair (p, q) is (prime(n), prime(n+1))
for n = pi(p). The index n >= 5 of the source starts at prime(5) = 11, which is why p >= 11
is assumed, and n = 4 with p = 7 is a case the source leaves out.

Saying q is the next prime after p removes the need for the index and for the floor, and the
inequality it leaves is the one-sided form the source's a(n) < 10 encodes, not the weaker
statement that the gap is O((log p)^2).

Check that the statement is not trivially false: a sieve run here confirms q - p < log(p)^2
for every pair of consecutive primes p < q with p <= 10^6.
-/

namespace OMA.S_oeis_a200474

theorem main :
    ∀ p q : ℕ, 11 ≤ p → Nat.Prime p → Nat.Prime q → p < q →
      (∀ r : ℕ, Nat.Prime r → p < r → q ≤ r) →
      (q : ℝ) - (p : ℝ) < (Real.log (p : ℝ)) ^ 2 := by
  sorry

end OMA.S_oeis_a200474
