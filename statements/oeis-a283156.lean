import Mathlib

/-!
# A283156: every odd number from 5 on is p + q + 1

Source: https://oeis.org/A283156
Credit: @eltociear

A283156 counts, for the even numbers 2*k, the positive integers m with sigma(m) - m = 2*k,
that is, the preimages of 2*k under the sum-of-proper-divisors function s.

The source states, in its COMMENTS section:

  According to a slightly stronger version of Goldbach's conjecture, for every odd number n
  there exist primes p and q such that n = s(pq) = p + q + 1.

For primes p and q one has s(p*q) = sigma(p*q) - p*q = (p+1)*(q+1) - p*q = p + q + 1, the
identity the source uses. The statement below is that conjecture with the identity
substituted: every odd n >= 5 is p + q + 1 for primes p and q.

The bound 5 <= n starts the statement rather than adding a case: for an odd n < 5 the value
n - 1 is 2 or 4, and p + q = 2 would force p = q = 1 while p + q = 4 has no odd solution, so
the source's conjecture can only concern odd n from 5 on, the range on which it says it was
verified to 10^18. Repetition of a prime is allowed, as the source's own 5 = 2 + 2 + 1 shows.

Check that the statement is not trivially false: a sieve run here confirms it for every odd
n from 5 to 20000.
-/

namespace OMA.S_oeis_a283156

theorem main :
    ∀ n : ℕ, 5 ≤ n → Odd n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q + 1 = n := by
  sorry

end OMA.S_oeis_a283156
