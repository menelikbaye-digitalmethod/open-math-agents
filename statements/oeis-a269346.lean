import Mathlib

/-!
# A269346: Perfect cubes that are not the difference of two primes

Source: https://oeis.org/A269346
Credit: @eltociear

The source states, in its COMMENTS section:

  It is still an open conjecture that every even number is the difference of 2 primes. On the
  other hand, a computer test shows that all even cubes <= 10^21 can be written as the
  difference of 2 primes.

The statement below is that open conjecture, and not the assertion about cubes alone: every
positive even number 2*n is the difference of two primes. It is written as p = q + 2*n with p
and q primes, which says exactly that the difference p - q is 2*n and is positive, so p > q and
both primes are odd for n >= 1. Since 2*n > 0, the two primes are distinct here; the source
says difference of 2 primes, and the case of a number subtracted from itself is not one of the
positive even numbers.

Check that the statement is not trivially false: a sieve run here confirms it for every n with
1 <= n <= 3000 (2 = 5 - 3, 4 = 7 - 3, 6 = 11 - 5, 8 = 11 - 3, 10 = 13 - 3, ...), and the
source's own remark that all even cubes up to 10^21 are such differences is a further partial
check of the same assertion.
-/

namespace OMA.S_oeis_a269346

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p = q + 2 * n := by
  sorry

end OMA.S_oeis_a269346
