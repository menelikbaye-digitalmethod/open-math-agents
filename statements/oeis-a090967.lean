import Mathlib

/-!
# A090967: Even sums of the two prime factors of a semiprime

Source: https://oeis.org/A090967
Credit: @eltociear

A090967 keeps, from the sums of the two prime factors of the semiprimes m = p*q, the even
ones. Its FORMULA line gives a(n) = A003415(A046315(n-1)), the arithmetic derivative of a
semiprime, which is p + q exactly when m = p*q, and its EXAMPLE reads 35 = 5*7 with sum
5 + 7 = 12; the DATA line begins 4, 6, 8, 10, 10, 14, 12, ..., so every even number from 4 on
appears as such a sum at least once in the computed range.

The source states, in its COMMENTS section:

  Goldbach's Conjecture states that this sequence will include all even integers greater than
  or equal to 4.

The statement below is that conjecture, written over the two primes themselves: every even
number 2*n with n >= 2 is p + q for primes p and q. The case 2*n = 4 is included and comes
from 4 = 2 + 2, a semiprime whose two factors coincide; this is the first value of the DATA
line, so allowing p = q follows the source rather than adding a case to it. The source speaks
about this sequence, i.e. about sums of two prime factors of semiprimes, and a sum p + q of
two primes is always the even entry attached to the semiprime p*q, so the two formulations
assert the same thing.

Check that the statement is not trivially false: a sieve run here confirms it for every even
number from 4 to 20000.
-/

namespace OMA.S_oeis_a090967

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a090967
