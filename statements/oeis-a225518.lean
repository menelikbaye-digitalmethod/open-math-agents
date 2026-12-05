import Mathlib

/-!
# A225518: writing odd numbers as p + 8q with p, q prime

Source: https://oeis.org/A225518
Credit: @synrize

The entry A225518 counts the number of ways to express 2n+1 as p + 8q with p
and q primes.  It is related to the conjecture recorded in the entry A223174
(Smallest prime p such that 2n+1 = p + 8q for some odd prime q, or 0 if no such
prime exists):

  Conjecture: except m = 25 and 49, all odd numbers > 17 are of the form
  m = p + 8*q where p and q are prime numbers.

This is the statement formalised here.

Reading of the source (conventions made explicit):
* m ranges over the odd integers greater than 17, as the comment says.  In the
  notation of the entry, m = 2n+1.
* p and q are prime numbers in the natural numbers; both are allowed to be 2.
  For odd m, p is automatically an odd prime, because 8*q is even.
* The exceptions m = 25 and m = 49 are genuine exceptions: neither is of the
  form p + 8q with p and q prime.

The data of A225518 and A223174 was checked by direct computation: among the
odd numbers m with 17 < m <= 200000 the only ones that are not of the form
p + 8q with p and q prime are m = 25 and m = 49.
-/

namespace OMA.S_oeis_a225518

/-- A225518 / A223174, conjecture: except for 25 and 49, every odd number
greater than 17 is the sum of a prime and eight times a prime. -/
theorem main :
    ∀ m : ℕ, 17 < m → Odd m → m ≠ 25 → m ≠ 49 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 8 * q := by
  sorry

end OMA.S_oeis_a225518
