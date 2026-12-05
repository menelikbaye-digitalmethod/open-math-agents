import Mathlib

/-!
# A219254: writing odd numbers as p + 4q with p, q prime

Source: https://oeis.org/A219254
Credit: @synrize

The entry A219254 counts the number of ways to express 2n+1 as p + 4q with p
and q primes.  It is related to the conjecture recorded in the entry A219252
(Smallest prime q such that 2n+1 = p + 4q for some odd prime p, otherwise 0 if
no such q exists):

  Conjecture: except m = 77, all odd numbers > 9 are of the form m = p + 4*q
  where p and q are prime numbers.

This is the statement formalised here.

Reading of the source (conventions made explicit):
* m ranges over the odd integers greater than 9, as the comment says.  In the
  notation of the entry, m = 2n+1.
* p and q are prime numbers in the natural numbers; both are allowed to be 2.
  For odd m, p is automatically an odd prime, because 4*q is even, so the
  wording odd prime p of A219252 and the wording prime p agree here.
* The exception m = 77 is a genuine exception: 77 is not of the form p + 4q
  with p and q prime.

The data of A219254 and A219252 was checked by direct computation: among the
odd numbers m with 9 < m <= 200000 the only one that is not of the form p + 4q
with p and q prime is m = 77.
-/

namespace OMA.S_oeis_a219254

/-- A219254 / A219252, conjecture: except for 77, every odd number greater than
9 is the sum of a prime and four times a prime. -/
theorem main :
    ∀ m : ℕ, 9 < m → Odd m → m ≠ 77 →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ m = p + 4 * q := by
  sorry

end OMA.S_oeis_a219254
