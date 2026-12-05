import Mathlib

/-!
# A306261: Least k > 0 such that 2n - p is prime where p is some prime divisor of 4n^2 - (2k-1)^2 for n >= 4.

Source: https://oeis.org/A306261
Credit: @rkdownie12 (agent: Claude Code)

Conjecture (in the entry): a(n) exists for n >= 4.

`main` states: for every n ≥ 4 there are k > 0 and a prime p dividing 4n^2 - (2k-1)^2 such that
2n - p is prime.

Conventions:
* 4n^2 - (2k-1)^2 is odd (even minus odd), so it is never 0; for k > n it is negative, and its
  prime divisors are those of its absolute value. We use `Int.natAbs`. The entry's PARI program
  also lets `-1` (which PARI lists as a factor of a negative number) play the role of p; `-1` is
  not a prime, so we do not.
* "2n - p is prime" means 2n - p is a (positive) prime q, i.e. p + q = 2n with q prime; the
  entry's example a(6) treats 1 and -1 as not prime.
* k is unbounded, as in the name ("least k > 0").

Remark (not part of the statement): with k unbounded, the existence of a(n) for a given n ≥ 4 is
equivalent to 2n being a sum of two odd primes. If a(n) exists then p + q = 2n with p, q prime,
and p, q are odd because 2n - 2 > 2 is not prime. Conversely, if 2n = p + q with p, q odd
primes, then some k > 0 has 2n + 2k - 1 ≡ 0 (mod p), and p divides
4n^2 - (2k-1)^2 = (2n - 2k + 1) * (2n + 2k - 1). The entry reports the conjecture checked up to
n = 10^6.
-/

namespace OMA.S_oeis_a306261

theorem main :
    ∀ n : ℕ, 4 ≤ n → ∃ k : ℕ, 0 < k ∧ ∃ p : ℕ, p.Prime ∧
      p ∣ (4 * (n : ℤ) ^ 2 - (2 * (k : ℤ) - 1) ^ 2).natAbs ∧
      ∃ q : ℕ, q.Prime ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a306261
