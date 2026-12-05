import Mathlib

/-!
# A087713: Greatest prime factor of the product of the neighbors of the n-th prime.

Source: https://oeis.org/A087713
Credit: @jsnider3

Conjecture: The record values are A120628 \ {2}. — Jason Yuen, Jan 19 2025.

Conventions:
* A087713 has offset 1. We index its terms by the prime p itself, in increasing order.
* The neighbors are the integers p−1 and p+1. A strict record exceeds every earlier term, including the vacuous first record.
* A120628 has offset 1 and consists of primes q for which 2q−1 or 2q+1 is prime.
-/

namespace OMA.S_oeis_a087713

def termAtPrime (p : ℕ) : ℕ :=
  ((p - 1) * (p + 1)).primeFactors.sup id

theorem main : ∀ q : ℕ,
    (∃ p : ℕ, p.Prime ∧ termAtPrime p = q ∧
      ∀ r < p, r.Prime → termAtPrime r < q) ↔
    q ≠ 2 ∧ q.Prime ∧ ((2 * q - 1).Prime ∨ (2 * q + 1).Prime) := by
  sorry

end OMA.S_oeis_a087713
