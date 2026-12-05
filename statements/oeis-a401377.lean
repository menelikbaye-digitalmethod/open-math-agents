import Mathlib

/-!
# Prime factors of divisor sums for consecutive-prime squares

Source: https://oeis.org/A401377
Conjecture: Antti Karttunen

The largest divisor of the divisor sum coprime to n has exactly
the prime factors of that sum which do not divide n.
-/

namespace OMA.S_oeis_a401377

open Function
open scoped Classical

def coprimePrimeCount (n : ℕ) : ℕ :=
  (((n.divisors.sum id).primeFactors).filter fun p => ¬ p ∣ n).card

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    2 ≤ coprimePrimeCount ((p * q) ^ 2) := by
  sorry

end OMA.S_oeis_a401377
