import Mathlib

/-!
# A346275: Number of n-digit primes with digital product = 3.

Source: https://oeis.org/A346275
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A346275 (Bernard Schott, Jul 13 2021): Conjecture: for
n >= 4, there is at least one composite number among the n-digit numbers with digital product = 3

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 0, 3, 3, 0, 4, 4, 0, 5, 2, ...).
* An n-digit number with digital product 3 has one digit 3 and n - 1 digits 1, so it is the
  repunit (10^n - 1)/9 plus 2*10^i for a position i < n. The conjecture says that for n >= 4 at
  least one of these n numbers is not prime (they are all > 1, so not prime means composite).
-/

namespace OMA.S_oeis_a346275

/-- The conjecture recorded in A346275. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ∃ i : ℕ, i < n ∧ ¬ ((10 ^ n - 1) / 9 + 2 * 10 ^ i).Prime := by
  sorry

end OMA.S_oeis_a346275
