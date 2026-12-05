import Mathlib

/-!
# A346149: a(n) is the least integer k > 1 such that n^k + n + 1 is prime, or 0 if there is no such k.

Source: https://oeis.org/A346149
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A346149 (J. M. Bergot and Robert Israel, Jul 07 2021):
a(n) = 0 if n == 1 (mod 3) and n > 1. Conjecture: a(n) > 0 otherwise.

Conventions:
* The sequence has offset 1 (data 2, 2, 2, 0, 2, 2, 0, 2, 3, 0, 4, 2, ...).
* a(n) > 0 says that an integer k > 1 with n^k + n + 1 prime exists. `Otherwise` means: for n = 1
  and for all n >= 1 not congruent to 1 modulo 3.
-/

namespace OMA.S_oeis_a346149

/-- The conjecture recorded in A346149. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (n = 1 ∨ n % 3 ≠ 1) → ∃ k : ℕ, 1 < k ∧ (n ^ k + n + 1).Prime := by
  sorry

end OMA.S_oeis_a346149
