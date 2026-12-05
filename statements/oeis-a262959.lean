import Mathlib

/-!
# A262959: Positive integers that cannot be written as the sum of a fourth power, a square and a positive triangular number.

Source: https://oeis.org/A262959
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262959 (Zhi-Wei Sun, Oct 05 2015), part (i): (i) Each
term is congruent to one of 3, 4, 5, 9 modulo 10.

Conventions:
* The sequence has offset 1 (data 9, 34, 63, 89, 99, 139, 164, 174, 193, 204, 245, 314, ...).
* A positive integer n is a term when it is not x^4 + y^2 + z*(z+1)/2 with x, y natural numbers
  and z a positive integer (the division is exact).
-/

namespace OMA.S_oeis_a262959

/-- The conjecture recorded in A262959. -/
theorem main : ∀ n : ℕ, 0 < n → (¬ ∃ x y z : ℕ, 0 < z ∧ n = x ^ 4 + y ^ 2 + z * (z + 1) / 2) →
    (n % 10 = 3 ∨ n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 9) := by
  sorry

end OMA.S_oeis_a262959
