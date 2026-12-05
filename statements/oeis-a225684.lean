import Mathlib

/-!
# A225684: Nonpalindromic numbers n with property that the sum of the reversed divisors of n is equal to n+1.

Source: https://oeis.org/A225684
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A225684 (N. J. A. Sloane, May 19 2013), second comment:
Call a number quasi-perfect or slightly excessive if sigma(n) = 2n+1 (cf. A000203). It is
conjectured that no quasi-perfect number exists.

Conventions:
* The sequence has offset 1 (data 965, 8150, 12966911, 625261742, ...).
* sigma(n) is the sum of the divisors of n, `∑ d ∈ n.divisors, d`; the conjecture says that
  sigma(n) = 2n + 1 has no solution (n = 0 has sigma(0) = 0 in Mathlib and is not a solution
  either).
-/

namespace OMA.S_oeis_a225684

/-- The conjecture recorded in A225684. -/
theorem main : ∀ n : ℕ, ∑ d ∈ n.divisors, d ≠ 2 * n + 1 := by
  sorry

end OMA.S_oeis_a225684
