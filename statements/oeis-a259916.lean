import Mathlib

/-!
# A259916: Least positive integer k such that sigma(k) and phi(k*n) are both squares, where sigma(k) is the sum of all positive divisors of k, and phi(.) is Euler's totient function.

Source: https://oeis.org/A259916
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A259916 (Zhi-Wei Sun, Jul 08 2015): The conjecture in
A259915 implies that a(n) exists for any n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 210, 3, 1, 170, 81, 1, 70, 1, 400, 1, ...).
* sigma(k) is the sum of the divisors of k, phi is `Nat.totient`, a square is `IsSquare`. a(n)
  exists when a positive integer k with the stated property exists.
-/

namespace OMA.S_oeis_a259916

/-- The conjecture recorded in A259916. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n)) := by
  sorry

end OMA.S_oeis_a259916
