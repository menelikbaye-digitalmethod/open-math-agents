import Mathlib

/-!
# A230546: Least positive integer k <= n such that 2*k^2-1 is a prime and n - k is a square, or 0 if such an integer k does not exist.

Source: https://oeis.org/A230546
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A230546 (Zhi-Wei Sun, Oct 23 2013): By the conjecture
in A230494, we should have a(n) > 0 for all n > 1.

Conventions:
* The sequence has offset 1 (data 0, 2, 2, 3, 4, 2, 3, 4, 8, 6, 2, 3, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* `n - k is a square` is `IsSquare (n - k)` with k <= n (0 is a square); 2*k^2 - 1 is an exact
  subtraction for k >= 1.
-/

namespace OMA.S_oeis_a230546

/-- The conjecture recorded in A230546. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ (2 * k ^ 2 - 1).Prime ∧ IsSquare (n - k) := by
  sorry

end OMA.S_oeis_a230546
