import Mathlib

/-!
# A213883: Least number k such that (10^k-j)*10^n-1 is prime for some single-digit j or 0 if no such prime with 1<=k, 0<=j<=9 exists.

Source: https://oeis.org/A213883
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A213883 (Pierre CAMI, Jun 26 2012): Conjecture: there
is always at least one (k,j) solution for each n.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 2, ...).
* A solution for n is a pair (k, j) with k >= 1 and j a single digit (0 <= j <= 9) such that (10^k
  - j)*10^n - 1 is prime; the subtractions are exact. The statement is for all n >= 1 (the
  offset).
-/

namespace OMA.S_oeis_a213883

/-- The conjecture recorded in A213883. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k j : ℕ, 1 ≤ k ∧ j ≤ 9 ∧ ((10 ^ k - j) * 10 ^ n - 1).Prime := by
  sorry

end OMA.S_oeis_a213883
