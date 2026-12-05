import Mathlib

/-!
# A256119: Least number p that is zero or an odd prime, such that n - p is a generalized pentagonal number.

Source: https://oeis.org/A256119
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A256119 (Zhi-Wei Sun, Mar 15 2015): By the conjecture
in A256071, a(n) always exists.

Conventions:
* The sequence has offset 0 (data 0, 0, 0, 3, 3, 0, 5, 0, 3, 7, 3, 11, ...).
* a(n) exists when there is a number p that is zero or an odd prime such that n - p is a
  generalized pentagonal number k*(3k-1)/2 with k an integer; the latter is written without
  subtraction and division in `ℤ` as 2*n = 2*p + k*(3k-1). The statement is for all n >= 0 (the
  offset).
-/

namespace OMA.S_oeis_a256119

/-- The conjecture recorded in A256119. -/
theorem main : ∀ n : ℕ, ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  sorry

end OMA.S_oeis_a256119
