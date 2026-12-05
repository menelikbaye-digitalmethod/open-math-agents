import Mathlib

/-!
# A301579: Least nonnegative integer k such that n^2 - 3*2^k can be written as x^2 + 2*y^2 with x and y integers, or -1 if no such k exists.

Source: https://oeis.org/A301579
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A301579 (Zhi-Wei Sun, Mar 23 2018): The Square
Conjecture in A301471 implies that a(n) >= 0 for all n > 1.

Conventions:
* The sequence has offset 1 (data -1, 0, 0, 2, 0, 0, 1, 4, 1, 0, 0, 2, ...).
* a(n) >= 0 says that a nonnegative integer k exists such that n^2 - 3*2^k = x^2 + 2*y^2 for some
  integers x and y; the equation is stated in `ℤ`.
-/

namespace OMA.S_oeis_a301579

/-- The conjecture recorded in A301579. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ (k : ℕ) (x y : ℤ), (n : ℤ) ^ 2 - 3 * 2 ^ k = x ^ 2 + 2 * y ^ 2 := by
  sorry

end OMA.S_oeis_a301579
