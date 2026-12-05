import Mathlib

/-!
# A303434: Numbers of the form x*(3*x-1)/2 + 3^y with x and y nonnegative integers.

Source: https://oeis.org/A303434
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A303434 (Zhi-Wei Sun, Apr 23 2018), equivalent version
stated in the first comment: The author's conjecture in A303401 has the following equivalent
version: Each integer n > 1 can be written as the sum of two terms of the current sequence.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 4, 6, 8, 9, 10, 13, 14, 15, 21, ...).
* The terms are the numbers x*(3x-1)/2 + 3^y with x, y nonnegative integers (predicate `T`; 3x - 1
  is truncated only for x = 0, where the product is 0 anyway). The statement is that every n > 1
  is a + b with a and b terms.
-/

namespace OMA.S_oeis_a303434

/-- m = x*(3x-1)/2 + 3^y for some x, y >= 0. -/
def T (m : ℕ) : Prop := ∃ x y : ℕ, m = x * (3 * x - 1) / 2 + 3 ^ y

/-- The conjecture recorded in A303434. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b := by
  sorry

end OMA.S_oeis_a303434
