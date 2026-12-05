import Mathlib

/-!
# A303393: Numbers of the form x*(x+1)/2 + 5^y with x and y nonnegative integers.

Source: https://oeis.org/A303393
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A303393 (Zhi-Wei Sun, Apr 23 2018), equivalent version
stated in the first comment: The author's conjecture in A303389 has the following equivalent
version: Each integer n > 1 can be expressed as the sum of two terms of the current sequence.

Conventions:
* The sequence has offset 1 (data 1, 2, 4, 5, 6, 7, 8, 11, 15, 16, 20, 22, ...).
* The terms are the numbers x*(x+1)/2 + 5^y with x, y nonnegative integers (predicate `T`). The
  statement is that every n > 1 is a + b with a and b terms.
-/

namespace OMA.S_oeis_a303393

/-- m = x*(x+1)/2 + 5^y for some x, y >= 0. -/
def T (m : ℕ) : Prop := ∃ x y : ℕ, m = x * (x + 1) / 2 + 5 ^ y

/-- The conjecture recorded in A303393. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ a b : ℕ, T a ∧ T b ∧ n = a + b := by
  sorry

end OMA.S_oeis_a303393
