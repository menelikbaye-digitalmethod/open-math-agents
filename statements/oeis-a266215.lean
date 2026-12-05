import Mathlib

/-!
# A266215: Positive integers x such that x^3 - 1 = y^4 + z^2 for some positive integers y and z.

Source: https://oeis.org/A266215
Credit: @chmillera-hub

The entry records that the conjecture in A266212 implies that this sequence has infinitely many
terms. The statement below is that infinitude.

The equation is written as `x ^ 3 = y ^ 4 + z ^ 2 + 1` to avoid natural number subtraction.
The first terms are `3` (since `27 = 1 ^ 4 + 5 ^ 2 + 1`) and `13`
(since `2197 = 6 ^ 4 + 30 ^ 2 + 1`).
-/

namespace OMA.S_oeis_a266215

/-- There are infinitely many positive integers `x` such that `x ^ 3 - 1 = y ^ 4 + z ^ 2` for
some positive integers `y` and `z`. -/
theorem main : {x : ℕ | 0 < x ∧ ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
    x ^ 3 = y ^ 4 + z ^ 2 + 1}.Infinite := by
  sorry

end OMA.S_oeis_a266215
