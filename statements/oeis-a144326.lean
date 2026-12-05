import Mathlib

/-!
# A144326: A Mersenne exponent with polygonal ranks 4 and 19

Source: https://oeis.org/A144326
Credit: @moriwaka

The conjecture concerns 191, 1217, 1559 and 1901. Its last sentence gives
an existence test for their exclusion from A144326. We formalize the positive
outcome of that test, since the entry gives no separate exact membership rule.

We follow the convention of https://oeis.org/A144325 and apply the two ranks
to the exponent minus one. Indeed, the listed values minus one are fourth
polygonal numbers with 33, 204, 261 and 318 sides, and nineteenth polygonal
numbers with 3, 9, 11 and 13 sides, respectively. Additional ranks are allowed:
some of the four listed values minus one have ranks besides 4 and 19.
-/

namespace OMA.S_oeis_a144326

/-- The number of rank `rank` in the polygonal sequence with `sides` sides,
used for `3 ≤ sides`. See https://oeis.org/A000217. -/
def polygonalNumber (sides rank : ℕ) : ℕ :=
  rank + (sides - 2) * rank.choose 2

/-- A number is a polygonal number at both rank 4 and rank 19. -/
def HasRanksFourAndNineteen (n : ℕ) : Prop :=
  ∃ sidesFour sidesNineteen : ℕ, 3 ≤ sidesFour ∧ 3 ≤ sidesNineteen ∧
    n = polygonalNumber sidesFour 4 ∧ n = polygonalNumber sidesNineteen 19

theorem main : ∃ p : ℕ, (mersenne p).Prime ∧ HasRanksFourAndNineteen (p - 1) := by
  sorry

end OMA.S_oeis_a144326
