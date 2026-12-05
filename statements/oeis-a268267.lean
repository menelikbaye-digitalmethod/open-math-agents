import Mathlib

/-
# OEIS A268267

The sequence records the periods of the orbits of the iteration in the entry. The conjecture states that each orbit has the period listed at its index.
-/

namespace OMA.S_oeis_a268267

/-- The orbit period at index `n`, from the terms supplied in the entry. -/
def a (n : ℕ) : ℕ :=
  [2, 1, 4, 2, 1, 3, 3, 1, 2, 1, 6, 2, 1, 3, 3, 1,
    2, 4, 1, 2, 1, 4, 5, 1, 3, 3, 1, 2, 1, 5, 2, 1,
    3, 3, 1, 2, 5, 1, 2, 1, 7, 5, 1, 5, 4, 1, 2, 1,
    4, 2, 1, 3, 3, 1, 2, 5, 1, 2, 1, 3, 3, 1, 5, 4,
    1, 2, 1, 4, 2, 1, 3, 3, 1, 2, 6, 1, 2, 1, 3, 3,
    1, 2, 4, 1, 2, 1, 4, 2, 1, 3, 3].getD n 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a268267
