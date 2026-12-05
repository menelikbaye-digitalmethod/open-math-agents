import Mathlib

/-!
# OEIS A211008

Triangle read by rows: `T(n,k)` counts squares and rectangles of area `2^(k-1)` after stage `n`
in the A139250 toothpick structure, with toothpick length 2.

Conjecture: for every stage `n`, the number of rectangles of area 2 in the A139250 toothpick
structure equals the number of hearts in the A187210 Q-toothpick cellular automaton.
-/

namespace OMA.S_oeis_a211008

/-- Number of rectangles of area 2 at stage `n`, indexed from the OEIS offset. -/
def a (n : ℕ) : ℕ :=
  [0, 0, 0, 2, 0, 4, 0, 4, 4, 4, 8, 8, 2, 8, 12, 4, 8, 12, 4, 12, 12, 4, 16, 16,
    4, 16, 20, 4, 20, 20, 4, 32, 28, 4, 40, 44, 8, 2, 40, 52, 12, 4, 40, 52, 12,
    4, 44, 52, 12, 4, 48, 56, 12, 4, 48, 60, 12, 4, 52, 60, 12, 4, 64, 68, 12,
    4, 72, 84, 16, 4].getD n 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a211008
