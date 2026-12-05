import Mathlib

/-!
# OEIS A393125: unbounded orbits of the 5x+1 map

Source: https://oeis.org/A393125
Credit: Sudharsan Rajendiran

A393125(n) is the maximum of the orbit of `n` under the map `x ↦ 5x + 1` if `x` is odd, `x ↦ x/2` if
`x` is even, or `-1` if the orbit is unbounded. The entry states that it is conjectured but unproven
that `a(7) = -1`, and that further unknown entries, conjectured to be `-1`, are
`n = 7, 9, 11, 14, 18, 21..23, 25, 28, 29, 31, 35..37, 39, 41, 42, 44..47, 49, 50, ...`.
We state that the orbit is unbounded for each of these listed `n ≤ 50`.

Conventions: the orbit of `n` is `Set.range fun k => f^[k] n`; `a(n) = -1` means this set is not
bounded above.
-/

namespace OMA.S_oeis_a393125

/-- The 5x+1 map: `5x + 1` for odd `x`, `x / 2` for even `x`. -/
def f (x : ℕ) : ℕ := if x % 2 = 1 then 5 * x + 1 else x / 2

/-- The listed starting values (up to 50) conjectured to have unbounded orbits. -/
def unbounded : List ℕ :=
  [7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31, 35, 36, 37, 39, 41, 42, 44, 45, 46, 47, 49, 50]

theorem main : ∀ n ∈ unbounded, ¬ BddAbove (Set.range fun k : ℕ => f^[k] n) := by
  sorry

end OMA.S_oeis_a393125
