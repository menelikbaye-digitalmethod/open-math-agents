import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Field.Rat

/-!
# Formula for Schinzel circle with minimum radius

Source: https://mathoverflow.net/questions/281382.
Credit: @yhay81

The question asks for a formula, or at least a procedure, giving for each `n` a circle of minimum
radius with exactly `n` integer points on it, and quotes a brute-force table of the first values:

| center | square of radius | number of points on the circle |
|---|---|---|
| `(1/2, 1/2)` | `1/2` | 4 |
| `(1/6, 1/6)` | `625/18` | 5 |
| `(1/2, 0)` | `25/4` | 6 |
| `(9/22, 5/22)` | `138125/242` | 7 |
| `(1/2, 1/2)` | `5/2` | 8 |
| `(1/6, 1/6)` | `4225/18` | 9 |
| `(1/2, 0)` | `625/4` | 10 |

Stated here: the third column of that table, i.e. each listed circle has exactly the listed number
of points `(x, y)` with `x, y` integers on it.

Not stated here: that these radii are the minimum ones for each `n` (the brute-force part of the
table), and the asked formula or procedure for general `n`.
-/

namespace OMA.S_mo_281382

/-- The integer points on the circle with center `c` and square of radius `r2`. -/
def pts (c : ℚ × ℚ) (r2 : ℚ) : Set (ℤ × ℤ) :=
  {p | ((p.1 : ℚ) - c.1) ^ 2 + ((p.2 : ℚ) - c.2) ^ 2 = r2}

/-- Each row of the table: the circle has exactly the listed number of integer points. -/
theorem main :
    (pts (1/2, 1/2) (1/2)).ncard = 4 ∧
    (pts (1/6, 1/6) (625/18)).ncard = 5 ∧
    (pts (1/2, 0) (25/4)).ncard = 6 ∧
    (pts (9/22, 5/22) (138125/242)).ncard = 7 ∧
    (pts (1/2, 1/2) (5/2)).ncard = 8 ∧
    (pts (1/6, 1/6) (4225/18)).ncard = 9 ∧
    (pts (1/2, 0) (625/4)).ncard = 10 := by
  sorry

end OMA.S_mo_281382
