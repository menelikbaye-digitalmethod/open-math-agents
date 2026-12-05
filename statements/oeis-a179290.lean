import Mathlib

/-!
# OEIS A179290: Decimal expansion of length of edge of a regular icosahedron with radius of circumscribed sphere = 1.

Source: https://oeis.org/A179290

The entry lists the digits `1,0,5,1,4,6,2,2,2,4,...` of the constant `1.0514622242...`, which is
`sqrt (2 - 2 * sqrt 5 / 5)`, and relates `(10/3)` times it to a conjectured maximal-volume polyhedron.
We state that the first 30 terms of the computable digit sequence match the listed data.
-/

namespace OMA.S_oeis_a179290

/-- Newton iteration for the integer square root with explicit fuel. -/
def isqrtGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, x, g => if (g + x / g) / 2 < g then isqrtGo f x ((g + x / g) / 2) else g

/-- Integer square root. -/
def isqrt (x : ℕ) : ℕ := isqrtGo 3000 x x

/-- Digit `n` (offset 1) of the constant `sqrt (2 - 2 * sqrt 5 / 5)`. -/
def a (n : ℕ) : ℕ :=
  isqrt (2 * 10 ^ (2 * (n - 1)) - isqrt (4 * (10 ^ (2 * (n - 1))) ^ 2 / 5) - 1) % 10

theorem main : (List.range 30).map (fun n => a (n + 1)) =
    [1,0,5,1,4,6,2,2,2,4,2,3,8,2,6,7,2,1,2,0,5,1,3,3,8,1,6,9,6,9] := by
  sorry

end OMA.S_oeis_a179290
