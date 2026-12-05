import Mathlib

/-!
# OEIS A288760: rationals reachable in n arithmetic steps from 1

Source: https://oeis.org/A288760
Credit: Sudharsan Rajendiran

A288760(n) is the number of distinct nonnegative rational numbers that can be obtained in `n` steps
by applying addition, subtraction, multiplication and division to any two potentially identical
numbers from the complete set of numbers created in `n - 1` steps, starting with the set `{1}`
(so `S(1) = {0, 1, 2}`, `S(2) = {0, 1/2, 1, 2, 3, 4}`, as in the OEIS examples). The OEIS page
states the conjectured value `a(6) = 451572162` (needing independent verification). We state
`a(6) = 451572162`.

Conventions: `S 0 = {1}` and `S (n+1)` is the set of all nonnegative values `x + y`, `x - y`,
`x * y`, `x / y` for `x, y ∈ S n`. Division by zero is excluded in the OEIS definition; in Lean
`x / 0 = 0`, and `0 = x - x` is always obtained anyway, so this does not change the set.
-/

namespace OMA.S_oeis_a288760

/-- The set of numbers created in `n` steps, starting from `{1}`. -/
def S : ℕ → Finset ℚ
  | 0 => {1}
  | n + 1 =>
    ((S n ×ˢ S n).biUnion fun p => {p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2}).filter
      (fun q => 0 ≤ q)

/-- A288760(n): the number of elements of `S n`. -/
def a (n : ℕ) : ℕ := (S n).card

theorem main : a 6 = 451572162 := by
  sorry

end OMA.S_oeis_a288760
