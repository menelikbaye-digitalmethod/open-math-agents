import Mathlib

/-!
# OEIS A199085: distinct third derivatives at 1 of parenthesized power towers

Source: https://oeis.org/A199085
Credit: Sudharsan Rajendiran

A199085(n), for `n ≥ 1`, is the number of distinct values taken by the 3rd derivative at `x = 1` of
`x^x^...^x` with `n` x's and parentheses inserted in all possible ways. Alois P. Heinz conjectured
(Nov 02 2011) the g.f. `(x^6 - 2x^4 - x^2 + x - 1) x/(x^5 - 2x^4 + x^3 - x^2 + 2x - 1)`. We state it as
an identity of formal power series over `ℚ` with the denominator multiplied across, for the series
`Sum_{n ≥ 1} a(n) x^n` (offset 1, so the coefficient of `x^0` is set to `0`).

Conventions: a parenthesization of `n` x's is a binary tree with `n` leaves, i.e. with `n - 1`
internal nodes (`BinaryTree.treesOfNumNodesEq (n - 1)`); a leaf is the function `x ↦ x` and a node
with left subtree `l` and right subtree `r` is `x ↦ (l x) ^ (r x)` (real power `Real.rpow`, which
agrees with the usual power near `x = 1`, where all values are positive). The 3rd derivative is
`iteratedDeriv 3`.
-/

namespace OMA.S_oeis_a199085

/-- The real function given by a parenthesized power tower of x's. -/
noncomputable def tower : BinaryTree Unit → ℝ → ℝ
  | .nil => fun x => x
  | .node _ l r => fun x => (tower l x) ^ (tower r x)

open Classical in
/-- A199085(n): the number of distinct values of the 3rd derivative at `1` of the power towers of
`n` x's over all parenthesizations. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((BinaryTree.treesOfNumNodesEq (n - 1)).image fun t => iteratedDeriv 3 (tower t) 1).card

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        (X ^ 5 - 2 * X ^ 4 + X ^ 3 - X ^ 2 + 2 * X - 1) =
      (X ^ 6 - 2 * X ^ 4 - X ^ 2 + X - 1) * X := by
  sorry

end OMA.S_oeis_a199085
