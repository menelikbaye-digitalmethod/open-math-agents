import Mathlib

/-!
# Integer solutions of 2x⁵ + 3y⁵ = 5z⁵

Source: https://mathoverflow.net/questions/481127
Credit: @petepp2

The equation `2x⁵ + 3y⁵ = 5z⁵` has the obvious solution `(1, 1, 1)`; by Faltings it has finitely
many primitive solutions. What are all primitive integer solutions with `xyz ≠ 0`? This is the
equation `ax⁵ + by⁵ = cz⁵` with the smallest `a + b + c` for which the problem appears open.

We state the expected answer: the only such solutions are `±(1, 1, 1)`. (A computer search over
`|x|, |y| ≤ 60` finds no others.)
-/

namespace OMA.S_mo_481127

/-- MathOverflow 481127: the nontrivial primitive solutions are exactly `±(1, 1, 1)`. -/
theorem main : ∀ x y z : ℤ, Int.gcd (Int.gcd x y) z = 1 → x * y * z ≠ 0 →
    2 * x ^ 5 + 3 * y ^ 5 = 5 * z ^ 5 → (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = -1 ∧ y = -1 ∧ z = -1) := by
  sorry

end OMA.S_mo_481127
