import Mathlib

/-!
# OEIS A253809: pairs (x, y) of Markoff triples (x, y, z) with x ≤ y ≤ z, z in A002559

Source: https://oeis.org/A253809
Credit: Sudharsan Rajendiran

A253809 lists, for each Markoff number `z` (A002559), the pair `(x, y)` such that `(x, y, z)` is a
Markoff triple of positive integers, `x^2 + y^2 + z^2 = 3xyz`, with `x ≤ y ≤ z`. The entry recalls
Frobenius' conjecture (1913, the Markoff uniqueness conjecture): the maximal member `z` of such a
triple determines `x` and `y` uniquely. If true, every row of the array has length 2.

We state the uniqueness conjecture: any two Markoff triples `(x, y, z)` and `(x', y', z)` of
positive integers with `x ≤ y ≤ z` and `x' ≤ y' ≤ z` satisfy `x = x'` and `y = y'`.

Conventions: the Markoff equation is taken over `ℕ` as `x^2 + y^2 + z^2 = 3 * x * y * z`.
-/

namespace OMA.S_oeis_a253809

/-- `(x, y, z)` is a Markoff triple of positive integers written with `x ≤ y ≤ z`. -/
def IsOrderedMarkoff (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

theorem main :
    ∀ x y x' y' z : ℕ, IsOrderedMarkoff x y z → IsOrderedMarkoff x' y' z → x = x' ∧ y = y' := by
  sorry

end OMA.S_oeis_a253809
