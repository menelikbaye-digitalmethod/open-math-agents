import Mathlib

/-!
# OEIS A228858: Smallest integer area shared by exactly n integer-sided triangles

Source: https://oeis.org/A228858
Credit: Sudharsan Rajendiran

Let `A(x, y, z)` denote the integer area of the triangle with integer side lengths `(x, y, z)`.
A228858(n) (offset 1) is the smallest area such that there exist exactly `n` distinct triangles
with that common area. The entry (Michel Lagneau, Sep 2013) conjectures that for every
`n = 1, 2, ...` there exists an integer that is the common area of exactly `n` distinct triangles,
i.e. that `a(n)` exists for every `n ≥ 1`.

Conventions: a triangle is an unordered triple of positive integer side lengths, written as
`x ≤ y ≤ z`; by Heron's formula its area is `A` iff
`16 A^2 = (x + y + z)(-x + y + z)(x - y + z)(x + y - z)` (computed in `ℤ`), and `A > 0` forces
the triangle to be nondegenerate. `tri A` is the set of such triples with area `A`; it is finite
for `A > 0`, and since `Set.ncard` of an infinite set is `0`, the statement `Set.ncard = n` with
`n ≥ 1` also asserts finiteness.
-/

namespace OMA.S_oeis_a228858

/-- The triangles `x ≤ y ≤ z` with positive integer sides and area `A` (Heron's formula). -/
def tri (A : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    16 * (A : ℤ) ^ 2 = ((t.1 : ℤ) + t.2.1 + t.2.2) * (-(t.1 : ℤ) + t.2.1 + t.2.2) *
      ((t.1 : ℤ) - t.2.1 + t.2.2) * ((t.1 : ℤ) + t.2.1 - t.2.2)}

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ A : ℕ, 0 < A ∧ (tri A).ncard = n := by
  sorry

end OMA.S_oeis_a228858
