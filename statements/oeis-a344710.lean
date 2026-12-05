import Mathlib

/-!
# OEIS A344710: smallest doubled area of a non-obtuse lattice triangle with all sides at least sqrt(n)

Source: https://oeis.org/A344710
Credit: Sudharsan Rajendiran

A344710(n)/2 is the smallest possible area of a non-obtuse triangle with vertices in `ℤ^2` and no side
shorter than `sqrt(n)` (`n ≥ 1`). The entry gives the conjectured inequality `a(n) > sqrt(3/4) * n`;
we state it for all `n ≥ 1`.

Conventions: a triangle is a triple of points `A, B, C` of `ℤ × ℤ` with nonzero determinant
`det(B - A, C - A)`, so twice its area is `|det(B - A, C - A)|`. Non-obtuse means every angle is at
most a right angle, i.e. the dot product of the two edge vectors at each vertex is nonnegative. No side
shorter than `sqrt(n)` means every squared side length is at least `n`. `a n` is the least such doubled
area (`sInf` over `ℕ`; the set is nonempty for every `n`).
-/

namespace OMA.S_oeis_a344710

/-- Dot product of two integer vectors. -/
def dot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

/-- Twice the signed area of the triangle `A B C`. -/
def det2 (A B C : ℤ × ℤ) : ℤ := (B.1 - A.1) * (C.2 - A.2) - (B.2 - A.2) * (C.1 - A.1)

/-- `A B C` is a non-degenerate non-obtuse lattice triangle with all sides of length at least
`sqrt n`. -/
def Valid (n : ℕ) (A B C : ℤ × ℤ) : Prop :=
  det2 A B C ≠ 0 ∧
    0 ≤ dot (B - A) (C - A) ∧ 0 ≤ dot (A - B) (C - B) ∧ 0 ≤ dot (A - C) (B - C) ∧
    (n : ℤ) ≤ dot (B - A) (B - A) ∧ (n : ℤ) ≤ dot (C - B) (C - B) ∧ (n : ℤ) ≤ dot (A - C) (A - C)

/-- A344710(n): the least doubled area of a valid triangle. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ A B C : ℤ × ℤ, Valid n A B C ∧ (d : ℤ) = |det2 A B C|}

theorem main : ∀ n : ℕ, 1 ≤ n → Real.sqrt (3 / 4) * n < (a n : ℝ) := by
  sorry

end OMA.S_oeis_a344710
