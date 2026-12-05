import Mathlib

/-!
# OEIS A338263: 2w^2 + x^2 + y^2 + z^2 with w(3x+7y+10z) a square

Source: https://oeis.org/A338263
Credit: Sudharsan Rajendiran

A338263(n) counts the ways to write `8n+7` as `2w^2 + x^2 + y^2 + z^2` with `w, x, y, z` nonnegative
integers such that `w(3x+7y+10z)` is a square and also one of `w, x, y, z` is a square.
Zhi-Wei Sun's conjectures from the entry:

Conjecture 1: each nonnegative integer can be written as `2w^2 + x^2 + y^2 + z^2` with
`w, x, y, z` nonnegative integers such that `w(3x+7y+10z)` is a square and one of `w, x, y, z` is
also a square. (The entry notes this is equivalent to `a(n) > 0` for all `n`.)

Conjecture 2: if `(a, b)` is among the ordered pairs `(1,2), (1,3), (2,4), (2,5), (2,8), (2,24),
(6,8), (6,32), (9,12), (18,24)`, then each `n = 0, 1, ...` can be written as
`2w^2 + x^2 + y^2 + z^2` with `w, x, y, z` nonnegative integers such that `w(ax+by)` is a square.

Conventions: we state both conjectures in their explicit representation form (not via the
counting function, whose listed data appear to have been computed without the condition that one
of `w, x, y, z` is a square). Squares are `IsSquare` on `ℕ` (so `0` is a square). Both conjectures
were checked numerically for all integers below 1500.
-/

namespace OMA.S_oeis_a338263

/-- The pairs `(a, b)` of Conjecture 2. -/
def pairs : Finset (ℕ × ℕ) :=
  {(1, 2), (1, 3), (2, 4), (2, 5), (2, 8), (2, 24), (6, 8), (6, 32), (9, 12), (18, 24)}

theorem main :
    (∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (3 * x + 7 * y + 10 * z)) ∧
      (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)) ∧
    (∀ ab ∈ pairs, ∀ m : ℕ, ∃ w x y z : ℕ, m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
      IsSquare (w * (ab.1 * x + ab.2 * y))) := by
  sorry

end OMA.S_oeis_a338263
