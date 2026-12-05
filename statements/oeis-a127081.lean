import Mathlib

/-!
# OEIS A127081: one-sided kissing numbers (Musin's conjectures in dimensions 5 and 24)

Source: https://oeis.org/A127081
Credit: Sudharsan Rajendiran

A127081(n) is the one-sided kissing number `B(n)` of `n`-dimensional Euclidean space. Following
Musin: let `H` be a closed half-space and `S` a unit sphere in `H` touching the supporting
hyperplane of `H`; `B(n)` is the maximal number of nonoverlapping unit spheres in `H` that can
touch `S`. Musin conjectured `B(5) = 32` and `B(24) = 144855`. We state both.

Conventions: by an isometry we take `H = {x | 0 ≤ x 0}` in `EuclideanSpace ℝ (Fin n)` and `S`
centered at `c = e_0` (the point with `c 0 = 1`, all other coordinates `0`). A unit sphere with
center `y` lies in `H` iff `1 ≤ y 0`; it touches `S` (externally) iff `dist y c = 2`; two unit
spheres are nonoverlapping (disjoint interiors) iff their centers are at distance `≥ 2`.
`B(n)` is the supremum of the sizes `k` of such configurations (it is finite).
-/

namespace OMA.S_oeis_a127081

/-- The center `e_0` of the sphere `S`. -/
noncomputable def c (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

/-- `k` unit spheres with centers `y i` lie in `H = {x | 0 ≤ x 0}`, touch `S`, and do not overlap. -/
def IsConfig (n k : ℕ) (y : Fin k → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  (∀ i, 1 ≤ y i 0 ∧ dist (y i) (c n) = 2) ∧ ∀ i j, i ≠ j → 2 ≤ dist (y i) (y j)

/-- The one-sided kissing number `B(n + 1)` of `(n + 1)`-dimensional space. -/
noncomputable def B (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ y : Fin k → EuclideanSpace ℝ (Fin (n + 1)), IsConfig n k y}

/-- A127081(n) = B(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := B (n - 1)

theorem main : a 5 = 32 ∧ a 24 = 144855 := by
  sorry

end OMA.S_oeis_a127081
