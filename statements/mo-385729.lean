import Mathlib

/-!
# The existence of n-sided cells in regular polygons

MathOverflow question 385729, https://mathoverflow.net/questions/385729
Credit: @Cameron-Lyons

A similarity carries any regular polygon to the one with vertices at the roots
of unity and preserves the number of sides of each cell. Inside the open polygon
we remove all the chords. Each resulting component is an open convex polygon,
so the extreme points of its closure are precisely its corners.
-/

namespace OMA.S_mo_385729

/-- The vertices of the regular polygon on the complex unit circle. -/
noncomputable def vertex (m : ℕ) (i : Fin m) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (i.val : ℝ) / (m : ℝ) : ℝ) : ℂ))

/-- The interior after drawing the sides and all diagonals. -/
def cutInterior (m : ℕ) : Set ℂ :=
  interior (convexHull ℝ (Set.range (vertex m))) \
    ⋃ i : Fin m, ⋃ j : Fin m, segment ℝ (vertex m i) (vertex m j)

/-- For every n ≥ 3, some regular polygon has a cell with exactly n sides. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∃ m : ℕ, 3 ≤ m ∧ ∃ x ∈ cutInterior m,
    ((closure (connectedComponentIn (cutInterior m) x)).extremePoints ℝ).ncard = n := by
  sorry

end OMA.S_mo_385729
