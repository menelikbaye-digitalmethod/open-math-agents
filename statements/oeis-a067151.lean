import Mathlib

/-! # Quadrilateral regions cut out by the chords of a regular polygon

OEIS A067151 counts quadrilateral regions for regular polygons with at least four
vertices. Bill McEachen asks whether the leading coefficient of its quartic
growth is 1/64.

Source: https://oeis.org/A067151
Credit: @peters
-/

namespace OMA.S_oeis_a067151

/-- The vertex at index i of the regular polygon on the unit circle. -/
noncomputable def vertex (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  let angle := 2 * Real.pi * (i.val : ℝ) / (n : ℝ)
  (Real.cos angle, Real.sin angle)

/-- Interior points after drawing all vertex-to-vertex chords. -/
def remainingInterior (n : ℕ) : Set (ℝ × ℝ) :=
  interior (convexHull ℝ (Set.range (vertex n))) \
    ⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (vertex n i) (vertex n j)

/-- Count distinct regions by the four extreme points of their closures.
The chords partition the polygon interior into open convex cells. -/
noncomputable def quadrilateralCount (n : ℕ) : ℕ :=
  {R : Set (ℝ × ℝ) |
    (∃ x ∈ remainingInterior n, R = connectedComponentIn (remainingInterior n) x) ∧
      ((closure R).extremePoints ℝ).ncard = 4}.ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (quadrilateralCount n : ℝ) / (n : ℝ) ^ 4)
      Filter.atTop (nhds (1 / 64 : ℝ)) := by
  sorry

end OMA.S_oeis_a067151
