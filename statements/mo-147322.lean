import Mathlib

/-!
# The three-dimensional section-perimeter question of Álvarez Paiva

Source: https://mathoverflow.net/questions/147322

The marked point is translated to the origin. In a convex body containing
the origin in its interior, the boundary of a central planar section within
its plane is the intersection of the ambient boundary with the plane.
Its Euclidean perimeter is the one-dimensional Hausdorff measure of that set.
For a nonzero vector the normal need not be normalized, since its orthogonal
plane depends only on its direction. The zero vector belongs to the enclosed
radial body by definition.
-/

namespace OMA.S_mo_147322

open MeasureTheory
open scoped InnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def perimeter (K : Set E) (n : E) : ℝ :=
  (Measure.hausdorffMeasure 1 (frontier K ∩ {p | ⟪n, p⟫_ℝ = 0})).toReal

def radialBody (K : Set E) : Set E := {x | x = 0 ∨ ‖x‖ ≤ perimeter K x}

/-- Is the radial surface of central section perimeters convex for every
convex body with an interior marked point? -/
theorem main : ∀ K : Set E, IsCompact K → Convex ℝ K → (0 : E) ∈ interior K →
    Convex ℝ (radialBody K) := by
  sorry

end OMA.S_mo_147322
