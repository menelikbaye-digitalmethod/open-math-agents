import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# To what extent can I specify the angular defect at the vertices of a polyhedron?

Source: https://mathoverflow.net/questions/382731
Credit: @yhay81

The question asks whether one may prescribe both the positions of some vertices of a polyhedron
in `ℝ³` and their angular defects (the angular defect at a vertex is `2π` minus the sum of the
face angles there). A comment objects that one cannot, and states: "if you have 4 angular
defects each `= π` then the polyhedron MUST be a regular tetrahedron". That claim is stated
here for tetrahedra (the polyhedra with exactly four vertices): every nondegenerate
tetrahedron `ABCD` in `ℝ³` whose four angular defects all equal `π`, that is, whose face angles
at each vertex sum to `π`, has all six edges of equal length.

Not stated here: the question itself, and the other comments (a cube with four attached
pyramids, Alexandrov's theorem).
-/

namespace OMA.S_mo_382731

open EuclideanGeometry

/-- The comment's claim: a nondegenerate tetrahedron with all four angular defects equal to `π`
is regular. -/
theorem main :
    ∀ A B C D : EuclideanSpace ℝ (Fin 3), AffineIndependent ℝ ![A, B, C, D] →
      ∠ B A C + ∠ C A D + ∠ D A B = Real.pi → ∠ A B C + ∠ C B D + ∠ D B A = Real.pi →
      ∠ A C B + ∠ B C D + ∠ D C A = Real.pi → ∠ A D B + ∠ B D C + ∠ C D A = Real.pi →
        dist A B = dist A C ∧ dist A B = dist A D ∧ dist A B = dist B C ∧
          dist A B = dist B D ∧ dist A B = dist C D := by
  sorry

end OMA.S_mo_382731
