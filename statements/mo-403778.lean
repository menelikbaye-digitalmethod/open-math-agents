import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Wireframe and solid centroids of a unit-diameter tetrahedron

Source: https://mathoverflow.net/questions/403778
Credit: @davidNbreslauer

The question asks for extremal distances between several centers of mass.
This theorem determines the supremum for its wireframe–solid pair and states
that a nondegenerate tetrahedron cannot attain it. The wire has constant linear
density and the solid has constant volume density.
-/
namespace OMA.S_mo_403778

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Vertices := Fin 4 → Point

/-- The three edge vectors at vertex 0 have nonzero scalar triple product. -/
def nondegenerate (v : Vertices) : Prop :=
  let b := v 1 - v 0
  let c := v 2 - v 0
  let d := v 3 - v 0
  b 0 * (c 1 * d 2 - c 2 * d 1) -
    b 1 * (c 0 * d 2 - c 2 * d 0) +
    b 2 * (c 0 * d 1 - c 1 * d 0) ≠ 0

/-- Four distinct noncoplanar vertices with greatest mutual distance one. -/
def unitTetrahedron (v : Vertices) : Prop :=
  Function.Injective v ∧ nondegenerate v ∧
    (∀ i j, dist (v i) (v j) ≤ 1) ∧ ∃ i j, dist (v i) (v j) = 1

/-- Sum of the lengths of the three edges incident to vertex i. -/
noncomputable def incident (v : Vertices) (i : Fin 4) : ℝ :=
  ∑ j, dist (v i) (v j)

/-- Each edge contributes half its length at each endpoint in the first moment. -/
noncomputable def wireCenter (v : Vertices) : Point :=
  (∑ i, incident v i)⁻¹ • ∑ i, incident v i • v i

/-- The solid centroid is the arithmetic mean of the four vertices. -/
noncomputable def solidCenter (v : Vertices) : Point :=
  (1 / 4 : ℝ) • ∑ i, v i

theorem main :
    (∀ v : Vertices, unitTetrahedron v → dist (wireCenter v) (solidCenter v) < 1/4) ∧
    ∀ ε : ℝ, 0 < ε → ∃ v : Vertices, unitTetrahedron v ∧
      1/4 - ε < dist (wireCenter v) (solidCenter v) := by
  sorry

end OMA.S_mo_403778
