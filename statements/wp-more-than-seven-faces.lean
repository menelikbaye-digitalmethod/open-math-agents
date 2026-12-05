import Mathlib

/-!
# Polyhedra with more than seven mutually adjacent faces

Source: https://en.wikipedia.org/wiki/Szilassi_polyhedron
Credit: @Robertboy18

The source asks: is there a non-convex polyhedron without self-intersections with more than
seven faces, each of which shares exactly one edge with each other? The tetrahedron (four
faces) and the Szilassi polyhedron (seven hexagonal faces, topologically a torus) are the only
known examples in which each pair of distinct faces meets in exactly one edge. The source's Euler
characteristic count gives genus `(f - 4)(f - 3) / 12` for `f` such faces (with three faces at
each vertex), so the next case of that kind has twelve faces on a surface of genus six.

Reading used here:
* Space is `EuclideanSpace ℝ (Fin 3)`. A polyhedron is given by its faces `D 0, …, D (f - 1)`.
* Each face is a closed polygonal disk: a planar set that is a finite union of triangles and is
  homeomorphic to the closed unit disk. A face need not be convex, but it has no holes.
* The union is an embedded surface without boundary: every point has a neighbourhood in the
  union homeomorphic to the plane.
* Adjacent faces are not coplanar. Here every two distinct faces are adjacent.
* The entire intersection of two distinct faces is one whole side of both polygons. A whole side
  is a maximal straight segment in the boundary taken in the face's plane. Neither a partial side
  nor an additional isolated contact is allowed. In the Szilassi polyhedron three faces meet at
  every vertex, so two faces meet exactly along their common edge; in the tetrahedron two faces
  meet exactly along a common side.
* Non-convex is not imposed separately. If the union were the boundary of a convex polytope,
  the faces would be its facets, and the facet adjacency graph (a planar graph) would be the
  complete graph on `f` vertices, which forces `f ≤ 4`.
* The tetrahedron (`f = 4`) and the Szilassi polyhedron (`f = 7`) satisfy the definition, so
  `7 < f` is the open case. The statement is the affirmative answer; a disproof shows that no
  such polyhedron exists.
-/

namespace OMA.S_wp_more_than_seven_faces

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A face: a planar finite union of triangles that is homeomorphic to the closed unit disk. -/
def IsPolygonalDisk (D : Set E3) : Prop :=
  Coplanar ℝ D ∧
    (∃ T : Finset (Fin 3 → E3), D = ⋃ t ∈ T, convexHull ℝ (Set.range t)) ∧
    Nonempty (D ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- `S` is a surface without boundary: every point of `S` has an open neighbourhood in `S`
homeomorphic to the plane. -/
def IsClosedSurface (S : Set E3) : Prop :=
  ∀ x ∈ S, ∃ U : Set E3, IsOpen U ∧ x ∈ U ∧
    Nonempty (↥(S ∩ U) ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- A whole side is a maximal nondegenerate segment in the boundary taken in the face plane. -/
def IsWholeSide (face side : Set E3) : Prop :=
  Maximal (fun s : Set E3 => s ⊆ intrinsicFrontier ℝ face ∧
    ∃ a b : E3, a ≠ b ∧ s = segment ℝ a b) side

/-- The entire intersection is a whole side of both faces. -/
def SharesExactlyOneEdge (A B : Set E3) : Prop :=
  IsWholeSide A (A ∩ B) ∧ IsWholeSide B (A ∩ B)

/-- `D` is the list of faces of a polyhedron without self-intersections in which every two
faces share exactly one edge. -/
def IsMutuallyAdjacentPolyhedron {f : ℕ} (D : Fin f → Set E3) : Prop :=
  (∀ i, IsPolygonalDisk (D i)) ∧
    (∀ i j, i ≠ j → ¬ Coplanar ℝ (D i ∪ D j)) ∧
    (∀ i j, i ≠ j → SharesExactlyOneEdge (D i) (D j)) ∧
    IsClosedSurface (⋃ i, D i)

theorem main : ∃ f : ℕ, 7 < f ∧ ∃ D : Fin f → Set E3, IsMutuallyAdjacentPolyhedron D := by
  sorry

end OMA.S_wp_more_than_seven_faces
