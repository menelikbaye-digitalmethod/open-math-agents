import Mathlib

/-!
# Avoiding collinearity and unbounded growth under Delaunay iteration

Source: https://mathoverflow.net/questions/283093 (Joseph O'Rourke, 2017-10-09; CC BY-SA).
Credit: @Toolbloxindex

The question asks whether some initial noncollinear triangle generates point sets that never
contain three distinct collinear sites and whose diameters stay bounded.
“Is there any initial triangle that does not lead to
 a $3$-points-collinear or nearly collinear triangle?”

Conventions: Sites lie in the real Euclidean plane `EuclideanSpace ℝ (Fin 2)`. The initial
sites are the range of an affinely independent triple. Stages are indexed by `ℕ`, with stage
zero the initial set. Each stage keeps every site and adds all centers of empty open
circumdisks through a nondegenerate triangle of sites, using Mathlib's `Affine.Simplex`,
`circumcenter`, `circumradius`, and `Metric.ball`. These centers are the circumcenters of
the triangular faces of a Delaunay triangulation. A cocircular Delaunay cell contributes
the same center for any triangulation of that cell. Exact collinearity is Mathlib's
`Collinear` on the range of an injective triple of sites. Near collinearity means that
for every real bound, some stage has strictly greater `Metric.diam`. Each stage is finite
because it adds at most one center per nondegenerate triple.

Not stated here: The numerical examples, the small-area observations, and the angle
observations and angular-map suggestion in the comments and answer.
-/

namespace OMA.S_mo_283093

/-- The real Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Adds the centers of empty open circumdisks through nondegenerate triangles of sites. -/
noncomputable def delaunayStep (sites : Set Plane) : Set Plane :=
  sites ∪ {x | ∃ triangle : Affine.Simplex ℝ Plane 2,
    Set.range triangle.points ⊆ sites ∧
    Disjoint sites (Metric.ball triangle.circumcenter triangle.circumradius) ∧
    x = triangle.circumcenter}

/-- The sites after the given number of complete triangulation and augmentation rounds. -/
noncomputable def sitesAfter (initial : Set Plane) : ℕ → Set Plane
  | 0 => initial
  | n + 1 => delaunayStep (sitesAfter initial n)

theorem main :
    ∃ initial : Fin 3 → Plane, AffineIndependent ℝ initial ∧
      ¬ ((∃ (n : ℕ) (triple : Fin 3 → Plane),
            Function.Injective triple ∧
            Set.range triple ⊆ sitesAfter (Set.range initial) n ∧
            Collinear ℝ (Set.range triple)) ∨
          (∀ bound : ℝ, ∃ n : ℕ, bound < Metric.diam (sitesAfter (Set.range initial) n))) := by
  sorry

end OMA.S_mo_283093
