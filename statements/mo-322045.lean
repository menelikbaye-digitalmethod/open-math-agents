import Mathlib

/-!
# Uniformity of vertex- and edge-transitive polytopes

Source: https://mathoverflow.net/questions/322045 (M. Winter, 2019-01-30; CC BY-SA).
Credit: @Toolbloxindex

Every convex polytope in finite-dimensional Euclidean space whose isometries
act transitively on its vertices and on its edges is uniform.
“Is every such polytope already a uniform polytope?”

Conventions: The ambient space is `EuclideanSpace ℝ (Fin d)` for a natural number
`d`. A polytope is `convexHull ℝ` of a nonempty `Finset` of points and may have
smaller affine dimension than the ambient space. Faces are `Convex ℝ` extreme
subsets (`IsExtreme ℝ`), including the whole polytope. Vertices are
`Set.extremePoints ℝ`, and edges are faces of real affine dimension one,
measured by the `Module.finrank` of the direction of their `affineSpan ℝ`.
Each symmetry is a surjective Euclidean isometry (`IsometryEquiv`) preserving
the set in question. Uniformity means vertex transitivity on every nonempty
face under that face's own symmetries, with equal edge lengths in every
two-dimensional face. Edge length is the `Metric.diam` of the edge segment.
A vertex-transitive convex polygon with equal edge lengths is regular,
giving the base case for the recursive uniform-face condition.

Not stated here: The suggested strengthening to 1-flag transitivity, the
Wythoffian subquestion, and claims about the examples and their faces.
-/

namespace OMA.S_mo_322045

variable {d : ℕ}

/-- A face of a convex polytope is a convex extreme subset. -/
def IsFace (P F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Convex ℝ F ∧ IsExtreme ℝ P F

/-- An edge is a face of affine dimension one. -/
def IsEdge (P E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFace P E ∧ Module.finrank ℝ (affineSpan ℝ E).direction = 1

/-- Every pair of extreme points can be related by a Euclidean symmetry of the set. -/
def VertexTransitive (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ Set.extremePoints ℝ P, ∀ y ∈ Set.extremePoints ℝ P,
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      g '' P = P ∧ g x = y

/-- Every pair of edges can be related by a Euclidean symmetry of the polytope. -/
def EdgeTransitive (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ E F : Set (EuclideanSpace ℝ (Fin d)),
    (IsEdge P E → IsEdge P F →
      ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
        g '' P = P ∧ g '' E = F)

/-- All nonempty faces are vertex-transitive, and all polygonal faces are regular. -/
def Uniform (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ F : Set (EuclideanSpace ℝ (Fin d)),
    (IsFace P F → F.Nonempty →
      VertexTransitive F ∧
        (Module.finrank ℝ (affineSpan ℝ F).direction = 2 →
          ∀ E E' : Set (EuclideanSpace ℝ (Fin d)),
            (IsEdge F E → IsEdge F E' → Metric.diam E = Metric.diam E')))

theorem main :
    ∀ (d : ℕ) (points : Finset (EuclideanSpace ℝ (Fin d))),
      (points.Nonempty →
        let P := convexHull ℝ (points : Set (EuclideanSpace ℝ (Fin d)))
        (VertexTransitive P ∧ EdgeTransitive P → Uniform P)) := by
  sorry

end OMA.S_mo_322045
