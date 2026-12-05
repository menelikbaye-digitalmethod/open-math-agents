import Mathlib

/-!
# MathOverflow 500316: the Delaunay triangulation after deleting an interior point

Source: https://mathoverflow.net/questions/500316

Let `P` be a finite set of points in the Euclidean plane and let `p ∈ P` be a point that is not
on the boundary of the convex hull of `P` (the question's `CH` contains all hull points, not just
the corners, and `p ∉ CH`). The question asks whether the Delaunay triangulation of `P \ {p}`
differs from the Delaunay triangulation of `P` only inside the star-shaped polygon `R_p` cut out
by the neighbours of `p`, taken in counter-clockwise order.

Translation choices:
* Points live in `EuclideanSpace ℝ (Fin 2)`. A triangle is its vertex set, a `Finset` with three
  affinely independent points, and its region is the convex hull of the vertices.
* A triangle is Delaunay for `S` if its vertices lie in `S` and some circle through its three
  vertices has no point of `S` strictly inside.
* A Delaunay triangulation of `S` is a finite family of Delaunay triangles of `S` whose regions
  cover the convex hull of `S`, whose interiors are pairwise disjoint, and which uses every point
  of `S` as a vertex.
* The question speaks of *the* Delaunay triangulation, so we assume the usual general position
  condition that makes it unique: no four points of `P` lie on one circle.
* Since `p` is an interior vertex, the polygon `R_p` bounded by its neighbours is the union of the
  triangles of `DT(P)` having `p` as a vertex (`starRegion`).
* "Differs only inside `R_p`" means: every triangle of either triangulation that is not a
  triangle of the other one lies in `R_p`.
-/

namespace OMA.S_mo_500316

/-- Points of the Euclidean plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- `t` is a Delaunay triangle of `S`: three affinely independent points of `S` on a circle with
no point of `S` strictly inside it. -/
def IsDelaunayTriangle (S t : Finset Pt) : Prop :=
  t ⊆ S ∧ t.card = 3 ∧ AffineIndependent ℝ (Subtype.val : {x // x ∈ t} → Pt) ∧
    ∃ (c : Pt) (r : ℝ), (∀ v ∈ t, dist v c = r) ∧ ∀ q ∈ S, r ≤ dist q c

/-- `T` is a Delaunay triangulation of `S`: Delaunay triangles of `S` covering the convex hull of
`S` with pairwise disjoint interiors and using every point of `S` as a vertex. -/
def IsDelaunayTriangulation (S : Finset Pt) (T : Finset (Finset Pt)) : Prop :=
  (∀ t ∈ T, IsDelaunayTriangle S t) ∧
  (⋃ t ∈ T, convexHull ℝ (t : Set Pt)) = convexHull ℝ (S : Set Pt) ∧
  (∀ q ∈ S, ∃ t ∈ T, q ∈ t) ∧
  (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' →
    Disjoint (interior (convexHull ℝ (t : Set Pt))) (interior (convexHull ℝ (t' : Set Pt))))

/-- General position: no four points of `S` lie on a common circle. -/
def NoFourConcyclic (S : Finset Pt) : Prop :=
  ∀ (c : Pt) (r : ℝ), (S.filter (fun q => dist q c = r)).card ≤ 3

/-- The star of `p` in `T`: the union of the triangles of `T` having `p` as a vertex. For an
interior vertex this is the polygon bounded by the neighbours of `p` in counter-clockwise order. -/
def starRegion (T : Finset (Finset Pt)) (p : Pt) : Set Pt :=
  ⋃ t ∈ T, ⋃ (_ : p ∈ t), convexHull ℝ (t : Set Pt)

theorem main : ∀ (P : Finset Pt) (p : Pt), p ∈ P →
    p ∈ interior (convexHull ℝ (P : Set Pt)) → NoFourConcyclic P →
    ∀ (T T' : Finset (Finset Pt)), IsDelaunayTriangulation P T →
      IsDelaunayTriangulation (P.erase p) T' →
      (∀ t ∈ T, t ∉ T' → convexHull ℝ (t : Set Pt) ⊆ starRegion T p) ∧
      (∀ t ∈ T', t ∉ T → convexHull ℝ (t : Set Pt) ⊆ starRegion T p) := by
  sorry

end OMA.S_mo_500316
