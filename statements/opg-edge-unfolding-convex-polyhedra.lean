import Mathlib

/-!
# Edge-unfolding convex polyhedra

Source: https://www.openproblemgarden.org/op/edge_unfolding_convex_polyhedra

The conjecture is that every three-dimensional convex polyhedron has a nonoverlapping
edge unfolding: cut along the edges of a spanning tree, then unfold the resulting faces
into one plane without overlap.

We represent a convex polyhedron by the finite set of vertices of a convex hull with
nonempty three-dimensional interior.  A facet is an exposed two-dimensional face.  An
edge is the intersection of two distinct facets.  The definitions below make the cut
tree, rigidity of each unfolded face, agreement across uncut edges, and disjointness of
face interiors explicit.
-/

namespace OMA.S_opg_edge_unfolding_convex_polyhedra

abbrev Point3 := EuclideanSpace ℝ (Fin 3)
abbrev Point2 := EuclideanSpace ℝ (Fin 2)

/-- A bounded, full-dimensional convex polyhedron, represented by its vertices. -/
structure ConvexPolyhedron where
  vertices : Finset Point3
  vertices_extreme :
    ∀ x ∈ vertices,
      x ∉ convexHull ℝ ((vertices.erase x : Finset Point3) : Set Point3)
  full_dimensional :
    (interior (convexHull ℝ (vertices : Set Point3))).Nonempty

/-- A facet is a maximal noncollinear exposed face. -/
def IsFacet (P : ConvexPolyhedron) (F : Finset Point3) : Prop :=
  F ⊆ P.vertices ∧
    ∃ v : Point3, v ≠ 0 ∧ ∃ c : ℝ,
      (∀ x ∈ P.vertices, inner ℝ v x ≤ c) ∧
      F = P.vertices.filter (fun x => inner ℝ v x = c) ∧
      3 ≤ F.card ∧ ¬ Collinear ℝ (F : Set Point3)

/-- The finite family of facets of `P`. -/
noncomputable def facets (P : ConvexPolyhedron) : Finset (Finset Point3) :=
  by
    classical
    exact P.vertices.powerset.filter (IsFacet P)

/-- The edge between two vertices is the common boundary of two distinct facets. -/
def IsEdge (P : ConvexPolyhedron) (x y : Point3) : Prop :=
  x ∈ P.vertices ∧ y ∈ P.vertices ∧ x ≠ y ∧
    ∃ F G : Finset Point3,
      IsFacet P F ∧ IsFacet P G ∧ F ≠ G ∧
        x ∈ F ∧ y ∈ F ∧ x ∈ G ∧ y ∈ G ∧
        (convexHull ℝ (F : Set Point3) ∩ convexHull ℝ (G : Set Point3) =
          segment ℝ x y)

/-- A two-element set of vertices whose members form an edge. -/
def IsEdgeSet (P : ConvexPolyhedron) (e : Finset Point3) : Prop :=
  e.card = 2 ∧ ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ IsEdge P x y

/-- The cut edges form a spanning tree of the edge graph of `P`. -/
def IsSpanningTree (P : ConvexPolyhedron)
    (C : Finset (Finset Point3)) : Prop :=
  (∀ e ∈ C, IsEdgeSet P e) ∧
    (∀ x ∈ P.vertices, ∀ y ∈ P.vertices,
      Relation.ReflTransGen
        (fun a b => a ∈ P.vertices ∧ b ∈ P.vertices ∧
          ({a, b} : Finset Point3) ∈ C) x y) ∧
    (∀ e ∈ C, ∃ x y,
      e = {x, y} ∧ x ≠ y ∧
        ¬ Relation.ReflTransGen
          (fun a b => ({a, b} : Finset Point3) ∈ C.erase e) x y)

/-- A map is an isometry on a set when it preserves all distances there. -/
def IsometryOn (f : Point3 → Point2) (s : Set Point3) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y

/-- The actual placement of faces after cutting along `C`. -/
structure EdgeUnfolding (P : ConvexPolyhedron)
    (C : Finset (Finset Point3)) where
  place : Finset Point3 → Point3 → Point2
  rigid : ∀ F ∈ facets P,
    IsometryOn (place F) (convexHull ℝ (F : Set Point3))
  agree_across_uncut_edges :
    ∀ F ∈ facets P, ∀ G ∈ facets P, ∀ e ∈ (F ∩ G).powerset,
      IsEdgeSet P e → F ≠ G → e ∉ C → ∀ x ∈ e, place F x = place G x
  interiors_disjoint :
    ∀ F ∈ facets P, ∀ G ∈ facets P, F ≠ G →
      Disjoint
        (interior (convexHull ℝ
          (F.image (fun x => place F x) : Set Point2)))
        (interior (convexHull ℝ
          (G.image (fun x => place G x) : Set Point2)))

/-- `P` has a nonoverlapping unfolding along a spanning tree of its edges. -/
def HasNonoverlappingEdgeUnfolding (P : ConvexPolyhedron) : Prop :=
  ∃ C : Finset (Finset Point3),
    IsSpanningTree P C ∧ Nonempty (EdgeUnfolding P C)

/-- Every three-dimensional convex polyhedron has a nonoverlapping edge unfolding. -/
theorem main :
    ∀ P : ConvexPolyhedron, HasNonoverlappingEdgeUnfolding P := by
  sorry

end OMA.S_opg_edge_unfolding_convex_polyhedra
