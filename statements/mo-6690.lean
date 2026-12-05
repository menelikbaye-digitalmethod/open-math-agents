import Mathlib

/-!
# Edge unfoldings of convex polyhedra with at most two layers

Source: https://mathoverflow.net/questions/6690
Credit: @saphitv

The question asks whether every convex polyhedron has an edge unfolding in which at
most two face interiors cover any point of the plane. This is the convex-polyhedron
question in the first paragraph. The post separately asks about nonconvex realizations
with the graph of a convex polyhedron.

We follow the exposed-face and dual-tree model of `statements/opg-d-urers-conjecture.lean`
by @Dugongue. Facets joined along an uncut edge agree there and unfold to opposite
sides, expressed by disjoint unfolded interiors. Overlap between other facets is
allowed. The count uses face interiors, so shared boundary points do not count.
-/

namespace OMA.S_mo_6690

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def faces (P : Set Space) (k : ℕ) : Set (Set Space) :=
  {F | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = k}

abbrev Facet (P : Set Space) := faces P 2

/-- The facets glued along their uncut edges form a tree and are flattened isometrically. -/
structure EdgeUnfolding (P : Set Space) where
  uncut : Set (Set Space)
  uncut_edges : uncut ⊆ faces P 1
  dual_tree :
    (SimpleGraph.fromRel (fun F G : Facet P => F.val ∩ G.val ∈ uncut)).IsTree
  place : Facet P → Space → Plane
  rigid : ∀ (F : Facet P) (x : Space), x ∈ F.val →
    ∀ y ∈ F.val, dist (place F x) (place F y) = dist x y
  agree : ∀ (F G : Facet P), F.val ∩ G.val ∈ uncut →
    ∀ x ∈ F.val ∩ G.val, place F x = place G x
  opposite : ∀ (F G : Facet P), F.val ∩ G.val ∈ uncut →
    Disjoint (place F '' intrinsicInterior ℝ F.val) (place G '' intrinsicInterior ℝ G.val)

/-- Thickness at a point counts the distinct facet interiors covering it. -/
noncomputable def thickness {P : Set Space} (U : EdgeUnfolding P) (p : Plane) : ℕ∞ :=
  Set.encard {F : Facet P | p ∈ U.place F '' intrinsicInterior ℝ F.val}

theorem main : ∀ S : Finset Space, (interior (convexHull ℝ (S : Set Space))).Nonempty →
    ∃ U : EdgeUnfolding (convexHull ℝ (S : Set Space)), ∀ p : Plane, thickness U p ≤ 2 := by
  sorry

end OMA.S_mo_6690
