import Mathlib

/-!
# Convex polyhedra cut into two congruent pieces

Source: https://mathoverflow.net/questions/472185
Credit: @journeyseeker29-dotcom

Question: is there a 3D convex polyhedral solid that can be cut into 2 mutually congruent non-convex
polyhedral solids but not into 2 mutually congruent convex solids? (The 3D version of the planar
question answered by Noam Elkies' pentagon.) We state the positive answer.

Reading choices:
* Space is `EuclideanSpace ℝ (Fin 3)`. A convex polyhedral solid is the convex hull of a finite set
  with nonempty interior. A polyhedral solid is a nonempty finite union of such convex polytopes.
  A convex solid is a convex set with nonempty interior.
* A cut of `P` into two pieces `A`, `B`: `P = A ∪ B` with disjoint interiors.
* Congruent: `B` is the image of `A` under an isometry of space (reflections allowed).
* When `P` admits no cut into two congruent convex pieces, every cut into two congruent polyhedral
  pieces has non-convex pieces, so the non-convexity of the first cut is implied.
-/

namespace OMA.S_mo_472185

/-- Three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A convex polyhedral solid: the convex hull of a finite set, with nonempty interior. -/
def IsConvexPolytope (P : Set Space) : Prop :=
  ∃ S : Finset Space, P = convexHull ℝ (S : Set Space) ∧ (interior P).Nonempty

/-- A polyhedral solid: a nonempty finite union of convex polyhedral solids. -/
def IsPolyhedralSolid (A : Set Space) : Prop :=
  ∃ F : Finset (Finset Space), F.Nonempty ∧ A = ⋃ S ∈ F, convexHull ℝ (S : Set Space) ∧
    ∀ S ∈ F, (interior (convexHull ℝ (S : Set Space))).Nonempty

/-- `A` and `B` are congruent. -/
def Congruent (A B : Set Space) : Prop := ∃ φ : Space ≃ᵢ Space, φ '' A = B

/-- `P` is cut into the pieces `A` and `B`. -/
def IsCut (P A B : Set Space) : Prop := P = A ∪ B ∧ Disjoint (interior A) (interior B)

/-- There is a convex polyhedral solid that can be cut into two congruent polyhedral solids but not
into two congruent convex solids. -/
theorem main : ∃ P : Set Space, IsConvexPolytope P ∧
    (∃ A B : Set Space, IsPolyhedralSolid A ∧ IsPolyhedralSolid B ∧ IsCut P A B ∧ Congruent A B) ∧
    ¬ (∃ A B : Set Space, Convex ℝ A ∧ Convex ℝ B ∧ (interior A).Nonempty ∧ (interior B).Nonempty ∧
        IsCut P A B ∧ Congruent A B) := by
  sorry

end OMA.S_mo_472185
