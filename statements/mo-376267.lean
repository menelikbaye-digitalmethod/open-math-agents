import Mathlib

/-!
# Maximal number of vertices of a 3-polytope visible from an outside point

Source: https://mathoverflow.net/questions/376267

Let `P` be a three-dimensional convex polytope with `N` faces (two-dimensional faces) and `O`
a point outside `P`. The question asks for the maximal number `f(N)` of vertices of `P` that
can be seen from `O`, the maximum being over all such polytopes and points.

The answer on MathOverflow (M. Winter): every polytope can be projectively transformed so that
some outside point sees all of its vertices, hence `f(N)` equals the maximal number of
vertices of a 3-polytope with `N` faces, which is `2 N - 4`. This holds for every `N ≥ 4`
(a 3-polytope has at least four faces).

Conventions chosen here:
* The ambient space is `EuclideanSpace ℝ (Fin 3)`.
* A three-dimensional convex polytope is the convex hull of a finite set with nonempty
  interior.
* The faces counted by `N` are the facets: nonempty exposed faces (in the sense of
  Mathlib's `IsExposed`) whose vector span has dimension `2`.
* The vertices are the extreme points of `P`.
* A vertex `v` is seen from `O` when the closed segment from `O` to `v` meets `P` only in `v`.
* `O` outside `P` means `O ∉ P`.

The statement: for every `N ≥ 4`, `2 N - 4` is the greatest number of visible vertices over
all three-dimensional convex polytopes with exactly `N` facets and all points outside them.
-/

namespace OMA.S_mo_376267

/-- Ambient three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `P` is a three-dimensional convex polytope: the convex hull of a finite set, with
nonempty interior. -/
def IsPolytope3 (P : Set E3) : Prop :=
  (∃ S : Finset E3, P = convexHull ℝ (S : Set E3)) ∧ (interior P).Nonempty

/-- The facets (two-dimensional faces) of `P`: nonempty exposed faces whose vector span
has dimension `2`. -/
def facets (P : Set E3) : Set (Set E3) :=
  {F | IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2}

/-- The vertices of `P` seen from `O`: extreme points `v` of `P` such that the segment from
`O` to `v` meets `P` only at `v`. -/
def visibleVertices (P : Set E3) (O : E3) : Set E3 :=
  {v | v ∈ Set.extremePoints ℝ P ∧ segment ℝ O v ∩ P = {v}}

theorem main : ∀ N : ℕ, 4 ≤ N →
    IsGreatest
      {k : ℕ | ∃ (P : Set E3) (O : E3), IsPolytope3 P ∧ (facets P).ncard = N ∧ O ∉ P ∧
        (visibleVertices P O).ncard = k}
      (2 * N - 4) := by
  sorry

end OMA.S_mo_376267
