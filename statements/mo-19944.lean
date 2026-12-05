import Mathlib

/-!
# A rotationally invariant unshellable triangulation of a tetrahedron

Source: https://mathoverflow.net/questions/19944/is-there-any-symmetric-unshellable-triangulation-of-a-tetrahedron
Credit: @romechenko

The standard simplex is a regular tetrahedron in its affine span.
Its rotation group acts by even permutations of the four coordinates.
A triangulation is specified by the vertex sets of its maximal tetrahedra.
-/

namespace OMA.S_mo_19944

open Set
open scoped Classical

abbrev Point := Fin 4 → ℝ
abbrev Tetrahedron := Finset Point

/-- The tetrahedra fill the standard simplex and their convex hulls
intersect in their common faces. -/
def IsTriangulation (facets : Finset Tetrahedron) : Prop :=
  (∀ s ∈ facets, s.card = 4 ∧ AffineIndependent ℝ (fun x : s => x.val)) ∧
  (∀ s ∈ facets, ∀ t ∈ facets,
    convexHull ℝ (s : Set Point) ∩ convexHull ℝ (t : Set Point) =
      convexHull ℝ (↑(s ∩ t) : Set Point)) ∧
  (⋃ s ∈ facets, convexHull ℝ (s : Set Point)) = stdSimplex ℝ (Fin 4)

/-- In a shelling of this pure complex, the intersection of a new
tetrahedron with the previous ones is a union of triangular faces. -/
def IsShellable (facets : Finset Tetrahedron) : Prop :=
  ∃ e : Fin facets.card ≃ facets,
    ∀ i j : Fin facets.card, i < j →
      ∃ k : Fin facets.card, k < j ∧
        ((e i).val ∩ (e j).val) ⊆ ((e k).val ∩ (e j).val) ∧
        ((e k).val ∩ (e j).val).card = 3

theorem main :
    ∃ facets : Finset Tetrahedron, IsTriangulation facets ∧
      (∀ g : Equiv.Perm (Fin 4), Equiv.Perm.sign g = 1 →
        ∀ s ∈ facets, s.image (fun x i => x (g.symm i)) ∈ facets) ∧
      ¬ IsShellable facets := by
  sorry

end OMA.S_mo_19944
