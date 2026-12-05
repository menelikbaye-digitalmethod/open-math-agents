import Mathlib

/-!
# When is a tetrahedron similar to its second contact tetrahedron?

Source: https://mathoverflow.net/questions/512943
Credit: @hbghlyj

The final question is read as the conjecture that the tetrahedra similar to their
second contact tetrahedra, with vertex labels preserved, are exactly the disphenoids.
-/

namespace OMA.S_mo_512943

abbrev Tetrahedron := Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3

/-- Vertex `i` of the contact tetrahedron is the insphere's point of tangency
with the face opposite vertex `i` of the original tetrahedron. -/
def IsContactTetrahedron (t c : Tetrahedron) : Prop :=
  c.points = t.touchpoint ∅

/-- A common positive scale factor for all corresponding edge lengths
expresses similarity with the given vertex correspondence. -/
def SimilarByLabels (t u : Tetrahedron) : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ i j : Fin 4,
    dist (u.points i) (u.points j) = k * dist (t.points i) (t.points j)

/-- The three pairs of opposite edges have equal lengths. -/
def IsDisphenoid (t : Tetrahedron) : Prop :=
  dist (t.points 0) (t.points 1) = dist (t.points 2) (t.points 3) ∧
  dist (t.points 0) (t.points 2) = dist (t.points 1) (t.points 3) ∧
  dist (t.points 0) (t.points 3) = dist (t.points 1) (t.points 2)

theorem main :
  ∀ t : Tetrahedron,
    (∃ c u : Tetrahedron,
      IsContactTetrahedron t c ∧ IsContactTetrahedron c u ∧ SimilarByLabels t u) ↔
    IsDisphenoid t := by
  sorry

end OMA.S_mo_512943
