import Mathlib

/-!
# Voronoi vertices and the convex hull of the sites

Source: https://mathoverflow.net/questions/291208
Credit: @yhay81

The question iterates the map sending a finite set `P` of points in the plane
to the set of vertices of its Voronoi diagram. One answer first argued that no
cycle is possible because the Voronoi vertices of `P` always lie in the convex
hull of `P`. That claim is stated here.

A Voronoi vertex of `P` is a point `v` that has at least three distinct
nearest sites in `P`: there are distinct `a, b, c ∈ P` at the same distance
from `v`, and no site of `P` is closer to `v`. Distances are Euclidean; we
compare squared distances.
-/

namespace OMA.S_mo_291208

/-- Squared Euclidean distance in the plane. -/
def sqd (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- `v` is a vertex of the Voronoi diagram of `P`. -/
def IsVoronoiVertex (P : Finset (ℝ × ℝ)) (v : ℝ × ℝ) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    sqd v a = sqd v b ∧ sqd v a = sqd v c ∧ ∀ q ∈ P, sqd v a ≤ sqd v q

theorem main :
    ∀ (P : Finset (ℝ × ℝ)) (v : ℝ × ℝ), IsVoronoiVertex P v →
      v ∈ convexHull ℝ (P : Set (ℝ × ℝ)) := by
  sorry

end OMA.S_mo_291208
