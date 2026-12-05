import Mathlib

/-!
# Calculating a relaxed Delaunay Triangulation

Source: https://mathoverflow.net/questions/449918
Credit: @pankajarm

What is stated: the answer NO to the first question: replacing the circumcircle by the Steiner
circumellipse (the enclosing ellipse of least area) while keeping the empty interior requirement
does not single out one triangulation. For the four points A = (0,0), B = (1,0), C = (1,1),
D = (0,2), the vertices in order of a convex quadrilateral that is not cyclic (so its ordinary
Delaunay triangulation is unique), both triangulations, the one by the diagonal AC with triangles
ABC, ACD and the one by the diagonal BD with triangles ABD, BCD, have the relaxed empty interior
property. `InSteiner A B C P` says that P is in the open region bounded by the Steiner
circumellipse of the triangle ABC, and `RelaxedDelaunay T` says that no corner of a triangle of
the list T is inside the Steiner circumellipse of a triangle of T. The two conjuncts of `main`
are this property for the two triangulations.
Reading choices: points are pairs of reals. The Steiner circumellipse of ABC is the image of the
circumcircle of an equilateral triangle under the affine map taking that triangle to ABC; in the
affine coordinates P = A + s (B - A) + t (C - A) its interior is s^2 + s t + t^2 < s + t (the
conic through A, B, C centred at the centroid), which is the definition used. A convex
quadrilateral has exactly the two triangulations by its diagonals, and they are listed
explicitly instead of defining triangulations of general point sets.
Asks left out: whether adding minimality of the sum of ellipse areas restores uniqueness, and the
second question on computing such a triangulation in subquadratic time.
How it is settled: proved by solving for s and t in each of the twelve corner and triangle
incidences of each triangulation; the values of s^2 + s t + t^2 - s - t are 0, 1/4 or 4, never
negative. In the proof file.
-/

namespace OMA.S_mo_449918

/-- `P` lies strictly inside the Steiner circumellipse of the triangle `A B C`. -/
def InSteiner (A B C P : ℝ × ℝ) : Prop :=
  ∃ s t : ℝ, P = A + s • (B - A) + t • (C - A) ∧ s ^ 2 + s * t + t ^ 2 < s + t

/-- No corner of a triangle of `T` is strictly inside the Steiner circumellipse of a triangle
of `T`. -/
def RelaxedDelaunay (T : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∀ t ∈ T, ∀ t' ∈ T, ∀ P : ℝ × ℝ, (P = t'.1 ∨ P = t'.2.1 ∨ P = t'.2.2) →
    ¬ InSteiner t.1 t.2.1 t.2.2 P

theorem main :
    RelaxedDelaunay [((0, 0), (1, 0), (1, 1)), ((0, 0), (1, 1), (0, 2))] ∧
    RelaxedDelaunay [((0, 0), (1, 0), (0, 2)), ((1, 0), (1, 1), (0, 2))] := by sorry

end OMA.S_mo_449918
