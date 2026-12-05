import Mathlib

/-!
# The maximum area of a quadrangle of given diameter

Source: https://arxiv.org/abs/2202.09920 (G. Fejes Tóth, Finite variations on the isoperimetric
problem, the paragraph on the maximum area of an n-gon of given diameter, case n = 4)

> The maximum area of a quadrangle of diameter $d$ is $d^2/2$. The diagonals of the optimal
> quadrangles are perpendicular and have length $d$.

What is stated: the quoted result in three parts. (1) Every quadrangle `ABCD` of diameter at most
`d` has area at most `d²/2`. (2) For every `d > 0` the value `d²/2` is attained by a strictly convex
quadrangle of diameter exactly `d`. (3) Every quadrangle of diameter at most `d` and area `d²/2`
has both diagonals `AC`, `BD` of length `d`, and they are perpendicular. Parts (1) and (3) are
stated for arbitrary quadruples of points (not only convex quadrangles), which is more general
than the quoted statement.

Conventions: points are in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` with coordinates
`P 0, P 1` and Euclidean distance `dist`. The quadrangle `ABCD` has the vertices in this cyclic
order and its area `quadArea A B C D` is given by the shoelace formula, which is the Euclidean
area of the polygon `ABCD` whenever it is simple (in particular convex). The diameter of a polygon
is the largest distance between two of its vertices, so `DiamLe A B C D d` (all six mutual
distances at most `d`) says the diameter is at most `d`. `LeftTurn P Q R` says the path
`P → Q → R` turns strictly left at `Q`; a quadrangle with a strict left turn at each of its four
vertices is strictly convex (positively oriented). Perpendicularity of the diagonals is
`inner ℝ (C - A) (D - B) = 0`.
-/

namespace OMA.S_arxiv_2202_09920

/-- Shoelace area of the quadrangle with vertices `A, B, C, D` in this cyclic order. -/
noncomputable def quadArea (A B C D : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(A 0 * B 1 - B 0 * A 1) + (B 0 * C 1 - C 0 * B 1) + (C 0 * D 1 - D 0 * C 1)
    + (D 0 * A 1 - A 0 * D 1)| / 2

/-- The path `P → Q → R` makes a strict left turn at `Q`. -/
def LeftTurn (P Q R : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < (Q 0 - P 0) * (R 1 - Q 1) - (Q 1 - P 1) * (R 0 - Q 0)

/-- All six mutual distances of the four vertices are at most `d` (diameter at most `d`). -/
def DiamLe (A B C D : EuclideanSpace ℝ (Fin 2)) (d : ℝ) : Prop :=
  dist A B ≤ d ∧ dist A C ≤ d ∧ dist A D ≤ d ∧ dist B C ≤ d ∧ dist B D ≤ d ∧ dist C D ≤ d

theorem main :
    (∀ (d : ℝ) (A B C D : EuclideanSpace ℝ (Fin 2)),
        DiamLe A B C D d → quadArea A B C D ≤ d ^ 2 / 2) ∧
    (∀ d : ℝ, 0 < d → ∃ A B C D : EuclideanSpace ℝ (Fin 2),
        LeftTurn A B C ∧ LeftTurn B C D ∧ LeftTurn C D A ∧ LeftTurn D A B ∧
        DiamLe A B C D d ∧ dist A C = d ∧ quadArea A B C D = d ^ 2 / 2) ∧
    (∀ (d : ℝ) (A B C D : EuclideanSpace ℝ (Fin 2)), DiamLe A B C D d →
        quadArea A B C D = d ^ 2 / 2 →
        dist A C = d ∧ dist B D = d ∧ inner ℝ (C - A) (D - B) = 0) := by
  sorry

end OMA.S_arxiv_2202_09920
