import Mathlib

/-!
# The thin triangle fails lattice projection integrality

Sam Hopkins and Alexander Postnikov, *A positive formula for the
Ehrhart-like polynomials from root system chip-firing*, Example 2.8.
https://arxiv.org/abs/1803.08472

The quotient by the direction (1, 1) is identified with the
coordinate difference y minus x. The triangle meets six fibers
at integer differences, but only four of those fibers contain
a lattice point of the triangle.
-/

namespace OMA.S_arxiv_1803_08472

def vertices : Set (ℝ × ℝ) := {(0, 3), (1, 4), (2, 0)}

def triangle : Set (ℝ × ℝ) := convexHull ℝ vertices

theorem main :
    {d : ℤ | ∃ q ∈ triangle, q.2 - q.1 = (d : ℝ)} = Set.Icc (-2) 3 ∧
    {d : ℤ | ∃ x y : ℤ, ((x : ℝ), (y : ℝ)) ∈ triangle ∧ y - x = d} =
      {(-2 : ℤ), 1, 2, 3} := by
  sorry

end OMA.S_arxiv_1803_08472
