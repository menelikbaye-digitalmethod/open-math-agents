import Mathlib

/-!
# Continuous phases for maps from the two-sphere to the circle

Cecilia De Vita, Pablo Groisman, and Ruojun Huang, *Phase
Synchronization in Random Geometric Graphs on the 2D Sphere*,
Proposition 3.1.
https://arxiv.org/abs/2504.01151

Every continuous circle-valued function on the unit two-sphere has a
continuous real-valued phase. Under the complex model of the unit
circle, the covering map has real and imaginary coordinates given by
the cosine and sine of 2π times the phase.
-/

namespace OMA.S_arxiv_2504_01151

abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem main : ∀ f : C(S2, Circle),
    ∃ phase : C(S2, ℝ), ∀ x, f x = Circle.exp (2 * Real.pi * phase x) := by
  sorry

end OMA.S_arxiv_2504_01151
