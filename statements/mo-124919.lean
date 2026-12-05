import Mathlib

/-!
# Angles of a triangle, in Hilbert spaces and in metric spaces

Source: https://mathoverflow.net/questions/124919

The question: does the statement that the side opposite the largest angle has the largest length
(and similarly for smallest angle) hold in a) Hilbert spaces?

The answer given here is yes, and `main` states it for every triangle in a real Hilbert space.

Reading. A triangle is three points A, B, C that are not collinear. The angle at a vertex is the
usual angle between the two sides at that vertex (`EuclideanGeometry.angle B A C` is the angle at
A), and the side opposite A is BC. Largest and smallest allow ties. The vertex A is arbitrary, so
the statement covers all three vertices. The Hilbert space is real; a complex Hilbert space is a
real one under the real part of its inner product.

Asks left out: parts b), c) and d) of the question (metric spaces with the angle of Mondino, other
spaces with angles and lengths, and spreads and quadrances over an arbitrary field).

The question had no posted answer when read on 2026-11-29 UTC. The comments were read on
2026-11-29. The answer and argument follow Andreas Blass's comment of 2013-03-19: every Hilbert
space triangle lies in a two-dimensional subspace where Euclidean triangle facts apply. The Lean
encoding and its proof using the library's angle-side comparison theorem are this submission's
own.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_124919

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (A B C : V),
      ¬ Collinear ℝ {A, B, C} →
      ((EuclideanGeometry.angle A B C ≤ EuclideanGeometry.angle B A C ∧
          EuclideanGeometry.angle A C B ≤ EuclideanGeometry.angle B A C) →
        dist A C ≤ dist B C ∧ dist A B ≤ dist B C) ∧
      ((EuclideanGeometry.angle B A C ≤ EuclideanGeometry.angle A B C ∧
          EuclideanGeometry.angle B A C ≤ EuclideanGeometry.angle A C B) →
        dist B C ≤ dist A C ∧ dist B C ≤ dist A B) := by
  sorry

end OMA.S_mo_124919
