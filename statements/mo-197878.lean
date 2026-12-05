import Mathlib

/-!
# Erosion of an interval

For the one-dimensional polytope K = [0,L], and 0 ≤ r ≤ L/2,
the greatest distance from a point of K to the centers of radius-r
closed balls contained in K is r. We give the upper bound and a point
(the left endpoint) attaining it.

Source: https://mathoverflow.net/questions/197878
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_197878

theorem main : ∀ L r : ℝ, 0 ≤ r → 2*r ≤ L →
    (∀ x ∈ Set.Icc (0 : ℝ) L, ∃ y ∈ Set.Icc (0 : ℝ) L,
      Metric.closedBall y r ⊆ Set.Icc (0 : ℝ) L ∧ dist x y ≤ r) ∧
    (∀ y ∈ Set.Icc (0 : ℝ) L, Metric.closedBall y r ⊆ Set.Icc (0 : ℝ) L →
      r ≤ dist 0 y) := by sorry

end OMA.S_mo_197878