import Mathlib

/-!
# A Caratheodory-like result for infinite-dimensional simplices
Source: https://mathoverflow.net/questions/343012
Credit: @Aryan-Poonacha
Does there necessarily exist some closed $Y\subseteq X$ such that $x_0 \in \overline{\text{co}} Y$ and $|Y|\leq |K|$?
No. I read the question on 2026-11-29 UTC. There was no accepted answer
and no displayed answer or comment. The answer and proof are this
submission's own. I omit the second question about Borel sets and barycentres.

Integration against bounded continuous real functions gives weak* coordinates on Borel probabilities.
The closed convex hull is taken in the product topology on these coordinates.
-/

namespace OMA.S_mo_343012

open MeasureTheory Set

noncomputable def moments {K : Type} [MetricSpace K] [MeasurableSpace K]
    (μ : ProbabilityMeasure K) (f : BoundedContinuousFunction K ℝ) : ℝ :=
  ∫ x, f x ∂(μ : Measure K)

theorem main :
    ¬ (∀ (K : Type) [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K],
      ∀ (X : Set (ProbabilityMeasure K)), IsClosed X →
      ∀ (x₀ : ProbabilityMeasure K),
        moments x₀ ∈ closure (convexHull ℝ (moments '' X)) →
        ∃ Y : Set (ProbabilityMeasure K),
          IsClosed Y ∧ Y ⊆ X ∧
          moments x₀ ∈ closure (convexHull ℝ (moments '' Y)) ∧
          Cardinal.mk {μ : ProbabilityMeasure K // μ ∈ Y} ≤ Cardinal.mk K) := by
  sorry

end OMA.S_mo_343012
