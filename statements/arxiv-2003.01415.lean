import Mathlib

/-!
# Uniform bound for two soft cost transforms

Arthur Mensch and Gabriel Peyré, *Online Sinkhorn: Optimal Transport distances
from sample streams*, Appendix A.2, the supremum norm bound in the proof of
Proposition 1. https://arxiv.org/abs/2003.01415

The composition of the two probability-weighted soft cost transforms in
equation (3) has supremum norm at most the initial supremum norm plus twice
the maximum of the nonnegative cost. The conclusion gives the equivalent
pointwise form of this uniform bound.
-/

namespace OMA.S_arxiv_2003_01415

open MeasureTheory Set

noncomputable def softTransform {X : Type*} [MeasurableSpace X]
    (c : X × X → ℝ) (μ : Measure X) (f : X → ℝ) (x : X) : ℝ :=
  -Real.log (∫ y, Real.exp (f y - c (x, y)) ∂μ)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (c : C(X × X, ℝ)) (_ : ∀ x, 0 ≤ c x) (μ ν : Measure X)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : C(X, ℝ)) (x : X),
      |softTransform c ν (softTransform c μ f) x| ≤ ‖f‖ + 2 * sSup (range c) := by
  sorry

end OMA.S_arxiv_2003_01415
