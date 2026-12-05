import Mathlib

/-!
# Comparing Hausdorff covering costs at different exponents

Clayton Barnes, Krzysztof Burdzy, Alex Forney, Zach Dingels, Xiyi Yan, and Ran Zhao,
*Hausdorff Dimension of the Brownian Earthworm (WXML Winter 2017 Report)*,
the bound and its limiting consequence immediately after Definition 2.
https://arxiv.org/abs/2207.11625

At a diameter cutoff δ in (0,1), increasing the exponent from s to t
reduces the infimal covering cost by at least the factor δ^(t−s).
In the limit, finite s-dimensional Hausdorff measure implies zero
t-dimensional Hausdorff measure.
-/

open scoped ENNReal
open MeasureTheory Metric

namespace OMA.S_arxiv_2207_11625

noncomputable def cutoffCost {n : ℕ} (s : ℝ) (δ : ℝ≥0∞) :
    OuterMeasure (EuclideanSpace ℝ (Fin n)) :=
  OuterMeasure.boundedBy fun U => if ediam U < δ then ediam U ^ s else ∞

theorem main : ∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (s t : ℝ) (_ : 0 ≤ s) (_ : s < t),
    (∀ δ : ℝ≥0∞, 0 < δ → δ < 1 →
      cutoffCost t δ A ≤ δ ^ (t - s) * cutoffCost s δ A) ∧
    (Measure.hausdorffMeasure s A ≠ ∞ → Measure.hausdorffMeasure t A = 0) := by
  sorry

end OMA.S_arxiv_2207_11625
