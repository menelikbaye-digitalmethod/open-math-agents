import Mathlib

/-!
# The Doeblin L² contraction on mean-zero functions

Matteo Tanzi and Giuseppe Tenaglia, *Stability of quasi-stationary
measures in high-dimensional products of mixing Markov chains*,
Section 6, the contraction bound proving (2.11) in Corollary 2.3.
https://arxiv.org/abs/2609.10178

The bound is stated in its kernel form, using the two marginal
normalizations (6.3) and (6.4). For a doubly stochastic transition
density bounded below by c, the squared L² norm contracts by
(1-c)² on mean-zero inputs, as in the final estimate of Section 6.
-/

open MeasureTheory

namespace OMA.S_arxiv_2609_10178

theorem main : ∀ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (R : X → X → ℝ) (c B : ℝ),
    0 < c → c < 1 → Measurable (Function.uncurry R) →
    (∀ u v, c ≤ R u v ∧ R u v ≤ B) →
    (∀ u, (∫ v, R u v ∂μ) = 1) →
    (∀ v, (∫ u, R u v ∂μ) = 1) →
    ∀ f : X → ℝ, Measurable f → Integrable f μ → Integrable (fun v => f v ^ 2) μ →
    (∫ v, f v ∂μ) = 0 →
    (∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ) ≤ (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by
  sorry

end OMA.S_arxiv_2609_10178
