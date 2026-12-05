import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Analysis.Normed.Group.Basic

namespace OMA.S_arxiv_1904_10858

open MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Integration against this measure computes the average over the indicated ball. -/
noncomputable def ballAverage (μ : Measure E) (r : ℝ) : Measure E :=
  (μ (Metric.ball 0 r))⁻¹ • μ.restrict (Metric.ball 0 r)

noncomputable def maximal (μ : Measure E) (p : ℝ) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  ⨆ r : Set.Ioi (0 : ℝ), (∫⁻ s, f (x - s) ^ p ∂ballAverage μ r) ^ (1 / p)

/-- Ramos, Lemma 2, for finite conjugate exponents and nonnegative data with measurable
maximal function. The kernels absorb the volume of their support balls and convolution
is written as an iterated integral. The kernels can have different radii and norm bounds. -/
theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSub₂ E]
    (μ : Measure E) {p q : ℝ}, p.HolderConjugate q →
    ∀ (f a b : E → ℝ≥0∞), Measurable f → Measurable (maximal μ p f) →
    Measurable a → Measurable b →
    ∀ (r₁ r₂ : Set.Ioi (0 : ℝ)) (c₁ c₂ : ℝ≥0∞),
    (∫⁻ s, a s ^ q ∂ballAverage μ r₁) ^ (1 / q) ≤ c₁ →
    (∫⁻ s, b s ^ q ∂ballAverage μ r₂) ^ (1 / q) ≤ c₂ →
    ∀ x : E,
      (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t
        ∂ballAverage μ r₂) ≤ c₁ * c₂ * maximal μ p (maximal μ p f) x := by sorry

end OMA.S_arxiv_1904_10858
