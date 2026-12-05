import Mathlib

/-!
# Cramer-Rao type bound for mean absolute estimation error

Source: https://mathoverflow.net/questions/206987
Credit: @jaredwilder

READING CHOICES:
- The sample space Ω models n independent samples, with the joint likelihood
  probability measure μ at θ. The theorem is quantified over arbitrary Ω and μ,
  so any n or joint law can be substituted without changing the proof.
- θhat is the real-valued unbiased parameter estimator; score is the
  derivative of the joint log-likelihood at θ.
- The standard regularity and differentiation-of-unbiasedness step is stated
  as the score identity E[(θhat-θ) score]=1. This avoids presuming a specific
  differentiable density formalization that does not exist in Mathlib.
- The lower bound E|θhat-θ|≥1/K applies to every positive essential bound K
  on |score|, therefore to the essential supremum if it is finite.
- No boundedness of θhat, variance assumption, or density shape is imposed.
- For an unbounded likelihood score this theorem gives no positive bound:
  the source's hoped-for Ω(1/√n) rate does not follow from this inequality.
- This is an absolute-error bound, not the original squared-error CRLB.
-/

namespace OMA.S_mo_206987

universe u

theorem main :
  ∀ (Ω : Type u) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (θ : ℝ) (θhat score : Ω → ℝ),
    MeasureTheory.Integrable (fun ω => θhat ω - θ) μ →
    MeasureTheory.Integrable (fun ω => (θhat ω - θ) * score ω) μ →
    (∫ ω, (θhat ω - θ) * score ω ∂μ) = 1 →
    ∀ K : ℝ, 0 < K →
      (∀ᵐ ω ∂μ, |score ω| ≤ K) →
      1 / K ≤ ∫ ω, |θhat ω - θ| ∂μ := by
  sorry

end OMA.S_mo_206987
