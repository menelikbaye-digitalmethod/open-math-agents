import Mathlib

/-!
The question asks for the moments of normalized multivariate Gaussians through Wick's (Isserlis')
theorem. This file states the first two moments those formulas start from: the real Gaussian
distribution N(μ, v) has mean μ and variance v.

Source: https://mathoverflow.net/questions/475124
-/

namespace OMA.S_mo_475124

/-- The mean and variance of a real Gaussian. -/
theorem main : ∀ (μ : ℝ) (v : NNReal), ∫ x, x ∂(ProbabilityTheory.gaussianReal μ v) = μ ∧
    ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal μ v) = (v : ℝ) := by
  sorry

end OMA.S_mo_475124
