import Mathlib

/-!
# Gaussian normalization of the powered change-of-measure density

Martin Eigel and Nando Hegemann, *On the convergence of adaptive Galerkin FEM
for parametric PDEs with lognormal coefficients*, the univariate Gaussian
density calculation in the proof of Lemma 4.1.
https://arxiv.org/abs/2302.02839

For each Gaussian parameter, raising the density ratio to α and multiplying
by the standard Gaussian density gives a Gaussian after normalization.
The new standard deviation is σ divided by the square root of
α + (1 − α) σ², which must be positive for the resulting density to normalize.
-/

namespace OMA.S_arxiv_2302_02839

noncomputable def densityRatio (σ y : ℝ) : ℝ :=
  (1 / σ) * Real.exp ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2)

noncomputable def adjustedSD (σ α : ℝ) : ℝ :=
  σ / Real.sqrt (α + (1 - α) * σ ^ 2)

theorem main : ∀ σ α : ℝ, 1 ≤ σ → 0 ≤ α → 0 < α + (1 - α) * σ ^ 2 →
    ∀ y : ℝ,
      (σ ^ α / adjustedSD σ α) * densityRatio σ y ^ α *
        ProbabilityTheory.gaussianPDFReal 0 1 y =
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (adjustedSD σ α ^ 2)) y := by
  sorry

end OMA.S_arxiv_2302_02839
