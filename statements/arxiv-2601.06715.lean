import Mathlib

/-!
# Pointwise mean squared error of the Gaussian density estimator

Yifeng Yu and Lu Yu, *Diffusion Models with Heavy-Tailed Targets: Score Estimation
and Sampling Guarantees*, Proposition 12 and its proof in Appendix A.1.
https://arxiv.org/abs/2601.06715

The observations are independent draws from the target law, represented by the
finite product measure. The smoothed density is the integral of the Gaussian
kernel against that law, and the estimator averages the same kernel over the sample.
-/

open MeasureTheory

namespace OMA.S_arxiv_2601_06715

noncomputable def gaussianNormalizer (d : ℕ) (t : ℝ) : ℝ :=
  (2 * Real.pi * t) ^ ((d : ℝ) / 2)

noncomputable def gaussianKernel (d : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖z‖ ^ 2 / (2 * t)) / gaussianNormalizer d t

theorem main :
    ∀ (d n : ℕ) (hn : 0 < n) (t : ℝ) (ht : 0 < t)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
      (x : EuclideanSpace ℝ (Fin d)),
      let p := ∫ y, gaussianKernel d t (y - x) ∂μ
      let estimate := fun sample : Fin n → EuclideanSpace ℝ (Fin d) =>
        (n : ℝ)⁻¹ * ∑ i, gaussianKernel d t (sample i - x)
      (∫ sample, (estimate sample - p) ^ 2 ∂(Measure.pi fun _ : Fin n => μ)) ≤
        p / ((n : ℝ) * gaussianNormalizer d t) := by
  sorry

end OMA.S_arxiv_2601_06715
