import Mathlib

/-!
# On strict sub-Gaussianity, optimal proxy variance and symmetry for bounded random variables

Source: https://arxiv.org/abs/1901.09188
Credit: @marcusbuffett

Julyan Arbel, Olivier Marchal and Hien D. Nguyen, Proposition 1.2: symmetry of a bounded random
variable is neither a sufficient nor a necessary condition for strict sub-Gaussianity.

Conventions of the paper (Section 1): a real random variable X with mean m and variance v is
sub-Gaussian with proxy variance s when E exp(t (X - m)) is at most exp(s t^2 / 2) for every
real t, and it is strictly sub-Gaussian when this holds with s = v, the smallest possible proxy
variance. X is symmetric when X and 2 m - X have the same distribution.

A random variable enters only through its law, so we quantify over Borel probability measures
on the real line, with Mathlib's `ProbabilityTheory.HasSubgaussianMGF` for the centred variable
and `ProbabilityTheory.variance` for the variance. Bounded means almost surely bounded.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_arxiv_1901_09188

/-- The law `μ` is almost surely bounded. -/
def IsBoundedLaw (μ : Measure ℝ) : Prop := ∃ C : ℝ, ∀ᵐ x ∂μ, |x| ≤ C

/-- The law `μ` is symmetric about its mean `m`: `X` and `2 m - X` have the same law. -/
def IsSymmetricLaw (μ : Measure ℝ) : Prop :=
  μ.map (fun x => 2 * (∫ y, y ∂μ) - x) = μ

/-- Strict sub-Gaussianity: the centred variable is sub-Gaussian with proxy variance equal to
the variance. -/
def IsStrictlySubGaussian (μ : Measure ℝ) : Prop :=
  HasSubgaussianMGF (fun x => x - ∫ y, y ∂μ) (variance id μ).toNNReal μ

/-- Proposition 1.2: among bounded random variables, symmetry is neither sufficient nor necessary
for strict sub-Gaussianity. -/
theorem main :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBoundedLaw μ ∧ IsSymmetricLaw μ ∧
        ¬ IsStrictlySubGaussian μ) ∧
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsBoundedLaw μ ∧ ¬ IsSymmetricLaw μ ∧
        IsStrictlySubGaussian μ) := by
  sorry

end OMA.S_arxiv_1901_09188
