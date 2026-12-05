import Mathlib

/-!
# Parent-law identification from regression on an order statistic

Source: https://arxiv.org/abs/1903.08047, Section 4 and equation (3).

The question already includes the overlapping samples `{1}` and `{1, 2, 3}`
and the regression of `X₁` on the sample median. In this case the three
weights in equation (3) are all `1/3`. The conditional means of the minimum
and maximum are the lower and upper truncated parent means, respectively.
Consequently the analytic median regression below is exactly that case of
the paper's regression. The two parent laws have the same bounded interval
support and are represented in a common increasing coordinate.
-/

namespace OMA.S_arxiv_1903_08047

open Set MeasureTheory
open scoped Interval

noncomputable section

abbrev parameterDomain := Icc (-1 : ℝ) 1
abbrev parameterInterior := Ioo (-1 : ℝ) 1

/-- A differentiable increasing coordinate for the common support `[-1, 1]`. -/
structure Coordinate where
  value : ℝ → ℝ
  continuous : ContinuousOn value parameterDomain
  monotone : StrictMonoOn value parameterDomain
  left : value (-1) = -1
  right : value 1 = 1
  derivative_pos : ∀ u ∈ parameterInterior, 0 < deriv value u

/-- The parameter has density `weight / 2` on `[-1, 1]`. -/
structure ParentDensity where
  weight : ℝ → ℝ
  continuous : ContinuousOn weight parameterDomain
  positive : ∀ u ∈ parameterInterior, 0 < weight u
  mass : (∫ u in (-1 : ℝ)..1, weight u) = 2

/-- The parent CDF evaluated at the observation corresponding to parameter `u`. -/
def cumulativeAt (P : ParentDensity) (u : ℝ) : ℝ :=
  (∫ v in (-1 : ℝ)..u, P.weight v) / 2

/-- Regression of the first observation on the median of three independent
observations from this law. Given the median, the first observation has equal
chance to be the median or to have the parent law truncated below or above it. -/
def medianRegression (C : Coordinate) (P : ParentDensity) (u : ℝ) : ℝ :=
  (C.value u +
    (∫ v in (-1 : ℝ)..u, C.value v * P.weight v) / (∫ v in (-1 : ℝ)..u, P.weight v) +
    (∫ v in u..(1 : ℝ), C.value v * P.weight v) / (∫ v in u..(1 : ℝ), P.weight v)) / 3

def MedianRegressionIdentifiesParent : Prop :=
  ∀ (C : Coordinate) (P Q : ParentDensity),
    (∀ u ∈ parameterInterior, medianRegression C P u = medianRegression C Q u) →
    ∀ u ∈ parameterDomain, cumulativeAt P u = cumulativeAt Q u

theorem main : MedianRegressionIdentifiesParent := by sorry

end

end OMA.S_arxiv_1903_08047
