import Mathlib

/-!
# Negative mean for the running minimum of a compound Poisson process

Source: https://mathoverflow.net/questions/278936
Credit: @harryxo

The source conjectures that the expectation of its random variable $Y(t)$ tends
to negative infinity as $t$ grows whenever the mean of the jump density is
negative.

Formalization notes:
* The jump law is a probability measure on the reals that is absolutely
  continuous with respect to Lebesgue measure, so it has a density. Integrability
  of the identity expresses a finite first moment.
* Conditional on `n` jumps, the increments have the product law. Applying the
  cutoff at `a` before each convolution and integrating the final value above
  `a` requires each partial sum, including the initial zero, to be at least
  `a`. The resulting tail is that of the minimum of the partial sums.
  The author's clarification in the comments identifies this running minimum.
* At nonnegative time `t` and positive rate `k`, the jump count has Poisson
  law of parameter `k * t`. The expectation integrates the conditional mean
  of the running minimum against this law.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OMA.S_mo_278936

/-- The position after the first `j` of the `n` jumps. -/
def position (n : ℕ) (increments : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < j then increments i else 0

/-- The minimum position up to and including the last jump. -/
noncomputable def pathMinimum (n : ℕ) (increments : Fin n → ℝ) : ℝ :=
  (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (position n increments)

/-- The running minimum averaged over increments and over the Poisson jump count. -/
noncomputable def expectedMinimum (μ : Measure ℝ) (rateTime : ℝ≥0) : ℝ :=
  ∫ n : ℕ, (∫ increments : Fin n → ℝ, pathMinimum n increments
    ∂(Measure.pi fun _ => μ)) ∂(poissonMeasure rateTime)

theorem main : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    μ ≪ (volume : Measure ℝ) → Integrable (fun x : ℝ => x) μ →
    (∫ x : ℝ, x ∂μ) < 0 → ∀ k : ℝ≥0, 0 < k →
      Tendsto (fun t : ℝ≥0 => expectedMinimum μ (k * t)) atTop atBot := by
  sorry

end OMA.S_mo_278936
