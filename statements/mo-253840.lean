import Mathlib

/-!
# Expectation over Pareto Sums
Source: https://mathoverflow.net/questions/253840
Credit: @jaredwilder

READING CHOICES:
- This formalizes the explicit pointwise two-sided bound in Answer 1.
- As in that answer, Y_i denotes X_i^(-alpha/2), so each Y_i is at least one.
- K is the number of samples and alpha is strictly positive, as in the question.
- This bound holds for every point of the probability space and therefore bounds the expectation as a consequence.
- No choice of probability distribution is needed for the pointwise bound; in particular, it applies to the asked uniform sample.
- The real exponent alpha/2 is interpreted as Mathlib real power.
- The expression and lower bound have precisely the source's k+1 exponent and sum shifted by 1.
-/

namespace OMA.S_mo_253840

noncomputable def f (k : ℕ) (alpha : ℝ) (y : Fin k → ℝ) : ℝ :=
  1 / (1 + (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2)) ^ (k + 1)

noncomputable def lower (k : ℕ) (alpha : ℝ) : ℝ :=
  1 / (1 + (1 / (1 + (k : ℝ))) ^ (alpha / 2)) ^ (k + 1)

/-- The answer's universal bound on the Pareto-sum integrand. -/
theorem main :
    ∀ (k : ℕ) (alpha : ℝ) (y : Fin k → ℝ),
      0 < alpha → (∀ i, 1 ≤ y i) →
      lower k alpha ≤ f k alpha y ∧ f k alpha y ≤ 1 := by
  sorry

end OMA.S_mo_253840
