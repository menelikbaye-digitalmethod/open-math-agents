import Mathlib

/-! # How to fit a set of parametrized data to a parametrized distribution?
https://mathoverflow.net/questions/410318 -/

namespace OMA.S_mo_410318
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The marginal Gaussian fitting hypotheses do not identify the parameter.
Even with distinct, time-varying candidate variance profiles, the same full law of the raw
observations can satisfy the prescribed Gaussian marginals at both candidates.
The worst-case probability of error is at least one half even for an estimator
with access to the entire time series of observations. -/
theorem main :
    ∃ (P : Bool → Measure (Bool × ℕ → ℝ))
      (d : Bool → (Bool × ℕ → ℝ) → ℕ → ℝ)
      (Q : Bool → ℕ → ℝ≥0),
      (∀ a, IsProbabilityMeasure (P a)) ∧
      (∀ a i, Measurable (fun x => d a x i)) ∧
      (∀ a i, 0 < Q a i) ∧ (∀ a, StrictMono (Q a)) ∧
      (∀ i, Q false i ≠ Q true i) ∧
      (∀ a i, Measure.map (fun x => d a x i) (P a) = gaussianReal 0 (Q a i)) ∧
      P false = P true ∧
      ∀ T : (Bool × ℕ → ℝ) → Bool, Measurable T →
        ∃ a, (1 / 2 : ℝ≥0∞) ≤ P a {x | T x ≠ a} := by sorry

end OMA.S_mo_410318
