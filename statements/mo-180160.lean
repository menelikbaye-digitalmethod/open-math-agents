import Mathlib

namespace OMA.S_mo_180160

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

/-- The offspring probability generating function. -/
def offspring (n : ℕ) (p : I) (s : ℝ) : ℝ :=
  (1 - (p : ℝ) + (p : ℝ) * s)^n

/-- For binomial offspring, an exponential upper tail bound at every level.
The generating function is obtained by iterating the offspring generating
function, so the right side is computable by a one-dimensional recurrence. -/
theorem main :
    ∀ (n : ℕ) (p : I) (μ : ℕ → Measure ℕ),
      μ 0 = Measure.dirac 1 →
      (∀ i, μ (i + 1) = (μ i).bind (fun k => binomial (n * k) p)) →
      ∀ (i m : ℕ) (s : ℝ), 1 < s →
        μ i {k | m ≤ k} ≤ (ENNReal.ofReal ((offspring n p)^[i] s)) /
          ENNReal.ofReal (s^m) := by
  sorry

end OMA.S_mo_180160
