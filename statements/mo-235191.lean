import Mathlib

/-!
# Weak type (1,1) for the infinite-dimensional Ornstein–Uhlenbeck maximal operator

Source: https://mathoverflow.net/questions/235191

The standard Gaussian sequence space models countably many independent standard normal
coordinates. For nonnegative integrable functions the Mehler averages are nonnegative, so
the maximal function is the supremum of these averages over rational correlation parameters
in the closed unit interval. The countable set of parameters specifies the separable version
of the maximal operator.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_235191

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- The countable product of standard normal laws. -/
noncomputable def standardGaussian : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ => gaussianReal 0 1

/-- The maximal Mehler average of a nonnegative function. -/
noncomputable def mehlerMaximal (f : (ℕ → ℝ) → ℝ≥0∞) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ⨆ r : Set.Icc (0 : ℚ) 1,
    ∫⁻ y, f (fun i => (r.val : ℝ) * x i + Real.sqrt (1 - (r.val : ℝ) ^ 2) * y i)
      ∂standardGaussian

theorem main :
    ∃ C : ℝ≥0, ∀ (f : (ℕ → ℝ) → ℝ≥0∞),
      Measurable f → (∫⁻ x, f x ∂standardGaussian) < ⊤ →
      ∀ a : ℝ≥0, 0 < a →
        (a : ℝ≥0∞) * standardGaussian {x | (a : ℝ≥0∞) < mehlerMaximal f x} ≤
          (C : ℝ≥0∞) * ∫⁻ x, f x ∂standardGaussian := by
  sorry

end OMA.S_mo_235191
