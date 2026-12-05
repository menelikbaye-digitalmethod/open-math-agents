import Mathlib

/-!
# Moment bounds for a normalized upper partial first moment

Source: https://mathoverflow.net/questions/163465
Credit: @strickvl

The probability measure is the law of the nonnegative random variable. For a
density p, its upper partial first moment is the integral of x p(x) from t to
infinity. The bounds use only the mean and second moments about chosen centers.
-/

namespace OMA.S_mo_163465

open MeasureTheory

noncomputable def mean (P : Measure ℝ) : ℝ := ∫ x, x ∂P

noncomputable def secondAbout (P : Measure ℝ) (c : ℝ) : ℝ := ∫ x, (x-c)^2 ∂P

noncomputable def tailShare (P : Measure ℝ) (t : ℝ) : ℝ :=
  (∫ x in Set.Ici t, x ∂P) / mean P

theorem main : ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
    (∀ᵐ x ∂P, 0 ≤ x) → Integrable (fun x : ℝ => x) P →
    Integrable (fun x : ℝ => x^2) P → 0 < mean P → ∀ t : ℝ, 0 ≤ t →
    tailShare P t ∈ Set.Icc 0 1 ∧
    (∀ a : ℝ, 0 ≤ a → a < t →
      tailShare P t ≤ t * secondAbout P a / ((t-a)^2 * mean P)) ∧
    (∀ b : ℝ, t < b →
      1 - t * secondAbout P b / ((b-t)^2 * mean P) ≤ tailShare P t) := by
  sorry

end OMA.S_mo_163465
