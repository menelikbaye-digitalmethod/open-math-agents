import Mathlib

/-!
# Gaussian width alone does not control empirical deviations for general functions

Source: https://mathoverflow.net/questions/240397

The ordinary Gaussian width of a singleton is zero, while a bounded
one-Lipschitz clipped linear function has an empirical deviation at that
singleton even for one sample. The probability of error at most a tolerance
`δ` is at most `2δ` for `0 < δ < 1`. Bounded measurable functions can fail
even with arbitrarily small absolute Gaussian width. The indicator of
the rationals gives worst-case deviation one on every centered interval
of positive radius, since the optimizing parameter may depend on the sample.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OMA.S_mo_240397

noncomputable section

abbrev standard : Measure ℝ := gaussianReal 0 1

def clip (x : ℝ) : ℝ := min 1 (max (-1) x)

def rationalIndicator : ℝ → ℝ :=
  (Set.range ((↑) : ℚ → ℝ)).indicator (fun _ => 1)

def width (C : Set ℝ) : ℝ :=
  ∫ g, sSup ((fun y : ℝ => g * y) '' C) ∂standard

def absoluteWidth (C : Set ℝ) : ℝ :=
  ∫ g, sSup ((fun y : ℝ => |g * y|) '' C) ∂standard

def oneSampleDeviation (f : ℝ → ℝ) (a y : ℝ) : ℝ :=
  |f (a * y) - ∫ g, f (g * y) ∂standard|

theorem main :
    (LipschitzWith 1 clip ∧ (∀ x, |clip x| ≤ 1) ∧ width {1} = 0 ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        standard.real {a | oneSampleDeviation clip a 1 ≤ δ} ≤ 2 * δ) ∧
    (Measurable rationalIndicator ∧ (∀ x, 0 ≤ rationalIndicator x ∧ rationalIndicator x ≤ 1) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        let C := Set.Icc (-r) r
        width C = absoluteWidth C ∧
        absoluteWidth C = r * (∫ g, |g| ∂standard) ∧
        ∀ a : ℝ, IsGreatest ((fun y => oneSampleDeviation rationalIndicator a y) '' C) 1) := by
  sorry

end
end OMA.S_mo_240397
