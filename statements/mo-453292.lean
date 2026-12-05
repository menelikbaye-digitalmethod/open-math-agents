import Mathlib

/-!
# Inequality involving convolution roots

Source: NancyBoy, MathOverflow question 453292, CC BY-SA 4.0.
https://mathoverflow.net/questions/453292/inequality-involving-convolution-roots

The parameter σ is the standard deviation of a centered Gaussian. The question
specifies the unique zeros of the second derivative, its Gaussian convolution,
and the Gaussian smoothing error. We take those descriptions as hypotheses.
Pointwise integrability makes explicit the source's proviso that the
convolutions be well defined.
-/

open MeasureTheory ProbabilityTheory
open scoped ContDiff

namespace OMA.S_mo_453292

/-- The density of the centered Gaussian with standard deviation σ, at x − y. -/
noncomputable def kernel (σ x y : ℝ) : ℝ :=
  gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) (x - y)

/-- Gaussian convolution with respect to Lebesgue measure on the real line. -/
noncomputable def smooth (σ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, kernel σ x y * g y

/-- The convolution integral exists at each x. -/
def convolvable (σ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, Integrable (fun y : ℝ => kernel σ x y * g y)

/-- The zero set of g is exactly the singleton {a}. -/
def soleZero (g : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x : ℝ, g x = 0 ↔ x = a

/-- The proposed ordering of the two Gaussian convolution roots. -/
theorem main :
    ∀ (f : ℝ → ℝ) (σ x₁ x₂ : ℝ), 0 < σ → ContDiff ℝ ∞ f → Monotone f →
      StrictConvexOn ℝ (Set.Iio 0) f → StrictConcaveOn ℝ (Set.Ioi 0) f →
      convolvable σ f → convolvable σ (deriv (deriv f)) →
      soleZero (deriv (deriv f)) 0 → soleZero (smooth σ (deriv (deriv f))) x₁ →
      soleZero (fun x => smooth σ f x - f x) x₂ →
      min 0 x₁ ≤ x₂ ∧ x₂ ≤ max 0 x₁ := by
  sorry

end OMA.S_mo_453292
