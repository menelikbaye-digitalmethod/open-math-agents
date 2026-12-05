import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Have you seen this one parameter family of distributions before?

Source: https://mathoverflow.net/questions/125500
Credit: @yhay81

For `λ > 0` the question defines the measure `ν_λ` on `(0, ∞)` with density

  `f_λ(x) = (4√2 / (λ√π)) e^(-λ²/2) sinh(2λx) x e^(-2x²)`, `x > 0`,

and calls the `ν_λ` a one-parameter family of distributions. Stated here: for every `λ > 0`
this is indeed a probability density on `(0, ∞)`, that is, `f_λ ≥ 0` there and
`∫_(0,∞) f_λ = 1` (the integral is the Bochner integral, which also requires integrability
to be meaningful, so integrability on `(0, ∞)` is stated as well).

Not stated here: the question's other facts (`ν_λ` is the law of
`max_{0 ≤ s ≤ 1} B^λ(s) - B^λ(1)/2` for a Brownian motion with drift `λ`, its limits as
`λ → 0` and `λ → ∞`), and the request to identify the family.
-/

namespace OMA.S_mo_125500

open Real MeasureTheory

/-- The density `f_λ` of the question. -/
noncomputable def f (l x : ℝ) : ℝ :=
  4 * √2 / (l * √π) * exp (-(1 / 2) * l ^ 2) * sinh (2 * l * x) * x * exp (-2 * x ^ 2)

theorem main :
    ∀ l : ℝ, 0 < l →
      (∀ x : ℝ, 0 < x → 0 ≤ f l x) ∧ IntegrableOn (f l) (Set.Ioi 0) ∧
        ∫ x in Set.Ioi (0 : ℝ), f l x = 1 := by
  sorry

end OMA.S_mo_125500
