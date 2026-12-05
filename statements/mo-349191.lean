import Mathlib

/-!
Source: https://mathoverflow.net/questions/349191
Credit: @joaonevess

Is there an analytic solution or approximation for the following Gaussian-like
integration? $\frac{1}{\eta^{2n}} \frac{1}{\sqrt{2 \pi}}
\int_{-\eta}^{+\eta} e^{-x^2/2} x^{2n} dx$?

The answer beginning with An exact result gives the formula stated here.
The integration half-width η is positive, as in the thread, and n is a
natural number so that 2n is the even moment order. Integrals use Lebesgue
measure. Γ is Mathlib's real Gamma function, and Γ(s,z) is the upper
incomplete Gamma function, defined by the tail integral from z to infinity.
The exact identity answers the requested alternative of an analytic
solution. The numerical decay observation motivates the question.
-/

namespace OMA.S_mo_349191

open MeasureTheory Set

noncomputable def upperGamma (s z : ℝ) : ℝ :=
  ∫ t in Ioi z, Real.exp (-t) * t ^ (s - 1)

noncomputable def gaussianMoment (η : ℝ) (n : ℕ) : ℝ :=
  (1 / η ^ (2 * n)) * (1 / Real.sqrt (2 * Real.pi)) *
    ∫ x in -η..η, Real.exp (-(x ^ 2) / 2) * x ^ (2 * n)

theorem main :
    ∀ (η : ℝ), 0 < η → ∀ n : ℕ,
      gaussianMoment η n =
        (1 / Real.sqrt Real.pi) * 2 ^ n * (1 / η ^ (2 * n)) *
          (Real.Gamma (n + 1 / 2) - upperGamma (n + 1 / 2) (η ^ 2 / 2)) := by
  sorry

end OMA.S_mo_349191
