import Mathlib

/-!
The question asks when a linear combination of multiplicative functions is again multiplicative.
This file states the classical closure property of multiplicative functions under Dirichlet
convolution: the Dirichlet product of two multiplicative arithmetic functions is multiplicative.

Source: https://mathoverflow.net/questions/91718
-/

namespace OMA.S_mo_91718

/-- The Dirichlet product of multiplicative arithmetic functions is multiplicative. -/
theorem main : ∀ f g : ArithmeticFunction ℤ, f.IsMultiplicative → g.IsMultiplicative →
    (f * g).IsMultiplicative := by
  sorry

end OMA.S_mo_91718
