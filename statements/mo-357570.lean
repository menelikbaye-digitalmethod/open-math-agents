import Mathlib

/-!
# The Gaussian integral

The question asks for a formula for fractional moments of a multivariate normal distribution, noting
that the univariate case is known. Formalized here: the normalizing integral those formulas start from:
`∫ e^(-x²) dx = √π` over the real line.

Source: https://mathoverflow.net/questions/357570
-/

namespace OMA.S_mo_357570

theorem main : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
  sorry

end OMA.S_mo_357570
