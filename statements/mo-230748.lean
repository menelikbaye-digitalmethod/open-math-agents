import Mathlib

namespace OMA.S_mo_230748

/-- The differential equation f = y² fₓₓ + x² fᵧᵧ has no nonzero real
polynomial solution of total degree at most two. For the quadratic ansatz
below, its right-hand side is exactly 2d y² + 2f x².

Source: https://mathoverflow.net/questions/230748
Formalization: The quadratic-ansatz coefficient obstruction, expressed as
an identity between the explicit polynomial and its computed operator. -/
theorem main : ∀ a b c d e f : ℝ,
    (∀ x y : ℝ, a+b*x+c*y+d*x^2+e*x*y+f*y^2 = 2*d*y^2+2*f*x^2) →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  sorry

end OMA.S_mo_230748