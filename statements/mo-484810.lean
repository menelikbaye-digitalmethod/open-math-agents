import Mathlib

/-! Source: https://mathoverflow.net/questions/484810 -/

namespace OMA.S_mo_484810

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- An explicit Dirichlet convolution factorization for any multiplicative
coefficient function, in particular the symmetric-power L-function coefficients. -/
theorem main : ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
    ∃ g h : ArithmeticFunction ℂ, g.IsMultiplicative ∧ h.IsMultiplicative ∧
      g = (ζ : ArithmeticFunction ℂ) ∧ f = g * h ∧
      ∀ n, h n = ∑ ab ∈ n.divisorsAntidiagonal, (μ ab.1 : ℂ) * f ab.2 := by sorry

end OMA.S_mo_484810
