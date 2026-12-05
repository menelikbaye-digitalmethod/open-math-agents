import Mathlib

/-! Source: https://mathoverflow.net/questions/251013 -/

namespace OMA.S_mo_251013

/-- On the real right-hand neighborhood of 1, the argument of the outer
logarithm on the proposed right-hand side is negative. Thus the displayed
real logarithm does not define a function there to differentiate at 1. -/
theorem main :
    ∀ s : ℝ, 1 < s → s < 2 →
      Real.log (s - 1) * (riemannZeta (s : ℂ)).re < 0 := by sorry

end OMA.S_mo_251013
