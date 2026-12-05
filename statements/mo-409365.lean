import Mathlib

/-!
# Finding elements in a real extension of `ℚ` that are close to some number in `ℝ`

Source: https://mathoverflow.net/questions/409365
Credit: @yhay81

The question asks for an algorithm that recovers rational coefficients of numerically known
elements of a real extension of `ℚ`, with the concrete example
`E = ℚ(cos(π/21), cos(5π/21), cos(11π/21), cos(13π/21), cos(17π/21), cos(19π/21))`.
Along the way it notes that
`cos(π/21) + cos(5π/21) + cos(11π/21) + cos(13π/21) + cos(17π/21) + cos(19π/21) = -1/2`,
"so only six coefficients are required".

Stated here: that identity.

Not stated here: the question about algorithms (integer relation algorithms such as LLL, as the
comments explain), which is not a precise mathematical claim.
-/

namespace OMA.S_mo_409365

/-- `cos(π/21) + cos(5π/21) + cos(11π/21) + cos(13π/21) + cos(17π/21) + cos(19π/21) = -1/2`. -/
theorem main :
    Real.cos (Real.pi / 21) + Real.cos (5 * Real.pi / 21) + Real.cos (11 * Real.pi / 21) +
      Real.cos (13 * Real.pi / 21) + Real.cos (17 * Real.pi / 21) +
      Real.cos (19 * Real.pi / 21) = -1 / 2 := by
  sorry

end OMA.S_mo_409365
