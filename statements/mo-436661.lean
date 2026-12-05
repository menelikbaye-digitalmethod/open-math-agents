import Mathlib

namespace OMA.S_mo_436661

/-- The identity in MathOverflow question 436661 equates the Euler–Mascheroni
constant with a combination of logarithmic derivatives of the Riemann zeta
function at `2`, `0`, and `-1`. We take the derivatives over `ℂ` and coerce
the real Euler–Mascheroni constant to `ℂ`. -/
theorem main :
    (Real.eulerMascheroniConstant : ℂ) =
      1 + logDeriv riemannZeta 2 - logDeriv riemannZeta 0 + logDeriv riemannZeta (-1) := by
  sorry

end OMA.S_mo_436661
