import Mathlib

/-!
The question compares the Witten zeta function of a Lie group with the Riemann zeta function. For
SU(2) the Witten zeta function is ζ itself, and its classical special value is stated here:
ζ(2) = π²/6.

Source: https://mathoverflow.net/questions/314216
-/

namespace OMA.S_mo_314216

/-- ζ(2) = π²/6. -/
theorem main : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  sorry

end OMA.S_mo_314216
