import Mathlib

/-!
The question asks whether the prime number theorem can be used to prove that the Riemann zeta
function has no zeros on the line Re s = 1. This file states that non-vanishing: ζ(s) ≠ 0 for every
s ≠ 1 with Re s ≥ 1.

Source: https://mathoverflow.net/questions/378574
-/

namespace OMA.S_mo_378574

/-- ζ(s) ≠ 0 for Re s ≥ 1, s ≠ 1. -/
theorem main : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  sorry

end OMA.S_mo_378574
