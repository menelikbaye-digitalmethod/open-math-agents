import Mathlib

/-!
The question asks how deep the unboundedness of 1/ζ on vertical lines is. This file states the
classical non-vanishing theorem that makes 1/ζ defined on the closed half-plane Re s ≥ 1, the key
input to the prime number theorem: ζ(s) ≠ 0 whenever Re s ≥ 1. (At the pole s = 1 the library uses
a regularized value, which is also nonzero.)

Source: https://mathoverflow.net/questions/150568
-/

namespace OMA.S_mo_150568

/-- ζ has no zeros with Re s ≥ 1. -/
theorem main : ∀ s : ℂ, 1 ≤ s.re → riemannZeta s ≠ 0 := by
  sorry

end OMA.S_mo_150568
