import Mathlib

/-!
The question asks how rare provably transcendental real numbers are. This file states the two
classical facts behind it: the real numbers algebraic over ℤ form a countable set, so almost all
reals are transcendental, and Liouville's number Σ_{k ≥ 0} 10^(−k!) is transcendental.

Source: https://mathoverflow.net/questions/59638
-/

namespace OMA.S_mo_59638

/-- Real algebraic numbers are countable, and Liouville's number is transcendental. -/
theorem main : {x : ℝ | IsAlgebraic ℤ x}.Countable ∧ Transcendental ℤ (liouvilleNumber 10) := by
  sorry

end OMA.S_mo_59638
