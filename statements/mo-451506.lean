import Mathlib

/-!
The question asks about the complexity of arithmetic on continued fractions given term by term. This
file states the classical dichotomy those algorithms must handle: the continued fraction expansion of
a real number v terminates exactly when v is rational.

Source: https://mathoverflow.net/questions/451506
-/

namespace OMA.S_mo_451506

/-- A continued fraction expansion terminates iff the number is rational. -/
theorem main : ∀ v : ℝ, (GenContFract.of v).Terminates ↔ ∃ q : ℚ, v = (q : ℝ) := by
  sorry

end OMA.S_mo_451506
