import Mathlib

/-!
# Sophomore's dream, sine, and the golden ratio

Source: https://mathoverflow.net/questions/396909
Credit: @jarrettbranch

The question proposes the inequality *`∫_0^∞ sin(x^{-x}) dx < φ = (1 + √5)/2`* and asks how to show
it (numerically the integral is `≈ 1.61222`).

Conventions:
* `x^{-x}` is `Real.rpow x (-x)`; the integral is the Lebesgue integral over `(0, ∞)` (the integrand
  is bounded and decays faster than any exponential).
* `main` states the inequality.
-/

namespace OMA.S_mo_396909

/-- The inequality of mo-396909. -/
theorem main : ∫ x in Set.Ioi (0 : ℝ), Real.sin (x ^ (-x)) < (1 + Real.sqrt 5) / 2 := by
  sorry

end OMA.S_mo_396909
