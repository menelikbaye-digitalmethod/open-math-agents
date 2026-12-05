import Mathlib

/-!
# OEIS A220781: transcendence of `(log 2)^(log 2)`

Source: https://oeis.org/A220781
Credit: Sudharsan Rajendiran

A220781 is the decimal expansion of `(log 2)^(log 2)`. The entry notes that a weak form of
Schanuel's conjecture implies that `(log 2)^(log 2)` is transcendental (Marques and Sondow, 2012);
`main` states that `(log 2)^(log 2)` is transcendental.

Conventions: `log` is the natural logarithm `Real.log`, and the power is the real power `rpow`
(the base `log 2` is positive).
-/

namespace OMA.S_oeis_a220781

/-- `(log 2)^(log 2)` is transcendental. -/
theorem main : Transcendental ℚ (Real.log 2 ^ Real.log 2) := by
  sorry

end OMA.S_oeis_a220781
