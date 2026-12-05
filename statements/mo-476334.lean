import Mathlib

/-!
The question asks for bounds on an expression equivalent to the Mertens function. This file states
the basic cancellation identity of the Möbius function behind such expressions: Σ_{d ∣ n} μ(d) = 0
for every n > 1.

Source: https://mathoverflow.net/questions/476334
-/

namespace OMA.S_mo_476334

/-- The divisor sum of the Möbius function vanishes for n > 1. -/
theorem main : ∀ n : ℕ, 1 < n → ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
  sorry

end OMA.S_mo_476334
