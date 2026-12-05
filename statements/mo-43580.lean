import Mathlib

/-!
The question asks for a Barban–Davenport–Halberstam theorem without the von Mangoldt weights.
This file states the basic identity that ties those weights to the logarithm:
Σ_{d ∣ n} Λ(d) = log n.

Source: https://mathoverflow.net/questions/43580
-/

namespace OMA.S_mo_43580

/-- The divisor sum of the von Mangoldt function is the logarithm. -/
theorem main : ∀ n : ℕ, ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d = Real.log n := by
  sorry

end OMA.S_mo_43580
