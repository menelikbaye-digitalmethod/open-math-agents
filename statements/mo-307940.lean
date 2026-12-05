import Mathlib

/-!
The question asks for a more symmetric packing of 27 boxes of sides a, b, c into a cube of side
a + b + c, the packing that gives a geometric proof of the n = 3 case of the AM-GM inequality
(a₁ + ⋯ + aₙ)ⁿ ≥ nⁿ a₁⋯aₙ. This file states that case: 27abc ≤ (a + b + c)³ for a, b, c ≥ 0.

Source: https://mathoverflow.net/questions/307940
-/

namespace OMA.S_mo_307940

/-- The n = 3 case of AM-GM: 27abc ≤ (a + b + c)³ for nonnegative reals a, b, c. -/
theorem main : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  sorry

end OMA.S_mo_307940
