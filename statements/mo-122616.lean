import Mathlib

/-!
The question asks whether integer GCD is in NC (fast in parallel). This file states the identity
that the extended Euclidean algorithm computes: Bézout's identity, gcd(a, b) = a·x + b·y for some
integers x, y.

Source: https://mathoverflow.net/questions/122616
-/

namespace OMA.S_mo_122616

/-- Bézout's identity for natural numbers. -/
theorem main : ∀ a b : ℕ, ∃ x y : ℤ, (Nat.gcd a b : ℤ) = a * x + b * y := by
  sorry

end OMA.S_mo_122616
