import Mathlib

/-!
The question asks which solutions the equation (x^n - 1)/(x - 1) = y^p has, with n > 2, x > 1
and p prime, above all for prime x. This file states the case p = 2 for every x ≡ 2 (mod 4), which
includes the prime x = 2 and the base-10 repunits x = 10: for n ≥ 2 the number
1 + x + ⋯ + x^(n - 1) = (x^n - 1)/(x - 1) is never a perfect square.

Source: https://mathoverflow.net/questions/504744
-/

namespace OMA.S_mo_504744

/-- For x ≡ 2 (mod 4) and n ≥ 2, (x^n - 1)/(x - 1) is not a square. -/
theorem main : ∀ x n y : ℕ, x % 4 = 2 → 2 ≤ n → (x ^ n - 1) / (x - 1) ≠ y ^ 2 := by
  sorry

end OMA.S_mo_504744
