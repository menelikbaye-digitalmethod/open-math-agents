import Mathlib

/-!
The question asks whether the proof of Fermat's Last Theorem has been simplified since Wiles.
This file states the classical cases of the theorem, the exponents divisible by 3 or by 4: for
such n, a^n + b^n = c^n has no solution in positive integers.

Source: https://mathoverflow.net/questions/361714
-/

namespace OMA.S_mo_361714

/-- For every exponent n divisible by 3 or by 4, a^n + b^n = c^n has no solution in positive
integers. -/
theorem main : ∀ n : ℕ, 3 ∣ n ∨ 4 ∣ n →
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ n + b ^ n ≠ c ^ n := by
  sorry

end OMA.S_mo_361714
