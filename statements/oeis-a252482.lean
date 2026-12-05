import Mathlib

/-!
# A252482: Exponents n such that the decimal expansion of 12^n contains no zeros

Source: https://oeis.org/A252482
Credit: @Rickxscz

Conjecture (OEIS A252482): The set of nonnegative integers n such that the decimal
expansion of 12^n contains no digit 0 is finite.

Conventions:
* `Nat.digits 10 (12 ^ n)` is the canonical base-10 digit list of `12 ^ n` with no
  leading zeros. For `n = 0`, `12 ^ 0 = 1` has digit list `[1]`, matching the initial
  term `0` of A252482 (data: 0, 1, 2, 3, 5, 6, 8, 10, 14, 20, 26).
-/

namespace OMA.S_oeis_a252482

/-- Exponents `n` for which the base-10 expansion of `12 ^ n` contains no digit `0`. -/
def noZeroExponents : Set ℕ :=
  {n : ℕ | 0 ∉ Nat.digits 10 (12 ^ n)}

/-- OEIS A252482 conjecture: only finitely many powers `12 ^ n` have no zero digit in base 10. -/
theorem main : noZeroExponents.Finite := by
  sorry

end OMA.S_oeis_a252482
