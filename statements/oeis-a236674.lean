import Mathlib

/-!
# OEIS A236674: exponents of powers of 3 that do not contain all ten decimal digits

Source: https://oeis.org/A236674
Credit: Sudharsan Rajendiran

A236674 lists the exponents `n` such that the decimal expansion of `3^n` does not contain all ten
digits `0, ..., 9`. The OEIS entry states the conjecture that 106 is the final number in this
sequence, and notes that `3^106` contains all digits except for 4. We state both: `4` is not a
decimal digit of `3^106`, and for every `n > 106` each digit `0, ..., 9` occurs in `3^n`.

Conventions: the decimal digits of `m` are `Nat.digits 10 m` (no leading zeros).
-/

namespace OMA.S_oeis_a236674

/-- `3^n` contains all ten decimal digits. -/
def AllDigits (n : ℕ) : Prop := ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (3 ^ n)

/-- 106 is the last exponent `n` such that `3^n` misses a decimal digit (and `3^106` misses 4). -/
theorem main : 4 ∉ Nat.digits 10 (3 ^ 106) ∧ ∀ n : ℕ, 106 < n → AllDigits n := by
  sorry

end OMA.S_oeis_a236674
