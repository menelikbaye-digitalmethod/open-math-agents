import Mathlib

/-!
# OEIS A276465: divisors of 16450

Source: https://oeis.org/A276465
Credit: Sudharsan Rajendiran

A276465 lists the divisors of 16450. The OEIS entry states the conjecture that 16450 is the only
number `n` such that `Sum_{d | n} 0.d` is an integer, where `0.d` is the decimal fraction obtained by
writing the digits of the divisor `d` after the decimal point (for 16450 the sum is 9; no other such
numbers exist up to `5 * 10^7`).

Conventions: `0.d = d / 10^(number of decimal digits of d)`, computed in `ℚ`; numbers are positive
integers `n ≥ 1`. We state: for `n ≥ 1`, the sum is an integer if and only if `n = 16450`.
-/

namespace OMA.S_oeis_a276465

/-- The decimal fraction `0.d`: `d / 10^(number of decimal digits of d)`. -/
def frac (d : ℕ) : ℚ := (d : ℚ) / 10 ^ (Nat.digits 10 d).length

/-- `Sum_{d | n} 0.d`. -/
def S (n : ℕ) : ℚ := ∑ d ∈ n.divisors, frac d

theorem main : ∀ n : ℕ, 0 < n → ((∃ z : ℤ, S n = z) ↔ n = 16450) := by
  sorry

end OMA.S_oeis_a276465
