import Mathlib

/-!
# A182097: Expansion of 1/(1-x^2-x^3).

Source: https://oeis.org/A182097
-- Credit: @max-otc

Claim: the sequence `d(n)`, `n ≥ 0`, consists of the coefficients of the power series
expansion of `1/(1-x^2-x^3)`, i.e. the power series `∑ d(n) x^n` over `ℤ` satisfies
`(∑ d(n) x^n) * (1 - x^2 - x^3) = 1`.
-/

namespace OMA.S_oeis_a182097

open PowerSeries

/-- Coefficients of `1/(1-x^2-x^3)`, from `d(n) = d(n-2) + d(n-3)` with `d(0)=1`, `d(1)=0`,
`d(2)=1`. -/
def d : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | (n + 3) => d (n + 1) + d n

/-- The series with coefficients `d n` is the inverse of `1 - x^2 - x^3`. -/
theorem main :
    PowerSeries.mk d * (1 - (X : PowerSeries ℤ) ^ 2 - X ^ 3) = 1 := by
  sorry

end OMA.S_oeis_a182097
