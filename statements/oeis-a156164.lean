import Mathlib

/-!
# A156164: Decimal expansion of 17 + 12*sqrt(2).

Source: https://oeis.org/A156164
Credit: @marcusbuffett

Conjecture (Peter Bala), in the comment section of A156164:
  Conjecturally, the fractional part 0.97056 27484 ... of this constant equals
  ( (1 + 2 * Sum_{n >= 1} (-1)^n*exp(-2*Pi*n^2))/(1 + 2 * Sum_{n >= 1} exp(-2*Pi*n^2)) )^4.

The two series are theta_4(q) and theta_3(q) at q = exp(-2*Pi). The sums over n ≥ 1 are written
over n : ℕ with n + 1 in place of n, and `Int.fract` is the fractional part.
-/

namespace OMA.S_oeis_a156164

/-- Bala's conjecture for the fractional part of 17 + 12 * sqrt 2. -/
theorem main :
    Int.fract (17 + 12 * Real.sqrt 2) =
      ((1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * Real.exp (-2 * Real.pi * ((n : ℝ) + 1) ^ 2)) /
        (1 + 2 * ∑' n : ℕ, Real.exp (-2 * Real.pi * ((n : ℝ) + 1) ^ 2))) ^ 4 := by
  sorry

end OMA.S_oeis_a156164
