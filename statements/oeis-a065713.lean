import Mathlib

/-!
# OEIS A065713: Sum of digits of 4^n

Source: https://oeis.org/A065713
Credit: @max-otc

Claim: for n > 0, a(n) > log_4(n) + 1/2, and a(n) ~ 9 * log_10(2) * n as n → ∞ (the asymptotic is the site's conjecture).
Conventions: offset 0, a(n) = digit sum of 4^n in base 10, logarithms are real.
Not stated here: the identity a(n) = A001370(2n), which is immediate from 4^n = 2^(2n).
-/

namespace OMA.S_oeis_a065713

/-- Sum of the decimal digits of 4^n (offset 0). -/
def a (n : ℕ) : ℕ := (Nat.digits 10 (4 ^ n)).sum

theorem main :
    (∀ n : ℕ, 0 < n → Real.logb 4 (n : ℝ) + 1 / 2 < (a n : ℝ)) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 9 * Real.logb 10 2 * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a065713
