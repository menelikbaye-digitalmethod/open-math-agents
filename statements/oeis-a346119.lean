import Mathlib

/-!
# OEIS A346119: e.g.f. sqrt(2*x*exp(x) - 2*exp(x) + 3)

Source: https://oeis.org/A346119
Credit: @max-otc

Claim: a(n) = 0 only for n = 1 and n = 4 (offset 0).
Conventions: a is defined by squaring the e.g.f. y. Since y^2 = 2x e^x - 2e^x + 3, the coefficient of x^n/n! in y^2 is 1 for n = 0 and 2n-2 for n ≥ 1. With a(0) = 1 this gives the recurrence below, where the integer division by 2 is exact.
-/

namespace OMA.S_oeis_a346119

/-- Coefficients of the e.g.f. sqrt(2x e^x - 2e^x + 3), from the recurrence
2 a(n+1) + sum_{k=1}^{n} C(n+1,k) a(k) a(n+1-k) = 2n. -/
def a : ℕ → ℤ
  | 0 => 1
  | n+1 => ((2 * ((n:ℤ) + 1) - 2) -
      ∑ k : Fin n, (((n+1).choose (k.val+1) : ℕ) : ℤ) * a (k.val + 1) * a (n - k.val)) / 2
decreasing_by all_goals simp_wf <;> omega

theorem main : ∀ n : ℕ, a n = 0 ↔ (n = 1 ∨ n = 4) := by
  sorry

end OMA.S_oeis_a346119
