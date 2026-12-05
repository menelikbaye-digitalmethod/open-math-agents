import Mathlib

/-!
# OEIS A395835: first negative coefficient of F(n,x) = 1 + x*F^2 - x^n*F^(2n)

Source: https://oeis.org/A395835
Credit: @max-otc

Conjecture: the sequence is infinite, i.e. for every n ≥ 2 the power series F(n,x)
over ℤ satisfying F = 1 + x*F^2 - x^n*F^(2*n) has a negative coefficient.
Convention: F is any power series in ℤ[[x]] satisfying the equation. Such an F is
unique, since coefficient k of the right side depends only on coefficients of F below k.
Not stated here: the values a(n) themselves.
-/

namespace OMA.S_oeis_a395835

/-- The functional equation F = 1 + x*F^2 - x^n*F^(2n) over ℤ[[x]]. -/
def IsF (n : ℕ) (F : PowerSeries ℤ) : Prop :=
  F = 1 + PowerSeries.X * F ^ 2 - PowerSeries.X ^ n * F ^ (2 * n)

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ F : PowerSeries ℤ, IsF n F →
    ∃ m : ℕ, PowerSeries.coeff m F < 0 := by
  sorry

end OMA.S_oeis_a395835
