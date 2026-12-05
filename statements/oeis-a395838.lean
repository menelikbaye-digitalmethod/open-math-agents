import Mathlib

/-!
# OEIS A395838: first differences of A395835 (conjecture: the sequence is infinite)

Source: https://oeis.org/A395838
Credit: @max-otc

A395835(n), for n ≥ 2, is the exponent M of the first negative coefficient of the power series
F(n,x) = 1 + x*F(n,x)^2 - x^n*F(n,x)^(2*n). The sequence A395838 is infinite exactly when
A395835(n) is defined for every n ≥ 2, i.e. when F(n,x) has a negative coefficient for every n ≥ 2.
Conventions: F is a power series over ℤ. The functional equation determines F uniquely, since
coefficient k of the right side depends only on coefficients of F below k. So we state that a solution
exists and has a negative coefficient.
Not stated here: the conjecture that every integer > 1 appears in the sequence (it is only
stated as 'it seems'), and the listed frequencies.
-/

namespace OMA.S_oeis_a395838

open PowerSeries

/-- The conjecture: for every n ≥ 2 the power series F satisfying
F = 1 + X*F^2 - X^n*F^(2n) has some negative coefficient. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ F : PowerSeries ℤ,
    F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n) ∧ ∃ m : ℕ, coeff m F < 0 := by
  sorry

end OMA.S_oeis_a395838
