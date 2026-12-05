import Mathlib

/-!
# OEIS A395836: first negative coefficient of F(n,x) = 1 + x*F^2 - x^n*F^(2n)

Source: https://oeis.org/A395836
Credit: @max-otc

Claim (conjecture): the sequence is infinite, i.e. for every n ≥ 2 the power series F(n,x)
satisfying F = 1 + x*F^2 - x^n*F^(2n) has some negative coefficient.
Conventions: F is a power series over ℤ with constant coefficient 1 (this determines it uniquely);
n ranges over all n ≥ 2.
Not stated here: the conjectural limit a(n)^(1/A395835(n)) → 4.
-/

namespace OMA.S_oeis_a395836

open PowerSeries

/-- For every n ≥ 2, the power series F with constant coefficient 1 satisfying
F = 1 + X*F^2 - X^n*F^(2n) has a negative coefficient. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ F : PowerSeries ℤ, constantCoeff F = 1 →
    F = 1 + X * F ^ 2 - X ^ n * F ^ (2 * n) → ∃ M : ℕ, coeff M F < 0 := by
  sorry

end OMA.S_oeis_a395836
