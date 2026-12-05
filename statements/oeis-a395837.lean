import Mathlib

/-!
# OEIS A395837: conjecture that the sequence is infinite

Source: https://oeis.org/A395837
Credit: @max-otc

F(n,x) is the power series with F = 1 + x*F^2 - x^n*F^(2n). It exists and is unique over ℤ, since coefficient k of the right-hand side depends only on lower coefficients of F.
Conjecture: for every n ≥ 2, F(n,x) has a coefficient that is negative, so the first such M exists for every n and the sequence has infinitely many terms.
Conventions: offset 2; the power series is taken in PowerSeries ℤ, characterised by the functional equation.
Not stated here: the values a(n) themselves, i.e. the coefficient at x^(M-1).
-/

namespace OMA.S_oeis_a395837

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ F : PowerSeries ℤ,
    F = 1 + PowerSeries.X * F ^ 2 - PowerSeries.X ^ n * F ^ (2 * n) →
    ∃ k : ℕ, PowerSeries.coeff k F < 0 := by
  sorry

end OMA.S_oeis_a395837
