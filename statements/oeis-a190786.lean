import Mathlib

/-!
# OEIS A190786: numbers m such that sigma(2m - 1) = 3m

Source: https://oeis.org/A190786
Credit: Sudharsan Rajendiran

A190786 lists the numbers `m` such that `sigma(2m - 1) = 3m`, where `sigma(k)` is the sum of the
positive divisors of `k`; the equation arises in a special case of the odd perfect number problem.
The entry states the conjecture that all terms of this sequence are even. We state: every
positive integer `m` with `sigma(2m - 1) = 3m` is even.

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; for `m ≥ 1`, `2 * m - 1` in `ℕ` is the
odd number `2m - 1` (no truncation occurs).
-/

namespace OMA.S_oeis_a190786

theorem main : ∀ m : ℕ, 0 < m → ArithmeticFunction.sigma 1 (2 * m - 1) = 3 * m → Even m := by
  sorry

end OMA.S_oeis_a190786
