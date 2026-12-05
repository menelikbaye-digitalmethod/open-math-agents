import Mathlib

/-!
# Coefficients of some infinite product power series

Source: https://mathoverflow.net/questions/335539
Credit: @zarnab222-dev

This states the displayed expansion of the source through x^9. The source writes, for f(n) = n,
prod_{i >= 1} (1 - x^i)^i = 1 - x - 2x^2 - x^3 + 4x^5 + 4x^6 + 7x^7 + 3x^8 - 2x^9 - ...
The coefficient of x^k in the infinite product is the coefficient of x^k in any finite partial
product prod_{i=1}^{N} (1 - x^i)^i with N >= k, since the remaining factors are 1 + O(x^(k+1)).
Stated here: for every N >= 9 and every k <= 9, the coefficient of x^k in the integer polynomial
prod_{i=1}^{N} (1 - X^i)^i is the k-th entry of 1, -1, -2, -1, 0, 4, 4, 7, 3, -2.
-/

namespace OMA.S_mo_335539

open Polynomial

/-- The coefficients 1, -1, -2, -1, 0, 4, 4, 7, 3, -2 displayed in the source. -/
def claimed (k : ℕ) : ℤ := [1, -1, -2, -1, 0, 4, 4, 7, 3, -2].getD k 0

theorem main : ∀ N ≥ 9, ∀ k ≤ 9,
    (∏ i ∈ Finset.Icc 1 N, (1 - X ^ i) ^ i : ℤ[X]).coeff k = claimed k := by
  sorry

end OMA.S_mo_335539
