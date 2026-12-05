import Mathlib

/-!
# OEIS A302641: representations of n^2 - 3*2^k as x^2 + 2y^2

Source: https://oeis.org/A302641
Credit: Sudharsan Rajendiran

A302641(n) is the number of nonnegative integers `k` such that `n^2 - 3*2^k` can be written as
`x^2 + 2y^2` with `x` and `y` integers. Zhi-Wei Sun's Square Conjecture in A301471 implies that
`a(n) > 0` for all `n > 1`; we state this consequence: for every `n > 1` there are `k ≥ 0` and
integers `x, y` with `n^2 - 3*2^k = x^2 + 2y^2`.

Conventions: the difference is computed in `ℤ` (a representation forces it to be nonnegative).
-/

namespace OMA.S_oeis_a302641

theorem main :
    ∀ n : ℕ, 1 < n → ∃ k : ℕ, ∃ x y : ℤ, (n : ℤ) ^ 2 - 3 * 2 ^ k = x ^ 2 + 2 * y ^ 2 := by
  sorry

end OMA.S_oeis_a302641
