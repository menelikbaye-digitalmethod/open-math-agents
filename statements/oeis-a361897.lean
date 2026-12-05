import Mathlib

/-!
# OEIS A361897: Gilbreath transform of tau (A000005)

Source: https://oeis.org/A361897
Credit: Sudharsan Rajendiran

Write the divisor-count sequence `tau(1), tau(2), ...` (A000005) as row 0 and form each next row as
the absolute values of the differences of consecutive entries of the previous row (as in
Gilbreath's conjecture). A361897(n) is the leading term of row `n - 1`. The OEIS entry conjectures
that all terms are either 0 or 1 (verified to `a(10^7)`). We state: the leading term of every row
is at most 1.

Conventions: `G k i` is entry `i` (0-indexed) of row `k`: `G 0 i = tau(i + 1)` and
`G (k+1) i = |G k (i+1) - G k i|` (computed in `ℤ`, as a natural number via `Int.natAbs`);
A361897(n) = `G (n - 1) 0` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a361897

/-- Entry `i` of row `k` of the Gilbreath array of `tau`. -/
def G : ℕ → ℕ → ℕ
  | 0, i => (i + 1).divisors.card
  | k + 1, i => ((G k (i + 1) : ℤ) - G k i).natAbs

/-- A361897(n): the leading term of row `n - 1`. -/
def a (n : ℕ) : ℕ := G (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 0 ∨ a n = 1 := by
  sorry

end OMA.S_oeis_a361897
