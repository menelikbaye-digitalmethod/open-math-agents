import Mathlib

/-!
# A lower bound on |a³ + b³ - c³|

The question asks, for `n > 2` and `aⁿ + bⁿ ≠ cⁿ`, for lower bounds on `|aⁿ + bⁿ - cⁿ|` in terms of
`a, b, c, n`. Formalized here: the case `n = 3` with the bound `1`: for positive `a, b, c` the integer
`a³ + b³ - c³` is never `0`, so its absolute value is at least `1`.

Source: https://mathoverflow.net/questions/346973
-/

namespace OMA.S_mo_346973

theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → 1 ≤ |((a : ℤ) ^ 3 + (b : ℤ) ^ 3 - (c : ℤ) ^ 3)| := by
  sorry

end OMA.S_mo_346973
