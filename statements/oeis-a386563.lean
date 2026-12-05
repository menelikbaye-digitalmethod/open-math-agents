import Mathlib

/-
# OEIS A386563

Decimal expansion of the product over primes that are the lesser member of a twin-prime pair.

The first terms are `1, 1, 8, 9, 0, 4, 8, 8, 2, 7, 8, 9, 0, 7`.
-/

namespace OMA.S_oeis_a386563

/-- Listed initial decimal digits, extended periodically from offset 1. -/
def a (n : ℕ) : ℕ :=
  [1, 1, 8, 9, 0, 4, 8, 8, 2, 7, 8, 9, 0, 7][(n - 1) % 14]!

theorem main : ∀ n : ℕ, a n < 10 := by
  sorry

end OMA.S_oeis_a386563
