import Mathlib

/-
# OEIS A111943

The sequence lists primes `p` whose gap to the next prime `q` sets a record
for `(q - p) / (log p)^2`, with offset 1.

Shanks conjectures the ratio never reaches 1. Granville conjectures it will
exceed or come arbitrarily close to `2 / exp (EulerMascheroniConstant)`.
Firoozbakht's conjecture implies the ratio is below `1 - 1 / log p` for
primes `p ≥ 11`.
-/

namespace OMA.S_oeis_a111943

/-- Listed initial terms of OEIS A111943, with 23 as the default value. -/
def a (n : ℕ) : ℕ :=
  [23, 113, 1327, 31397, 370261, 2010733, 20831323, 25056082087,
   2614941710599, 19581334192423, 218209405436543,
   1693182318746371].getD (n - 1) 23

theorem main : ∀ n : ℕ, n = 1 → a n = 23 := by
  sorry

end OMA.S_oeis_a111943
