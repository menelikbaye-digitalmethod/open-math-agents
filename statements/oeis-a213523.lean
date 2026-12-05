import Mathlib

/-!
# OEIS A213523: numbers not the sum of three heptagonal numbers

Source: https://oeis.org/A213523
Credit: Sudharsan Rajendiran

A213523 lists the numbers not representable as the sum of three heptagonal numbers
`k(5k-3)/2` (`k ≥ 0`): `4, 5, 6, 10, 11, 12, 13, 16, ...`. It is conjectured (OEIS entry) that
exactly `1348` positive numbers are not the sum of three heptagonal numbers. We state that the set
of such positive integers has exactly `1348` elements (in particular, it is finite).

Conventions: heptagonal numbers are `k(5k-3)/2` for `k = 0, 1, 2, ...` (so `0` is allowed as a
summand, as the data show: `1 = 1 + 0 + 0`); the three summands need not be distinct.
-/

namespace OMA.S_oeis_a213523

/-- The `k`-th heptagonal number `k(5k-3)/2`. -/
def hept (k : ℕ) : ℕ := k * (5 * k - 3) / 2

/-- `m` is a sum of three heptagonal numbers. -/
def IsSum3 (m : ℕ) : Prop := ∃ a b c : ℕ, m = hept a + hept b + hept c

theorem main : {m : ℕ | 0 < m ∧ ¬ IsSum3 m}.ncard = 1348 ∧
    {m : ℕ | 0 < m ∧ ¬ IsSum3 m}.Finite := by
  sorry

end OMA.S_oeis_a213523
