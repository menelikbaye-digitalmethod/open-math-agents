import Mathlib

/-!
# OEIS A214420: numbers not representable as the sum of three 11-gonal numbers

Source: https://oeis.org/A214420
Credit: Sudharsan Rajendiran

A214420 lists the numbers that are not the sum of three 11-gonal (hendecagonal) numbers. The entry
conjectures that exactly 12453 positive numbers are not the sum of three 11-gonal numbers (the b-file
lists 12453 terms, the largest being 3613278).

Conventions: the 11-gonal numbers are `k (9k - 7) / 2` for `k ≥ 0` (`0, 1, 11, 30, 58, ...`), with `0`
allowed as a summand (matching the OEIS data, e.g. `1 = 1 + 0 + 0` is representable and `4` is not).
We state that the set of positive non-representable numbers has `Set.ncard` equal to `12453`; since
`ncard` of an infinite set is `0`, this also asserts that the set is finite.
-/

namespace OMA.S_oeis_a214420

/-- The `k`-th 11-gonal number `k (9k - 7) / 2` (for `k ≥ 1`; it is `0` for `k = 0`; the division is exact). -/
def hendecagonal (k : ℕ) : ℕ := k * (9 * k - 7) / 2

/-- `n` is a sum of three 11-gonal numbers. -/
def IsSumOfThree (n : ℕ) : Prop := ∃ a b c : ℕ, n = hendecagonal a + hendecagonal b + hendecagonal c

theorem main : Set.ncard {n : ℕ | 0 < n ∧ ¬ IsSumOfThree n} = 12453 := by
  sorry

end OMA.S_oeis_a214420
