import Mathlib

/-!
# OEIS A214419: numbers not representable as the sum of three 10-gonal numbers

Source: https://oeis.org/A214419
Credit: Sudharsan Rajendiran

A214419 lists the numbers that are not the sum of three 10-gonal (decagonal) numbers. The entry
conjectures that exactly 7687 positive numbers are not the sum of three 10-gonal numbers (the b-file
lists 7687 terms, the largest being 2117145).

Conventions: the 10-gonal numbers are `k (4k - 3)` for `k ≥ 0` (`0, 1, 10, 27, 52, ...`), with `0`
allowed as a summand (matching the OEIS data, e.g. `1 = 1 + 0 + 0` is representable and `4` is not).
We state that the set of positive non-representable numbers has `Set.ncard` equal to `7687`; since
`ncard` of an infinite set is `0`, this also asserts that the set is finite.
-/

namespace OMA.S_oeis_a214419

/-- The `k`-th 10-gonal number `k (4k - 3)` (for `k ≥ 1`; it is `0` for `k = 0`). -/
def decagonal (k : ℕ) : ℕ := k * (4 * k - 3)

/-- `n` is a sum of three 10-gonal numbers. -/
def IsSumOfThree (n : ℕ) : Prop := ∃ a b c : ℕ, n = decagonal a + decagonal b + decagonal c

theorem main : Set.ncard {n : ℕ | 0 < n ∧ ¬ IsSumOfThree n} = 7687 := by
  sorry

end OMA.S_oeis_a214419
