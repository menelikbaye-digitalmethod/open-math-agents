import Mathlib

/-!
# OEIS A290943: sums of generalized polygonal numbers

Source: https://oeis.org/A290943
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The entry counts the ways to write `n` as an ordered sum of three generalized pentagonal
numbers, and records the conjecture: every number is the sum of at most `k - 4` generalized
`k`-gonal numbers (for `k ≥ 8`). It recalls that Guy (1994) proved that each natural number is
the sum of three generalized pentagonal numbers, and that Sun (2016) proved that each natural
number is the sum of four octagonal numbers.

Conventions:
* The generalized `k`-gonal numbers are `p_k(x) = ((k - 2) x² - (k - 4) x) / 2` for all integers
  `x` (for `k = 5` these are the generalized pentagonal numbers `x (3x - 1) / 2`, A001318). The
  numerator `x ((k - 2) x - (k - 4))` is always even, so the division is exact.
* Every number means every natural number `n` (including `0`, the empty sum). A sum of at most
  `k - 4` such numbers is the sum of a list of at most `k - 4` values `p_k(x)`.
-/

namespace OMA.S_oeis_a290943

/-- The generalized `k`-gonal number `((k - 2) x² - (k - 4) x) / 2`, for an integer `x`. -/
def genPolygonal (k : ℕ) (x : ℤ) : ℤ :=
  (((k : ℤ) - 2) * x ^ 2 - ((k : ℤ) - 4) * x) / 2

/-- The conjecture stated in the entry: for `k ≥ 8`, every natural number is the sum of at most
`k - 4` generalized `k`-gonal numbers. -/
theorem main : ∀ k : ℕ, 8 ≤ k → ∀ n : ℕ,
    ∃ l : List ℤ, l.length ≤ k - 4 ∧ (l.map (genPolygonal k)).sum = n := by
  sorry

end OMA.S_oeis_a290943
