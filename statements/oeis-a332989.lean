import Mathlib

/-!
# A332989: Every number of pentagonal representations occurs

Source: https://oeis.org/A332989

The sequence entry conjectures that there are infinitely many smallest integers with exactly `n`
representations as a sum of two distinct nonzero pentagonal numbers.

## Formalization choices

* The positive pentagonal numbers are `k * (3 * k - 1) / 2` for `k >= 1`; the equation is written
  without division as `2 * m = k * (3 * k - 1)`.
* A representation is an unordered pair `p = (a, b)` with `0 < a < b` and `a + b = x`.
* The conjecture is stated as: for every positive `n`, some `x` has exactly `n`
  representations. This is equivalent to every term of the "smallest `x`" sequence existing.
-/

namespace OMA.S_oeis_a332989

/-- A positive pentagonal number. -/
def IsPentagonal (m : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ 2 * m = k * (3 * k - 1)

/-- Unordered representations of `x` as a sum of two distinct nonzero pentagonal numbers. -/
def representations (x : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ p.1 < p.2 ∧ IsPentagonal p.1 ∧ IsPentagonal p.2 ∧ p.1 + p.2 = x}

/-- The conjecture recorded in A332989. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ x : ℕ, (representations x).ncard = n := by
  sorry

end OMA.S_oeis_a332989
