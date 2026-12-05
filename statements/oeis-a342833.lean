import Mathlib

/-!
# OEIS A342833: record-setters for the number of divisors sharing the last digit

Source: https://oeis.org/A342833
Credit: Sudharsan Rajendiran

A342833 lists the integers `m` such that the number of divisors of `m` whose last (decimal) digit equals
the last digit of `m` (A330348) sets a new record. The entry conjectures that for `n ≥ 3`,
`a(n) = 10 * A002182(n)`, where A002182 are the highly composite numbers.

Conventions: offset 1 for both sequences, so `a(n)` is `Nat.nth IsRecord (n - 1)` and `A002182(n)` is
`Nat.nth IsHighlyComposite (n - 1)`. A positive `m` sets a new record if its count exceeds that of every
positive `k < m` (so `m = 1` is the first term); a positive `m` is highly composite if it has more
divisors than every positive `k < m`.
-/

namespace OMA.S_oeis_a342833

/-- A330348(m): the number of divisors of `m` whose last digit equals the last digit of `m`. -/
def lastDigitDivisors (m : ℕ) : ℕ := ((Nat.divisors m).filter fun d => d % 10 = m % 10).card

/-- `m` sets a new record for `lastDigitDivisors`. -/
def IsRecord (m : ℕ) : Prop :=
  0 < m ∧ ∀ k, 0 < k → k < m → lastDigitDivisors k < lastDigitDivisors m

/-- `m` is highly composite (A002182): more divisors than every smaller positive integer. -/
def IsHighlyComposite (m : ℕ) : Prop :=
  0 < m ∧ ∀ k, 0 < k → k < m → (Nat.divisors k).card < (Nat.divisors m).card

theorem main : ∀ n : ℕ, 3 ≤ n →
    Nat.nth IsRecord (n - 1) = 10 * Nat.nth IsHighlyComposite (n - 1) := by
  sorry

end OMA.S_oeis_a342833
