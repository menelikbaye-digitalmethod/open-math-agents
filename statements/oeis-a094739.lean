import Mathlib

/-!
# OEIS A094739: numbers with a unique partition into three squares, not divisible by 4

Source: https://oeis.org/A094739
Credit: Sudharsan Rajendiran

A094739 lists the numbers `m` such that all `4^k m` have a unique partition into three squares
(zero allowed); equivalently (Wolfdieter Lang) the integers not divisible by 4 that are uniquely
represented as `x^2 + y^2 + z^2` with integers `0 ≤ x ≤ y ≤ z`. Data: 1, 2, 3, 5, 6, 10, 11, 13,
14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93, 115, 133, 142, 163, 190, 235, 253,
403, 427. Lehmer conjectured that there are no more terms (the entry cites Arno for completeness).

Conventions: we use Lang's equivalent description (the literal name would also admit multiples of 4
such as 4, which the data excludes). `reps m` is the number of triples `x ≤ y ≤ z` with
`x^2 + y^2 + z^2 = m`; the statement is that the positive `m` not divisible by 4 with `reps m = 1`
are exactly the 33 listed numbers.
-/

namespace OMA.S_oeis_a094739

/-- The number of partitions of `m` into three squares `x^2 + y^2 + z^2`, `0 ≤ x ≤ y ≤ z`. -/
def reps (m : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m).card

/-- The 33 known terms. -/
def known : Finset ℕ :=
  {1, 2, 3, 5, 6, 10, 11, 13, 14, 19, 21, 22, 30, 35, 37, 42, 43, 46, 58, 67, 70, 78, 91, 93,
    115, 133, 142, 163, 190, 235, 253, 403, 427}

theorem main : ∀ m : ℕ, (0 < m ∧ ¬ 4 ∣ m ∧ reps m = 1) ↔ m ∈ known := by
  sorry

end OMA.S_oeis_a094739
