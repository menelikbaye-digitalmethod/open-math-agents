import Mathlib

/-!
# A280444: Least positive integer m such that n - p(m) = x*(3x-1)/2 + y*(3y+1)/2 for some nonnegative integers x and y, or 0 if no such m exists, where p(.) is the partition function given by A000041.

Source: https://oeis.org/A280444
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A280444 (Zhi-Wei Sun, Jan 03 2017): The conjecture in
A280455 asserts that a(n) > 0 for all n > 0.

Conventions:
* The sequence has offset 1 (data 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 3, 4, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* p(.) is the partition function A000041: p(z) is the cardinality of the Mathlib type
  `Nat.Partition z` (helper `p`).
* The equation n - p(m) = x*(3x-1)/2 + y*(3y+1)/2 is written without subtraction; x and y are
  natural numbers and both divisions by 2 are exact (at x = 0 the truncated 3x - 1 is multiplied
  by 0).
-/

namespace OMA.S_oeis_a280444

/-- p(n), the number of partitions of n. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- The conjecture recorded in A280444. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ m x y : ℕ, 0 < m ∧ n = p m + x * (3 * x - 1) / 2 + y * (3 * y + 1) / 2 := by
  sorry

end OMA.S_oeis_a280444
