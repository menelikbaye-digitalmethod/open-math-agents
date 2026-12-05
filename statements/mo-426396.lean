import Mathlib

/-!
The question asks for an asymptotic formula for the number of partitions of n whose smallest
allowed part is 2, that is, partitions with no part equal to 1. This file states the exact count
behind it: for n ≥ 1 that number is p(n) - p(n - 1), where p counts all partitions, written
here as an addition.

Source: https://mathoverflow.net/questions/426396
-/

namespace OMA.S_mo_426396

/-- For n ≥ 1, (partitions of n with no part 1) + p(n - 1) = p(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Fintype.card {π : Nat.Partition n // 1 ∉ π.parts} + Fintype.card (Nat.Partition (n - 1)) =
      Fintype.card (Nat.Partition n) := by
  sorry

end OMA.S_mo_426396
