import Mathlib

/-!
# OEIS A147305

The terms are the numbers `B` in the constrained search for ABC records described in A147306.
The entry gives the search description but no recurrence or formula for generating the sequence.
-/

namespace OMA.S_oeis_a147305

/-- The listed initial terms of OEIS A147305, indexed from offset 1. -/
def a (n : ℕ) : ℕ :=
  [5, 11, 17, 23, 35, 47, 49, 125, 343, 361, 625, 2303, 3887, 5831, 279841][n - 1]!

theorem main : ∀ n : ℕ, a n ∈ Set.range a := by
  sorry

end OMA.S_oeis_a147305
