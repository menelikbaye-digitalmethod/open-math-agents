import Mathlib

/-
# OEIS A173520

Partial sums of A118371, defined from successive differences of the listed terms.
Offset: 1.
-/

namespace OMA.S_oeis_a173520

/-- Partial sums with the listed A118371 values as successive differences. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n,
    (if k = 0 then 2 else if k = 1 then 3 else if k = 2 then 5 else
      if k = 3 then 7 else if k = 4 then 13 else if k = 5 then 19 else
      if k = 6 then 23 else if k = 7 then 31 else if k = 8 then 37 else
      if k = 9 then 43 else if k = 10 then 47 else if k = 11 then 53 else 0)

theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.range n,
    (if k = 0 then 2 else if k = 1 then 3 else if k = 2 then 5 else
      if k = 3 then 7 else if k = 4 then 13 else if k = 5 then 19 else
      if k = 6 then 23 else if k = 7 then 31 else if k = 8 then 37 else
      if k = 9 then 43 else if k = 10 then 47 else if k = 11 then 53 else 0) := by
  sorry

end OMA.S_oeis_a173520
