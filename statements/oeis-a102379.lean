import Mathlib

open Finset

namespace OMA.S_oeis_a102379

/-- The published recurrence for the minimum size of a height-ratio-balanced tree. -/
def treeCount (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 0
  else treeCount (n - 1) + treeCount (n / 2) + 1
termination_by n
decreasing_by
  all_goals first | omega | exact Nat.div_lt_self (by omega) (by decide)

/-- In a binary partition, cell (i,j) of the part-frequency matrix is the
j-th binary digit of the multiplicity of part 2^i. Its contribution to the
partition size is 2^(i+j). The Glaisher involution transposes this matrix.
No nonzero bit of a partition of n can have an index above log₂(n). -/
def fixedCount (n : ℕ) : ℕ :=
  let cells := (range (n.log2 + 1)).product (range (n.log2 + 1))
  (cells.powerset.filter fun s =>
    (∑ x ∈ s, 2 ^ (x.1 + x.2)) = n ∧
      s.image (fun x => (x.2, x.1)) = s).card

theorem main : fixedCount 1 = 1 ∧
    ∀ n, 1 < n →
      fixedCount (2*n) = 2 * treeCount n ∧ fixedCount (2*n+1) = 2 * treeCount n := by
  sorry

end OMA.S_oeis_a102379
