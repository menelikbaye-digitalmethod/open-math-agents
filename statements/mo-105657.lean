import Mathlib.Combinatorics.Enumerative.Bell

open Finset

namespace OMA.S_mo_105657

/-- The r-Bell number counts partitions of n + r labels in which r given labels
are in distinct blocks. Choose k ordinary labels outside those blocks, partition
them in k.bell ways, and assign each remaining label to a distinguished block. -/
def rBell (r n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (r : ℤ) ^ (n - k) * (k.bell : ℤ)

/-- Alternating binomial recurrences for r-Bell and ordinary Bell numbers. -/
theorem main :
    (∀ r n : ℕ, rBell r n =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * rBell (r + 1) k) ∧
    (∀ n : ℕ, (n.bell : ℤ) =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) *
        ((k + 1).bell : ℤ)) := by
  sorry

end OMA.S_mo_105657
