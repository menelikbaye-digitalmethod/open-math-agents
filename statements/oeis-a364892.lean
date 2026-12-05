import Mathlib

/-!
# OEIS A364892: row sums of A364891, limit ratio to the partition numbers

Source: https://oeis.org/A364892
Credit: @max-otc

Conjecture: a(n)/p(n) tends to 1/4 as n tends to infinity, where p(n) is the number of partitions of n (A000041).
Conventions: offset 1; a(n) is given by the OEIS formula, a sum over k from 1 to n. p(m) is taken to be 0 for negative m.
-/

namespace OMA.S_oeis_a364892

/-- Partition numbers extended by zero to negative integers. -/
def P (m : ℤ) : ℤ :=
  if m < 0 then 0 else (Fintype.card (Nat.Partition m.toNat) : ℤ)

/-- A364892(n) from the OEIS formula, for n ≥ 1. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
    ∑ j ∈ Finset.range k, (-1 : ℤ) ^ j *
      (P ((n : ℤ) - (j : ℤ) * (2 * (j : ℤ) + 1))
        - P ((n : ℤ) - ((j : ℤ) + 1) * (2 * (j : ℤ) + 1)))

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
    Filter.atTop (nhds (1 / 4 : ℝ)) := by
  sorry

end OMA.S_oeis_a364892
