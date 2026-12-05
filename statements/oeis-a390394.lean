import Mathlib

/-!
# OEIS A390394: subsets of {1..n} with no unit-fraction representation of one element by others

Source: https://oeis.org/A390394

Credit: @max-otc

Claim: Erdős conjectured that a(n) = (1/2 + o(1)) * n, where a(n) is the maximum size of a subset A of {1,...,n}
such that no element 1/x equals a sum of reciprocals of distinct other elements of A.
Conventions: offset 1, n ≥ 1. The index set S of the b_i is any subset of A without x, so k ≥ 1 (the empty sum is never 1/x).
The conjecture is stated as Tendsto (a n / n) atTop (nhds (1/2)).
-/

namespace OMA.S_oeis_a390394

/-- `A` has no x ∈ A and subset S of A not containing x with 1/x = sum of 1/b over b ∈ S. -/
abbrev good (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ S ∈ (A.erase x).powerset, (1 : ℚ) / x ≠ ∑ b ∈ S, (1 : ℚ) / b

/-- A390394: maximum size of a good subset of {1,...,n}. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powerset).filter good).sup Finset.card

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_oeis_a390394
