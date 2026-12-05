import Mathlib

/-!
# OEIS A284918: no three points (i, a(i)) form an isosceles triangle

Source: https://oeis.org/A284918

Credit: @max-otc

Claim: in the lexicographically earliest sequence of positive integers (offset 1) such that no three distinct points (i, a(i)) form an isosceles triangle (degenerate ones included), every positive integer appears exactly twice.
Conventions: the sequence is built greedily, and a(n) is the least positive m such that the points up to n still contain no isosceles triple. A triple is isosceles when one point is equidistant from the other two. Points are indexed 1, 2, ... (list position i is point i+1).
-/

namespace OMA.S_oeis_a284918

/-- Squared distance between the points at list positions i and j, with x-coordinates i+1 and j+1. -/
def d (l : List ℕ) (i j : ℕ) : ℤ :=
  ((i : ℤ) - j) ^ 2 + ((l.getD i 0 : ℤ) - (l.getD j 0 : ℤ)) ^ 2

/-- No point of the list is equidistant from two other distinct points. -/
def good (l : List ℕ) : Prop :=
  ∀ i j k, i < l.length → j < l.length → k < l.length →
    i ≠ j → i ≠ k → j ≠ k → d l i j ≠ d l i k

/-- The greedy prefix of length n. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | n + 1 => seqList n ++ [sInf {m : ℕ | 0 < m ∧ good (seqList n ++ [m])}]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (seqList n).getD (n - 1) 0

theorem main : ∀ v : ℕ, 0 < v → Set.ncard {n : ℕ | 1 ≤ n ∧ a n = v} = 2 := by
  sorry

end OMA.S_oeis_a284918
