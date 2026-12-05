import Mathlib

/-!
# A275972: strict knapsack partitions, and when a(n) < a(n+1)

Source: https://oeis.org/A275972
Credit: @max-otc

a(n) is the number of sets of distinct positive integers summing to n such that all subsets have pairwise different sums.
Conjecture: a(n) < a(n+1) iff n is even and positive.
Conventions: offset 0, a(0) = 1 (the empty set). The conjecture is stated for all n ≥ 0.
-/

namespace OMA.S_oeis_a275972

/-- Number of subsets of {1..n} with sum n whose subsets all have distinct sums. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun s =>
    s.sum id = n ∧
    ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A.sum id = B.sum id → A = B)).card

theorem main : ∀ n : ℕ, a n < a (n + 1) ↔ (Even n ∧ 0 < n) := by
  sorry

end OMA.S_oeis_a275972
