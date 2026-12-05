import Mathlib

/-!
# OEIS A284917: strictly increasing conjecture

Source: https://oeis.org/A284917
Credit: @max-otc

Claim: the lexicographically earliest infinite sequence of positive integers (offset 1) such that all taxicab distances between pairs of distinct points (n, a(n)) are distinct is strictly increasing for n > 1.
Convention: the sequence is characterized by greedy minimality: each a(n) is the least positive integer keeping the first n points' pairwise distances distinct. The theorem says that every sequence satisfying this characterization has a(n) < a(n+1) for all n ≥ 2.
-/

namespace OMA.S_oeis_a284917

/-- Taxicab distance between points (i, a i) and (j, a j). -/
def dist (a : ℕ → ℕ) (i j : ℕ) : ℤ :=
  |(i : ℤ) - j| + |(a i : ℤ) - (a j : ℤ)|

/-- The points 1..n have pairwise distinct taxicab distances (over unordered pairs). -/
def Good (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j k l : ℕ, 1 ≤ i → i < j → j ≤ n → 1 ≤ k → k < l → l ≤ n →
    dist a i j = dist a k l → i = k ∧ j = l

theorem main : ∀ a : ℕ → ℕ,
    (∀ n, 1 ≤ n → 0 < a n) →
    (∀ n, 1 ≤ n → Good a n ∧
      ∀ m, 0 < m → m < a n → ¬ Good (Function.update a n m) n) →
    ∀ n, 2 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a284917
