import Mathlib

/-!
# OEIS A390642: a(n) ~ Pi/8 * n^2

Source: https://oeis.org/A390642

Credit: @max-otc

Claim: a(n) is asymptotically equivalent to (Pi/8) * n^2, where a(n) is the smallest integer k such that the number of sums a(i)+a(j) <= k with i <= j < n is less than k - n + 1.
Conventions: offset 1. The condition count < k - n + 1 is written as count + n <= k, which avoids truncated subtraction. Pairs (i,j) with i <= j < n are counted as index pairs. The terms are built by recursion as a list.
-/

namespace OMA.S_oeis_a390642

/-- `L m` is the list of the first `m` terms. The next term is the least `k` such that
(number of pairs i ≤ j < m with sum ≤ k) + (m+1) ≤ k. -/
noncomputable def L : ℕ → List ℕ
  | 0 => []
  | m + 1 => L m ++ [sInf {k : ℕ | ((Finset.range m ×ˢ Finset.range m).filter
      (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ (L m).getD p.1 0 + (L m).getD p.2 0 ≤ k)).card + (m + 1) ≤ k}]

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (L n).getD (n - 1) 0

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => Real.pi / 8 * (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a390642
