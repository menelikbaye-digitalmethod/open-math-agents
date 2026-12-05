import Mathlib

/-!
# A166051: Nonsquare integers of the form 4n+1 for which Sum_{i=1..u} J(i,4n+1) is never negative for any u in range [1,(2n)], where J(i,k) is the Jacobi symbol.

Source: https://oeis.org/A166051
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A166051 (Antti Karttunen, Oct 08 2009): Conjecture:
There are no more terms after 165.

Conventions:
* The sequence has offset 1 (data 5, 13, 21, 37, 85, 93, 165, ...).
* The terms are the nonsquare k = 4n+1 such that Sum_(i=1..u) J(i,k) >= 0 for all u = 1..2n, where
  2n = (k-1)/2 and J(i,k) is the Jacobi symbol `jacobiSym (i : ℤ) k` (k is odd). The conjecture
  says that every nonsquare k = 4n + 1 > 165 has some u with 1 <= u <= (k-1)/2 and a negative
  partial sum.
-/

namespace OMA.S_oeis_a166051

/-- The conjecture recorded in A166051. -/
theorem main : ∀ k : ℕ, 165 < k → k % 4 = 1 → ¬ IsSquare k →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧
      ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0 := by
  sorry

end OMA.S_oeis_a166051
