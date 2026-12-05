import Mathlib

/-!
# The Erdős–Szemerédi sum-product conjecture

Source: https://arxiv.org/abs/2310.07964
Credit: @petepp2

The source studies the Erdős–Szemerédi conjecture and its links with incidence geometry, and
notes that it is still open. The conjecture: for every `ε > 0` there is `c > 0` such that every
finite nonempty set `A` of integers satisfies `|A + A| + |A · A| ≥ c |A|^{2 - ε}`.
-/

namespace OMA.S_arxiv_2310_07964

open Pointwise

/-- arXiv 2310.07964 (Erdős–Szemerédi conjecture): sums or products of a finite set of integers
are almost quadratically many. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℤ, A.Nonempty →
    c * (A.card : ℝ) ^ (2 - ε) ≤ ((A + A).card : ℝ) + (A * A).card := by
  sorry

end OMA.S_arxiv_2310_07964
