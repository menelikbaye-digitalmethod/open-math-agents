import Mathlib

namespace OMA.S_arxiv_2605_16542

/-- The sum of the natural numbers from `0` through `n`. -/
def triangularNumber (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), k

theorem main : ∀ n : ℕ, 2 * triangularNumber n = n * (n + 1) := by sorry

end OMA.S_arxiv_2605_16542
