import Mathlib

namespace OMA.S_arxiv_2512_22413

/-- Sierpiński and Schinzel's Hypothesis H1 for the rows of the prime square. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ (n * (n - i) + j).Prime := by
  sorry

end OMA.S_arxiv_2512_22413
