import Mathlib

/-!
# A guaranteed distinct adjacent pair in a binary sequence

In the first question, when a = 2 and b > 0, the sequence contains both
labels. Any finite binary sequence containing both labels has two adjacent
distinct entries, so the requested event occurs for every such sequence.
This formalizes the combinatorial assertion without a probability measure.

Source: https://mathoverflow.net/questions/182948
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_182948

theorem main : ∀ n : ℕ, ∀ f : ℕ → Bool,
    (∃ i ≤ n, f i = true) → (∃ j ≤ n, f j = false) →
    ∃ k < n, f k ≠ f (k + 1) := by sorry

end OMA.S_mo_182948