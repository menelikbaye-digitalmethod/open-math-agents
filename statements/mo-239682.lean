import Mathlib

/-!
For distinct unitary characters of Z, the normalized inner product over an
interval of n consecutive nonnegative integers has absolute value at most
2/(n|r−1|), independently of the interval's starting point. Here r is the
ratio of the two character values at 1. This gives the quantitative
orthogonality in the Z example discussed in the question.

Source: https://mathoverflow.net/questions/239682
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239682

theorem main : ∀ (r : ℂ) (s n : ℕ), ‖r‖ = 1 → r ≠ 1 → 0 < n →
    ‖(∑ j ∈ Finset.range n, r ^ (s+j)) / (n : ℂ)‖ ≤
      2 / ((n : ℝ) * ‖r - 1‖) := by sorry

end OMA.S_mo_239682