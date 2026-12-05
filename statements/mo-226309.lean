import Mathlib

/-!
# The negative-parameter case of a recurrence

For the recurrence in the question, if α < 0 and all Pⱼ are nonnegative,
then every Pⱼ with j ≥ 1 is zero. This rules out a normalized nonnegative
solution in the negative-parameter case; the formal statement proves the
vanishing conclusion directly.

Source: https://mathoverflow.net/questions/226309
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_226309

theorem main : ∀ α : ℝ, α < 0 → ∀ P : ℕ → ℝ,
    (∀ j, 0 ≤ P j) →
    (∀ j, 1 ≤ j → α * P j = ∑ i ∈ Finset.Icc (j + 1) (2 * j + 1), P i) →
    ∀ j, 1 ≤ j → P j = 0 := by sorry

end OMA.S_mo_226309