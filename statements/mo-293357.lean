import Mathlib

/-!
# Gaps between integers with prescribed prime factors

Source: https://mathoverflow.net/questions/293357
Credit: @zarnab222-dev

The source opens with: It is known that the gap between consecutive sums of two squares, say s, s',
is at most O(s^(1/4)).
This states that bound: there is a constant C such that whenever 1 <= s < s' are sums of two
squares of natural numbers with no sum of two squares strictly between them, s' - s <= C s^(1/4)
(real exponent 1/4). The condition s >= 1 excludes the pair 0, 1, for which the bound cannot hold.
-/

namespace OMA.S_mo_293357

/-- `n` is a sum of two squares of natural numbers. -/
def IsSumTwoSq (n : ℕ) : Prop := ∃ a b : ℕ, n = a ^ 2 + b ^ 2

theorem main : ∃ C : ℝ, ∀ s s' : ℕ, 1 ≤ s → IsSumTwoSq s → IsSumTwoSq s' → s < s' →
    (∀ u : ℕ, s < u → u < s' → ¬ IsSumTwoSq u) →
    ((s' - s : ℕ) : ℝ) ≤ C * (s : ℝ) ^ ((1 : ℝ) / 4) := by
  sorry

end OMA.S_mo_293357
