import Mathlib

/-!
# Is a^2b^2-ab-ap a perfect square for suitable positive integers a,b?

Source: https://mathoverflow.net/questions/194216
Credit: @JeremyDevs

Question (MathOverflow 194216, 2015). Consider the expression `a^2 b^2 - a b - a p`
(`a, b ∈ ℤ⁺`), where `p ≡ 1 (mod 4)`. Question: for every prime `p ≡ 1 (mod 4)` do there exist
`a, b ∈ ℤ⁺` such that `b ≡ 3 (mod 4)` and the above expression is a perfect square?

`main` states the affirmative answer.

Conventions:
* `a, b` are positive natural numbers; the expression is computed in `ℤ` and "perfect square"
  is `IsSquare` in `ℤ` (the square of an integer).
-/

namespace OMA.S_mo_194216

/-- For every prime `p ≡ 1 (mod 4)` there are positive integers `a, b` with `b ≡ 3 (mod 4)` such
that `a^2 b^2 - a b - a p` is a perfect square. -/
theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ b % 4 = 3 ∧
    IsSquare ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - (a : ℤ) * b - (a : ℤ) * p) := by
  sorry

end OMA.S_mo_194216
