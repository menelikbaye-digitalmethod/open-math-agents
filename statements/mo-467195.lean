import Mathlib

/-!
# A sequence linked to irrationality
For `0 < c < 1` and `x` real, the question defines `u_0 = x`, `u_{n+1} = u_n + (1 - c)` if
`u_n <= c`, and `u_{n+1} = u_n - c` if `u_n > c`, and asks about `min {u_n : n <= N}` and
the frequency of `n <= N` with `u_n >= c`.

This file formalizes only a preliminary structural fact, not those two questions: for a
starting value `x` in `(0, 1]` the sequence is the rotation of the circle by `-c`, namely
`u_n = (x - n c) - ceil(x - n c) + 1`, the representative of `x - n c` modulo `1` in `(0, 1]`.

Source: https://mathoverflow.net/questions/467195

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_467195

theorem main : ∀ (c x : ℝ) (u : ℕ → ℝ), 0 < c → c < 1 → 0 < x → x ≤ 1 → u 0 = x →
    (∀ n, u n ≤ c → u (n + 1) = u n + (1 - c)) →
    (∀ n, c < u n → u (n + 1) = u n - c) →
    ∀ n : ℕ, u n = (x - n * c) - (⌈x - n * c⌉ : ℝ) + 1 := by sorry

end OMA.S_mo_467195
