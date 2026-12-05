import Mathlib

/-!
# Closed form of a series with doubly exponential decay
For real a, b > 1 let s_i = a^i * (1/b)^(2^i). The question asks for a closed form of the
sum of s_i over i >= 0 (and a tight upper bound otherwise). This formalizes only the
convergence claim that the question presupposes: for all real a, b > 1 the series is summable.
No closed form or bound is formalized.

Source: https://mathoverflow.net/questions/250339
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_250339

theorem main : ∀ a b : ℝ, 1 < a → 1 < b →
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by sorry

end OMA.S_mo_250339
