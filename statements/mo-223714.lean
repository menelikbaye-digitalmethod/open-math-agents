import Mathlib

/-!
# The abc triple of highest known quality

The quality of a triple `(a, b, c)` of coprime positive integers with `a + b = c` is
`q(a,b,c) = log c / log rad(abc)`. The question states that the triple with the highest known
quality is `(2, 3^10 * 109, 23^5)` with `q(a,b,c) = 1.6299...`.

This file formalizes exactly this stated fact about the explicit triple: it is a coprime triple
with `a + b = c`, and its quality lies in `[1.6299, 1.63)`. The actual question (explicit upper
bounds from Mochizuki's work) is not formalized.

Source: https://mathoverflow.net/questions/223714

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_223714

/-- The radical of a natural number: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

theorem main :
    (2 + 3 ^ 10 * 109 = 23 ^ 5) ∧
    Nat.Coprime 2 (3 ^ 10 * 109) ∧ Nat.Coprime (3 ^ 10 * 109) (23 ^ 5) ∧ Nat.Coprime 2 (23 ^ 5) ∧
    (1.6299 : ℝ) ≤ Real.log ((23 : ℝ) ^ 5) / Real.log (rad (2 * (3 ^ 10 * 109) * 23 ^ 5) : ℝ) ∧
    Real.log ((23 : ℝ) ^ 5) / Real.log (rad (2 * (3 ^ 10 * 109) * 23 ^ 5) : ℝ) < 1.63 := by
  sorry

end OMA.S_mo_223714
