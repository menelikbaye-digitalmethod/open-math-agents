import Mathlib

/-!
# Sum of floor(iP/Q) over a full residue range

The question concerns sums of floor(iP/Q) for i = 0, ..., N with P, Q coprime
positive integers, and notes that for N = Q - 1 there is a simple well-known
closed form. This file formalizes exactly that special case N = Q - 1: for
coprime positive P and Q, the sum of floor(iP/Q) over i = 0, ..., Q - 1 equals
(P - 1)(Q - 1) / 2, stated without division as twice the sum.
It does not address the general N or the weighted sums asked about.

Source: https://mathoverflow.net/questions/51132
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_51132

theorem main : ∀ P Q : ℕ, 0 < P → 0 < Q → Nat.Coprime P Q →
    2 * ∑ i ∈ Finset.range Q, (i * P) / Q = (P - 1) * (Q - 1) := by sorry

end OMA.S_mo_51132
