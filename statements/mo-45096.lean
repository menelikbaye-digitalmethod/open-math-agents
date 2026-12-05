import Mathlib

/-!
# Solutions of n! + 1 = m^2 (Brocard's problem), finite range

The question observes that 4! + 1 = 5^2, 5! + 1 = 11^2 and 7! + 1 = 71^2, reports that no other
solution has m < 10^9, and asks whether there are others. Since m < 10^9 forces n <= 19, this file
formalizes only the finite verification: for every n <= 20, n! + 1 is a perfect square exactly
when n is 4, 5 or 7. (The full Brocard problem is open and is not formalized.)

Source: https://mathoverflow.net/questions/45096
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_45096

theorem main : ∀ n : ℕ, n ≤ 20 →
    ((∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7) := by sorry

end OMA.S_mo_45096
