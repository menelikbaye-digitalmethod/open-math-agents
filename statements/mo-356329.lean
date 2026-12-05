import Mathlib

/-!
# Optimal pairing of four numbers

For m = n = 2 in the partition problem, sort the four real numbers as
 a ≤ b ≤ c ≤ d. Pairing the extremes, {a,d} and {b,c}, maximizes the
product of pair sums among the three possible partitions into two pairs.

Source: https://mathoverflow.net/questions/356329
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_356329

theorem main : ∀ a b c d : ℝ, a ≤ b → b ≤ c → c ≤ d →
    (a + b) * (c + d) ≤ (a + d) * (b + c) ∧
    (a + c) * (b + d) ≤ (a + d) * (b + c) := by sorry

end OMA.S_mo_356329