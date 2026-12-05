import Mathlib

/-!
# MathOverflow 192308: roots and values of P(x) = sum_{s in S} (x-s)^((p-1)/2) over F_p

Source: https://mathoverflow.net/questions/192308
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question studies the number of roots and the number of values of
P(x) = sum_{s in S} (x - s)^((p-1)/2) on F_p for a set S of size n. It states the case n = 1:
there is just one root and three values are attained. This file formalizes exactly that case
n = 1 (S = {s}) for every odd prime p and every s in F_p: the polynomial function
x |-> (x - s)^((p-1)/2) on F_p has exactly one root, and takes exactly three distinct values.
-/

namespace OMA.S_mo_192308

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ s : ZMod p,
    (Finset.univ.filter (fun x : ZMod p => (x - s) ^ ((p - 1) / 2) = 0)).card = 1 ∧
    (Finset.univ.image (fun x : ZMod p => (x - s) ^ ((p - 1) / 2))).card = 3 := by sorry

end OMA.S_mo_192308
