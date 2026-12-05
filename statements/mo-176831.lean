import Mathlib

/-!
# MathOverflow 176831: irreducibility of X^n - a and the exceptional case a in -4 Q^4

Source: https://mathoverflow.net/questions/176831
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question recalls the theorem (Lang, Algebra VI Theorem 9.1): X^n - a over Q is irreducible if a
is not a p-th power for every prime p dividing n and, when 4 divides n, a is not in -4 Q^4.
This file formalizes the case n = 4 showing that the last clause is needed: for every nonzero
rational q, a = -4 q^4 is not a square in Q (so not a p-th power for the only prime p = 2 dividing 4),
yet X^4 - a is not irreducible in Q[X]. The question's actual ask (a lower bound for factor degrees)
is not formalized.
-/

namespace OMA.S_mo_176831

open Polynomial

theorem main : ∀ q : ℚ, q ≠ 0 →
    (¬ ∃ r : ℚ, r ^ 2 = -4 * q ^ 4) ∧
    ¬ Irreducible ((X : ℚ[X]) ^ 4 - C (-4 * q ^ 4)) := by sorry

end OMA.S_mo_176831
