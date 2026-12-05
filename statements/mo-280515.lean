import Mathlib

/-!
# Universal cubic forms
The question recalls that `x_1^3 + ... + x_9^3` is a universal cubic form, i.e. it represents
every integer (by the solution of Waring's problem for cubes, together with negation for
negative integers). This file formalizes exactly that stated fact: for every integer `n` there
are integers `x_1, ..., x_9` with `x_1^3 + ... + x_9^3 = n`.
The classification question for universal cubic forms is not formalized.

Source: https://mathoverflow.net/questions/280515

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_280515

theorem main : ∀ n : ℤ, ∃ x : Fin 9 → ℤ, ∑ i, (x i) ^ 3 = n := by sorry

end OMA.S_mo_280515
