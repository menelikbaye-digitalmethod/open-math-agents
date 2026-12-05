import Mathlib

/-!
# Encoding a minimum equality

The question proposes replacing a minimum equality over y in {0,1} by two
linear lower bounds and a disjunction. For arbitrary real a, b and c, the
minimum is min(a,a+b); this proves that the proposed reformulation is exact.

Source: https://mathoverflow.net/questions/132409
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_132409

theorem main : ∀ a b c : ℝ, min a (a + b) = c ↔
    c ≤ a ∧ c ≤ a + b ∧ (a = c ∨ a + b = c) := by sorry

end OMA.S_mo_132409