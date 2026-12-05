import Mathlib

/-!
For n = 2 the question's restriction on equal radii is automatic. The
configuration space has elementary coordinates a = z₁, r = z₂/z₁: the
original conditions z₁,z₂ ≠ 0 and z₁ ≠ z₂ are equivalent to a ≠ 0,
r ≠ 0,1, and z₂ = a r. This is the algebraic content of the product
description C× × (C \ {0,1}).

Source: https://mathoverflow.net/questions/235975
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235975

theorem main : ∀ a b : ℂ,
    (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ↔ a ≠ 0 ∧ b / a ≠ 0 ∧ b / a ≠ 1) ∧
    (a ≠ 0 → a * (b / a) = b) := by sorry

end OMA.S_mo_235975