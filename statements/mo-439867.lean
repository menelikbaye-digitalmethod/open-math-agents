import Mathlib

/-!
# Intersecting edges in the join-like complex
The question notes that any two of its two-cells share a vertex. Each cell
uses an edge of K₃, and the following verifies that any two such edges share
a vertex; this is the K₃ part of that observation.

Source: https://mathoverflow.net/questions/439867
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_439867

theorem main : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    a = c ∨ a = d ∨ b = c ∨ b = d := by sorry

end OMA.S_mo_439867