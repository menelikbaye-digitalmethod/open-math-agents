import Mathlib

/-!
# Contracting two edges of the square
The question states that contracting any two distinct edges of the square
produces an edge after loops and parallel edges are removed. Label vertices
by ℤ/4ℤ and edge e by {e,e+1}. For any two selected edges, the theorem
constructs a two-color labeling whose equal-color edges are exactly those
selected, and which uses both colors. Its fibers are the two contracted
vertices and both remaining edges join them.

Source: https://mathoverflow.net/questions/349386
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_349386

theorem main : ∀ e₁ e₂ : ZMod 4, e₁ ≠ e₂ →
    ∃ f : ZMod 4 → Bool, Function.Surjective f ∧
      ∀ e : ZMod 4, (f e = f (e+1) ↔ e=e₁ ∨ e=e₂) := by sorry

end OMA.S_mo_349386