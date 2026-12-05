import Mathlib

/-!
# Cubic simple graphs have an even number of vertices

The question notes that a trivalent graph has an even number of vertices.
We formalize this fact for finite simple graphs. The question also permits
loops and multiple edges; those are outside the scope of this statement.

Source: https://mathoverflow.net/questions/263535
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_263535

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → Even n := by sorry

end OMA.S_mo_263535