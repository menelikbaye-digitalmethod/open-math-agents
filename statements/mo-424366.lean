import Mathlib

/-!
# The three-vertex triangle-free case

For n=3 in the question, every graph on four vertices is either K₄ or has
three vertices that do not form a triangle. Indeed, if the graph is not
complete, choose a nonedge and any third vertex. This proves m(3) ≤ 4.

Source: https://mathoverflow.net/questions/424366
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_424366

theorem main : ∀ G : SimpleGraph (Fin 4),
    (∀ a b, a ≠ b → G.Adj a b) ∨
    (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) := by sorry

end OMA.S_mo_424366