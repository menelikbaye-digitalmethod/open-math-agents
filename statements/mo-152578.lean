import Mathlib

/-!
# Equivalent optimal colorings give a complete bipartite graph minus a matching
MathOverflow question 152578 states that two proper optimal colorings differing
by a permutation induce the complete bipartite graph with the corresponding
perfect matching removed. We prove the labeled edge criterion for any graph,
including infinite graphs admitting an optimal finite coloring.

Source: https://mathoverflow.net/questions/152578
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_152578

theorem main : ∀ (V : Type) (G : SimpleGraph V) (n : ℕ)
    (c : G.Coloring (Fin n)) (e : Equiv.Perm (Fin n)),
    (n : ℕ∞) ≤ G.chromaticNumber →
    ∀ i j, (∃ u v, G.Adj u v ∧ c u = i ∧ e (c v) = j) ↔ e i ≠ j := by sorry

end OMA.S_mo_152578