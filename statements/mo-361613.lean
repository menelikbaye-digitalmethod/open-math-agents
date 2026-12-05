import Mathlib

/-!
# Bandwidth of subgraphs of the planar grid

Source: https://mathoverflow.net/questions/361613
Credit: @petepp2

The bandwidth of a graph on `n` vertices is the least `b` such that the vertices can be numbered
`1, …, n` with adjacent vertices receiving numbers that differ by at most `b`. Is there a constant
`C` such that every `n`-vertex subgraph of the grid `ℤ²` has bandwidth at most `C √n`? (The
`√n × √n` grid shows this would be optimal.)

Deleting edges cannot increase the bandwidth, so it suffices to consider induced subgraphs, given by
finite vertex sets `V ⊆ ℤ²` with grid edges between points at `ℓ¹`-distance one. We state the
positive answer.
-/

namespace OMA.S_mo_361613

/-- Grid adjacency in `ℤ²`. -/
def GridAdj (p q : ℤ × ℤ) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

/-- MathOverflow 361613: every `n`-vertex subgraph of the grid has bandwidth `O(√n)`. -/
theorem main : ∃ C : ℝ, ∀ V : Finset (ℤ × ℤ), ∃ φ : V ≃ Fin V.card, ∀ u v : V,
    GridAdj u.1 v.1 → (|((φ u : ℕ) : ℤ) - (φ v : ℕ)| : ℝ) ≤ C * Real.sqrt V.card := by
  sorry

end OMA.S_mo_361613
