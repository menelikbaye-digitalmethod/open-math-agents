import Mathlib

/-! Kieran Clancy, Michael Haythorpe, Alex Newcombe and Ed Pegg Jr.,
*There are no Cubic Graphs on 26 Vertices with Crossing Number 10 or 11*,
arXiv:1804.10336v2, Conjecture 3. -/

namespace OMA.S_arxiv_1804_10336

open scoped Classical

/-- Each unoriented edge is represented once, with its smaller endpoint first. -/
abbrev DrawingEdge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- The ordinary plane crossing number is at most `k` if there is a drawing
with at most `k` intersections away from vertices, counted for each unordered
pair of distinct edges, as in Section 1. Edges may be arbitrary simple arcs. -/
def drawsWithAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∃ pos : Fin n ↪ ℝ × ℝ,
    ∃ arc : (e : DrawingEdge G) → Path (pos e.val.1) (pos e.val.2),
      (∀ e, Function.Injective (arc e)) ∧
      (∀ e t, t ∈ Set.Ioo (0 : unitInterval) 1 → ∀ v, arc e t ≠ pos v) ∧
      ∃ intersections : Finset (Set (DrawingEdge G) × (ℝ × ℝ)),
        intersections.card ≤ k ∧
        ∀ e f, e ≠ f → ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
          ∀ u ∈ Set.Ioo (0 : unitInterval) 1, arc e t = arc f u →
            (({e, f} : Set (DrawingEdge G)), arc e t) ∈ intersections

/-- The smallest order of a simple connected cubic graph of crossing number
exactly twelve is thirty. The paper gives a thirty-vertex witness in Figure 5. -/
theorem main :
    IsLeast {n : ℕ | ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.IsRegularOfDegree 3 ∧
      drawsWithAtMost G 12 ∧ ¬ drawsWithAtMost G 11} 30 := by
  sorry

end OMA.S_arxiv_1804_10336
