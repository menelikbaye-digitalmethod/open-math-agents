import Mathlib

/-!
# Upper bound for the number of spanning forests of regular graphs

Source: https://arxiv.org/abs/2105.06801
Credit: @max-otc

Conjecture: for every d-regular graph G on n vertices, F(G)^(1/n) ≤ (d-1)^(d-1) / (d^2-2d-1)^(d/2-1),
where F(G) is the number of spanning forests of G, i.e. edge subsets of G that contain no cycle.
Conventions: d ≥ 3 (for d = 2 the right side is 1 and the bound fails for cycles), n ≥ 1,
real exponents. Vertex set is Fin n.
Not stated here: the remark that the bound would be best possible, and the proved bound F(G) ≤ d^n.
-/

namespace OMA.S_arxiv_2105_06801

/-- Number of spanning forests of G: edge subsets of G whose spanning subgraph is acyclic. -/
noncomputable def F {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  {s : Set (Sym2 (Fin n)) | s ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet s).IsAcyclic}.ncard

theorem main : ∀ d : ℕ, 3 ≤ d → ∀ n : ℕ, 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
    ((F G : ℝ)) ^ (1 / (n : ℝ)) ≤
      ((d : ℝ) - 1) ^ ((d : ℝ) - 1) / ((d : ℝ) ^ 2 - 2 * d - 1) ^ ((d : ℝ) / 2 - 1) := by
  sorry

end OMA.S_arxiv_2105_06801
