import Mathlib

/-!
# Degree conditions for embedding trees

Source: https://arxiv.org/abs/1805.07338
Credit: @max-otc

Claim (conjecture): every n-vertex graph with minimum degree at least k/2 and maximum
degree at least 2k contains every tree with k edges as a subgraph.
Conventions: graphs are simple graphs on Fin n with n ≥ 1 (so minDegree is meaningful).
A tree with k edges is a tree on Fin (k+1). The condition 'minimum degree ≥ k/2' is
written as k ≤ 2 * minDegree. Containment as a subgraph is an injective map on vertices
sending edges to edges.
Not stated here: the approximate results for bounded degree trees and dense hosts, and the
Erdős–Sós and 2/3 conjectures.
-/

namespace OMA.S_arxiv_1805_07338

theorem main : ∀ (k n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    k ≤ 2 * G.minDegree → 2 * k ≤ G.maxDegree →
    ∀ T : SimpleGraph (Fin (k + 1)), T.IsTree →
      ∃ f : Fin (k + 1) → Fin n, Function.Injective f ∧
        ∀ u v, T.Adj u v → G.Adj (f u) (f v) := by
  sorry

end OMA.S_arxiv_1805_07338
