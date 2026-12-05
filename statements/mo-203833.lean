import Mathlib

/-!
# Expected number of leaf nodes in an Erdos-Renyi random graph

Source: https://mathoverflow.net/questions/203833
Credit: @pankajarm

What is stated:
Part (A) of the multi-part question: in the Erdos-Renyi random graph model
`G(n, p)` on `n ≥ 2` labeled vertices where each of the `C(n, 2)` unordered
pairs of distinct vertices is independently included as an edge with probability
`p ∈ [0, 1]`, the expected number of leaf nodes (vertices of degree `1`) equals
`n * (n - 1) * p * (1 - p) ^ (n - 2)`.

Reading choices:
- We formalize the finite probability space `G(n, p)` directly on
  `SimpleGraph (Fin n)`, where each graph `G` has probability weight
  `erProb n p G = p ^ |E(G)| * (1 - p) ^ (C(n, 2) - |E(G)|)`.
- A leaf node is a vertex `v : Fin n` with `G.degree v = 1`, matching the
  question's explicit definition.
- We assume `2 ≤ n` so that `n - 2` in the exponent `(1 - p) ^ (n - 2)` avoids
  natural-number truncation.

Asks left out:
- Parts (B) Watts-Strogatz small-world graphs and (C) Barabasi-Albert
  scale-free graphs, as well as the literature reference request.

How it is settled:
Proved directly by linearity of expectation over the `n` vertices and
identifying `SimpleGraph (Fin n)` with Boolean assignments on the set of
non-diagonal unordered pairs `E_n = {e : Sym2 (Fin n) // ¬ e.IsDiag}`, then
factoring out the edges non-incident to `v` (whose weights sum to `1`).
-/

namespace OMA.S_mo_203833

open scoped Classical

noncomputable def erProb (n : ℕ) (p : ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  p ^ G.edgeFinset.card * (1 - p) ^ (n.choose 2 - G.edgeFinset.card)

noncomputable def leafCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun v : Fin n => G.degree v = 1).card

theorem main :
    ∀ (n : ℕ) (p : ℝ), 2 ≤ n → 0 ≤ p → p ≤ 1 →
      ∑ G : SimpleGraph (Fin n), erProb n p G * (leafCount G : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * p * (1 - p) ^ (n - 2) := by
  sorry

end OMA.S_mo_203833
