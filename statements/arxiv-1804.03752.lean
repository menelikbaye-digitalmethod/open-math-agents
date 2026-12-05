import Mathlib

/-!
# Conjectured lower bound for the clique number of a graph

Source: https://arxiv.org/abs/1804.03752 (Clive Elphick, Pawel Wocjan), abstract, Section 1,
Conjecture 1 and Section 3.1.

Abstract of the source: It is well known that `n/(n - μ)`, where `μ` is the spectral radius of a
graph with `n` vertices, is a lower bound for the clique number. We conjecture that `μ` can be
replaced in this bound with `√(s⁺)`, where `s⁺` is the sum of the squares of the positive
eigenvalues. We prove this conjecture for various classes of graphs, including triangle-free
graphs, and for almost all graphs.

Definitions of the source: for a graph `G` with adjacency matrix `A` and eigenvalues
`μ₁ ≥ ... ≥ μₙ` (with multiplicity), `s⁺ = ∑_{μᵢ > 0} μᵢ²`; `ω(G)` is the clique number.

Formalization notes:
* `main` is the result of Section 3.1 of the source, the first class named in its abstract:
  Conjecture 1, `n / (n - √(s⁺)) ≤ ω(G)`, holds for every triangle-free graph.
* The eigenvalues of the real symmetric matrix `A` counted with multiplicity are the roots of its
  characteristic polynomial (which splits over `ℝ`), so `s⁺` is the sum of `r²` over the
  positive roots `r` of `charpoly A`, with multiplicity. `ω(G)` is `SimpleGraph.cliqueNum`.
* The source assumes no isolated vertices; the statement here allows them (it is stated for
  every finite triangle-free graph with at least one vertex).
* The other classes of graphs of the source (weakly perfect graphs, some strongly regular
  graphs, almost all graphs) and the general conjecture are not asserted here.
-/

namespace OMA.S_arxiv_1804_03752

/-- `s⁺`: the sum of the squares of the positive eigenvalues of the adjacency matrix, i.e. of
the positive roots (with multiplicity) of its characteristic polynomial. -/
noncomputable def sPlus {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ((((G.adjMatrix ℝ).charpoly.roots).filter fun r => 0 < r).map fun r => r ^ 2).sum

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.CliqueFree 3 →
    (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - Real.sqrt (sPlus G)) ≤ G.cliqueNum := by
  sorry

end OMA.S_arxiv_1804_03752
