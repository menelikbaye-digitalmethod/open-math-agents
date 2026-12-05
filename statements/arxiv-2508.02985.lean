import Mathlib

/-!
# Chromatic discrepancy of triangle-free graphs

Source: T. Corsini, L. Picasarri-Arrieta, T. Pierron, F. Pirot and E. Robinson,
*Chromatic discrepancy of locally s-colourable graphs*, https://arxiv.org/abs/2508.02985
(Theorem 1.1)

## The problem (as the source states it)

For a graph $G$ and a proper colouring $\sigma$ of $G$, the discrepancy of $\sigma$ is
$$\varphi_\sigma(G) = \max_{H \subseteq_I G} \bigl(|\sigma(V(H))| - \chi(H)\bigr),$$
the maximum over induced subgraphs $H$ of $G$. The chromatic discrepancy $\varphi(G)$ is the
minimum of $\varphi_\sigma(G)$ over all proper colourings $\sigma$ of $G$.

Aravind, Kalyanasundaram, Sandeep and Sivadasan asked whether
$\varphi(G) \ge \chi(G) - \omega(G)$ for every graph $G$. This was refuted for $K_4$-free
graphs, which left the triangle-free case: there the bound
$\varphi(G) \ge \chi(G) - \log_2 \chi(G) - 1$ was known, and the question was whether the
logarithmic term can be replaced by a constant. The source answers it positively:

**Theorem 1.1.** Every triangle-free graph $G$ satisfies $\varphi(G) \ge \chi(G) - 2$.

The bound is attained by the Mycielski graphs.

## Formalization notes

* Graphs are finite: the vertex type `V` is a `Fintype`. Triangle-free is `G.CliqueFree 3`.
* A proper colouring is any map `σ : V → C` into an arbitrary colour type `C` with
  `σ u ≠ σ v` whenever `u` and `v` are adjacent.
* An induced subgraph is `G.induce S` for a vertex set `S : Set V`, and
  $|\sigma(V(H))|$ is `(σ '' S).ncard`.
* $\varphi(G) \ge \chi(G) - 2$ says exactly that for every proper colouring `σ` some induced
  subgraph `H = G.induce S` has $|\sigma(S)| - \chi(H) \ge \chi(G) - 2$. All quantities are
  finite natural numbers here, and the inequality is written additively,
  `χ(G) + χ(G[S]) ≤ |σ(S)| + 2`, in `ℕ∞` (the type of `SimpleGraph.chromaticNumber`), which
  avoids truncated subtraction.
-/

namespace OMA.S_arxiv_2508_02985

/-- **Theorem 1.1** of arXiv:2508.02985: every finite triangle-free graph `G` has chromatic
discrepancy at least `χ(G) - 2`. That is, for every proper colouring `σ` of `G` there is a
vertex set `S` whose induced subgraph `H = G.induce S` satisfies
`|σ(S)| - χ(H) ≥ χ(G) - 2`, written additively. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
      ∀ (C : Type) (σ : V → C), (∀ u v, G.Adj u v → σ u ≠ σ v) →
        ∃ S : Set V,
          G.chromaticNumber + (G.induce S).chromaticNumber ≤ ((σ '' S).ncard : ℕ∞) + 2 := by
  sorry

end OMA.S_arxiv_2508_02985
