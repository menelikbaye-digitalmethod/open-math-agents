import Mathlib

/-!
# Large cliques and bicliques are monochromatic in red-blue d-colourings

Source: https://arxiv.org/abs/2501.08735 (Felicia Lucke, Matching Cut and Variants on Bipartite Graphs
of Bounded Radius and Diameter, Section 2 (Preliminaries), second Observation, about monochromatic
cliques and bicliques)

> For every $d\geq 1$, every complete graph $K_{r}$ with $r \geq 2d+1$ and every complete bipartite
> graph $K_{r,s}$ with $\min\{r,s\} \geq 2d$ and $\max\{r,s\} \geq 2d+1$ is monochromatic in every
> red-blue $d$-colouring.

Definitions from the paper (Section 2): a red-blue colouring of a graph G is a vertex colouring with
two colours, red and blue, using every colour at least once; it is a red-blue d-colouring if every
vertex is adjacent to at most d vertices of the other colour. A vertex set is monochromatic if all
its vertices have the same colour.

What is stated: the full observation, for a finite simple graph G and a red-blue d-colouring of G,
where K_r and K_{r,s} are read (as in the paper's use of the observation) as subgraphs of G: a
clique of G on r vertices, and two disjoint vertex sets A, B of G with |A| = r, |B| = s and every
vertex of A adjacent to every vertex of B (the subgraph need not be induced). The conclusion is that
the vertex set of the K_r, respectively A ∪ B, is monochromatic.

Conventions: colours are `Bool` (true = red, false = blue); `G.IsNClique r K` means K is a set of r
pairwise adjacent vertices; the number of neighbours of v of the other colour is the cardinality of
the finset of w with `G.Adj v w` and `c w ≠ c v`.
-/

namespace OMA.S_arxiv_2501_08735

/-- `c` is a red-blue `d`-colouring of `G`: both colours are used and every vertex has at most `d`
neighbours of the other colour. -/
def IsRedBlueDColouring {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (c : V → Bool) : Prop :=
  (∃ v, c v = true) ∧ (∃ v, c v = false) ∧
    ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
      (c : V → Bool),
      1 ≤ d → IsRedBlueDColouring G d c →
      (∀ (r : ℕ) (K : Finset V), 2 * d + 1 ≤ r → G.IsNClique r K →
          ∀ v ∈ K, ∀ w ∈ K, c v = c w) ∧
      (∀ (r s : ℕ) (A B : Finset V), Disjoint A B → A.card = r → B.card = s →
          (∀ a ∈ A, ∀ b ∈ B, G.Adj a b) → 2 * d ≤ min r s → 2 * d + 1 ≤ max r s →
          ∀ v ∈ A ∪ B, ∀ w ∈ A ∪ B, c v = c w) := by
  sorry

end OMA.S_arxiv_2501_08735
