import Mathlib

/-!
# Cranston's odd-coloring conjecture fails for c = 4

Source: https://arxiv.org/abs/2212.06563

From the abstract (On odd colorings of sparse graphs): an odd c-coloring of a graph is a proper
c-coloring such that each non-isolated vertex has a color appearing an odd number of times
within its open neighborhood. Cranston conjectured that every graph G with maximum average
degree mad(G) < 4c/(c+2) (where c ≥ 4) has an odd c-coloring. The abstract states:
For the case of c=4, Cranston's conjecture is not true, as evidenced by the existence of a
counterexample: a graph whose every block is a 5-cycle.

`main` states that Cranston's conjecture is false for `c = 4`: there is a finite simple graph
with `mad(G) < 4 * 4 / (4 + 2) = 8/3` that has no odd 4-coloring. A disproof of `main` would
show that every finite graph with `mad(G) < 8/3` has an odd 4-coloring.

Formalization notes:
* Graphs are finite simple graphs `G : SimpleGraph V` on a `Fintype` vertex type `V : Type`.
* `avgDegOn G S` is the average degree of the induced subgraph `G[S]`: the number of ordered
  pairs `(u, w)` of adjacent vertices of `S` (the degree sum of `G[S]`, twice its number of
  edges) divided by `|S|`.
* `mad(G)` is the maximum of the average degree over all nonempty subgraphs; deleting edges
  never increases the average degree, so the maximum is attained by an induced subgraph, and
  for a finite graph the maximum is attained. Hence `mad(G) < r` is stated as `MadLt G r`:
  every nonempty `S` has `avgDegOn G S < r`.
* `IsOddColoring G c f`: `f : V → Fin c` is proper, and every vertex with at least one
  neighbor has a color `a` such that the number of neighbors `u` with `f u = a` is odd.
* `CranstonConjecture c` is the conjecture for a fixed number of colors `c`, with the bound
  `4c/(c+2)` computed in `ℚ`.
-/

namespace OMA.S_arxiv_2212_06563

/-- Average degree of the induced subgraph `G[S]` (degree sum divided by `|S|`). -/
def avgDegOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℚ :=
  (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card : ℚ) / S.card

/-- `mad(G) < r`: every nonempty induced subgraph has average degree less than `r`. -/
def MadLt {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℚ) : Prop :=
  ∀ S : Finset V, S.Nonempty → avgDegOn G S < r

/-- `f` is an odd `c`-coloring of `G`. -/
def IsOddColoring {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : ℕ) (f : V → Fin c) : Prop :=
  (∀ u v, G.Adj u v → f u ≠ f v) ∧
    ∀ v, (∃ u, G.Adj v u) →
      ∃ a : Fin c, Odd ((Finset.univ.filter (fun u => G.Adj v u ∧ f u = a)).card)

/-- Cranston's conjecture for `c` colors: `mad(G) < 4c/(c+2)` implies an odd `c`-coloring. -/
def CranstonConjecture (c : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    MadLt G (4 * (c : ℚ) / ((c : ℚ) + 2)) → ∃ f : V → Fin c, IsOddColoring G c f

theorem main : ¬ CranstonConjecture 4 := by
  sorry

end OMA.S_arxiv_2212_06563
