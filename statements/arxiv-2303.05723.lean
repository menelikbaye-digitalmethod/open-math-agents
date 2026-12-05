import Mathlib

/-!
# Connected split graphs are 3-admissible

Source: https://arxiv.org/abs/2303.05723 (New Results on Edge-coloring and Total-coloring of
Split Graphs)
Credit: @JeremyDevs

The abstract states: "A split graph is a graph whose vertex set can be partitioned into a clique
and an independent set. A connected graph G is said to be t-admissible if admits a special
spanning tree in which the distance between any two adjacent vertices is at most t. [...]
Split graphs are 3-admissible and can be partitioned into three subclasses: split graphs with
σ = 1, 2 or 3."

This file formalizes the sentence "Split graphs are 3-admissible": every connected finite split
graph has a spanning tree T such that any two vertices adjacent in G are at distance at most 3
in T. The edge-coloring and total-coloring characterizations for split graphs with σ = 2 are not
part of this statement.

Conventions:
* Graphs are finite simple graphs (`SimpleGraph V` with `Fintype V`).
* A split graph: some vertex set `K` is a clique and its complement is an independent set.
* A spanning tree of `G` is a subgraph `T ≤ G` on the same vertex type with `T.IsTree`;
  distances in `T` are `T.dist`.
-/

namespace OMA.S_arxiv_2303_05723

/-- `G` is a split graph: its vertices split into a clique `K` and an independent set `Kᶜ`. -/
def IsSplit {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y

/-- `G` is `t`-admissible: it has a spanning tree in which adjacent vertices of `G` are at
distance at most `t`. -/
def IsAdmissible {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ t

/-- Every connected split graph is 3-admissible. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → IsSplit G → IsAdmissible G 3 := by
  sorry

end OMA.S_arxiv_2303_05723
