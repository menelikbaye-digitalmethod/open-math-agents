import OMAStatements.S_opg_decomposing_a_connected_graph_into_paths
import Mathlib

/-!
# Gallai's path decomposition conjecture: the 2-degenerate case and the open remainder

Credit: @mht77

The target says that every connected simple graph on `n` vertices decomposes into `m` paths
with `2 * m ≤ n + 1`. This file splits it by degeneracy. A graph is 2-degenerate when every
subgraph has a vertex of degree at most 2; equivalently, every nonempty set `S` of vertices
contains a vertex with at most 2 neighbours inside `S`. This is written out inline as
`∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2` (the vertex type is finite,
so `Set.ncard` is the number of elements).

* `H1` (known theorem): every connected 2-degenerate graph has such a decomposition;
* `H2` (open): every connected graph that is not 2-degenerate has such a decomposition.

Literature. `H1` is a theorem of N. Anto and M. Basavaraju, Gallai's Path Decomposition for
2-degenerate Graphs, Discrete Mathematics and Theoretical Computer Science vol. 25:1 (2023),
arXiv 2211.07159. They prove more: a connected 2-degenerate graph on `n` vertices decomposes
into at most `n / 2` (rounded down) paths unless it is a triangle. The class of 2-degenerate
graphs contains the forests, the outerplanar graphs, the series-parallel graphs and the planar
graphs of girth at least 5. `H2` is the part of Gallai's conjecture that this theorem does not
cover; nothing about it is claimed here.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R1

open OMA.S_opg_decomposing_a_connected_graph_into_paths

/-- Anto and Basavaraju (2023): a connected 2-degenerate graph on `n` vertices decomposes into
`m` paths with `2 * m ≤ n + 1`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- The open remainder of the conjecture: the graph is not 2-degenerate. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ¬ (∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2) →
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_decomposing_a_connected_graph_into_paths.main := by
  intro h1 h2 V _ G hc
  by_cases hd : ∀ S : Set V, S.Nonempty → ∃ v ∈ S, (S ∩ G.neighborSet v).ncard ≤ 2
  · exact h1 V G hc hd
  · exact h2 V G hc hd

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R1
