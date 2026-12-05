import OMAStatements.S_wp_cycle_double_cover_conjecture
import Mathlib

/-!
# Cycle double cover conjecture: the 4-edge-connected case and the open remainder

Credit: @mht77

The target says that every bridgeless finite simple graph has a cycle double cover: a finite
list of cycles of the graph such that every edge lies on exactly two cycles of the list, counted
with multiplicity. This file splits it by edge-connectivity, using Mathlib's
`SimpleGraph.IsEdgeConnected`: `G.IsEdgeConnected 4` says that any two vertices stay joined by a
walk after deleting any set of fewer than 4 edges.

* `H1` (known theorem): every 4-edge-connected graph has a cycle double cover;
* `H2` (open): a bridgeless graph that is not 4-edge-connected has a cycle double cover.

Literature. `H1` is a consequence of Jaeger's theorem that a 4-edge-connected graph has a
nowhere-zero 4-flow (F. Jaeger, Flows and generalized coloring theorems in graphs, J. Combin.
Theory Ser. B 26 (1979) 205-216; R. Diestel, Graph Theory, Proposition 6.4.4, via the
tree-packing theorem of Nash-Williams (1961) and Tutte (1961)). A graph with a nowhere-zero
4-flow is the union of two even subgraphs `C1` and `C2` (Diestel, Proposition 6.4.5 (i)); then
`C1`, `C2` and their symmetric difference are three even subgraphs covering every edge exactly
twice, and each of them is an edge-disjoint union of cycles by Veblen's theorem (1912). That
graphs with a 4-flow have a cycle double cover is Exercise 17 of Chapter 6 in Diestel's book.
These are known results. `H2` is the part of the conjecture that is still open; nothing about it
is claimed here.
-/

namespace OMA.R_wp_cycle_double_cover_conjecture_R1

open Classical in
/-- A 4-edge-connected graph has a cycle double cover (via Jaeger's 4-flow theorem). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsEdgeConnected 4 →
    ∃ L : List (Σ v : V, G.Walk v v), (∀ c ∈ L, c.2.IsCycle) ∧
      ∀ e ∈ G.edgeSet, (L.filter fun c => decide (e ∈ c.2.edges)).length = 2

open Classical in
/-- The open remainder of the conjecture: the graph is not 4-edge-connected. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    ∃ L : List (Σ v : V, G.Walk v v), (∀ c ∈ L, c.2.IsCycle) ∧
      ∀ e ∈ G.edgeSet, (L.filter fun c => decide (e ∈ c.2.edges)).length = 2

theorem main : H1 → H2 → type_of% @OMA.S_wp_cycle_double_cover_conjecture.main := by
  intro h1 h2 V _ G hb
  by_cases h4 : G.IsEdgeConnected 4
  · exact h1 V G h4
  · exact h2 V G hb h4

end OMA.R_wp_cycle_double_cover_conjecture_R1
