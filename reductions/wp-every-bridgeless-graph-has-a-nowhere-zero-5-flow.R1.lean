import OMAStatements.S_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow
import Mathlib

/-!
# Nowhere-zero 5-flows: the 4-edge-connected case and the open remainder

Credit: @mht77

The target says that every bridgeless finite simple graph has a nowhere-zero 5-flow, encoded as
an antisymmetric function `f : V → V → ℤ` that vanishes off the edges, satisfies
`0 < |f u v| < 5` on the edges and `∑ v, f u v = 0` at every vertex. This file splits it by
edge-connectivity, using Mathlib's `SimpleGraph.IsEdgeConnected`: `G.IsEdgeConnected 4` says that
any two vertices stay joined by a walk after deleting any set of fewer than 4 edges.

* `H1` (known theorem): every 4-edge-connected graph has a nowhere-zero 5-flow;
* `H2` (open): a bridgeless graph that is not 4-edge-connected has a nowhere-zero 5-flow.

Literature. `H1` follows from Jaeger's theorem that a 4-edge-connected graph has a nowhere-zero
4-flow, which is in particular a nowhere-zero 5-flow: F. Jaeger, Flows and generalized coloring
theorems in graphs, J. Combin. Theory Ser. B 26 (1979) 205-216; see R. Diestel, Graph Theory,
Proposition 6.4.4, where it is derived from the tree-packing theorem of Nash-Williams (1961) and
Tutte (1961) (Theorem 2.4.1 and Corollary 2.4.2 there). It is a known result. `H2` is the part of
Tutte's 5-flow conjecture that is still open; nothing about it is claimed here.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1

/-- Jaeger (1979): a 4-edge-connected graph has a nowhere-zero 4-flow, hence a 5-flow. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsEdgeConnected 4 →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

/-- The open remainder of the conjecture: the graph is not 4-edge-connected. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow.main := by
  intro h1 h2 V _ G hb
  by_cases h4 : G.IsEdgeConnected 4
  · exact h1 V G h4
  · exact h2 V G hb h4

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1
