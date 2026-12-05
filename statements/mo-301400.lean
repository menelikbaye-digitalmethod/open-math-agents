import Mathlib

/-!
# Isometric Ramsey number of the directed path on 3 vertices

Source: https://mathoverflow.net/questions/301400
Credit: @zarnab222-dev

The source writes Gamma => H when every orientation of the graph Gamma contains an isometric and
isomorphic copy of the digraph H, defines IR(H) as the smallest number of vertices of a graph Gamma with
Gamma => H, and observes that Gamma => I_n holds iff every orientation of Gamma contains two vertices at
distance n-1 in Gamma linked by a directed path of length n-1. It states: it can be shown that
IR(I_3) = 5, where C_5 => I_3 since each orientation of C_5 contains a directed path of length 2.
This states IR(I_3) = 5: the 5-cycle satisfies C_5 => I_3, and no simple graph on k < 5 vertices does.
Conventions: an orientation of G is a relation O contained in the adjacency of G that picks exactly
one direction of every edge; Gamma => I_3 is taken in the observed form: every orientation has vertices
a, b, c with a -> b -> c and graph distance 2 between a and c (SimpleGraph.dist); C_5 is Mathlib
cycleGraph 5, and graphs on k vertices are graphs on Fin k.
-/

namespace OMA.S_mo_301400

/-- `O` is an orientation of `G`: it uses only edges of `G` and picks exactly one direction of each. -/
def IsOrientation {V : Type} (G : SimpleGraph V) (O : V → V → Prop) : Prop :=
  (∀ u v, O u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (O u v ↔ ¬ O v u)

/-- `G => I_3`: every orientation contains a directed path a -> b -> c with a, c at distance 2. -/
def ArrowsI3 {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ O : V → V → Prop, IsOrientation G O → ∃ a b c : V, O a b ∧ O b c ∧ G.dist a c = 2

theorem main : ArrowsI3 (SimpleGraph.cycleGraph 5) ∧
    ∀ k < 5, ∀ G : SimpleGraph (Fin k), ¬ ArrowsI3 G := by
  sorry

end OMA.S_mo_301400
