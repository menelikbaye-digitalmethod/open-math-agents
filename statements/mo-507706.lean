import Mathlib

/-!
# The F_3 polynomial encoding of graph 3-colouring

Source: https://mathoverflow.net/questions/507706
Credit: @zarnab222-dev

For a graph G = (V, E) the question introduces a variable x_v for each vertex, the equation
(x_u - x_v - 1)(x_u - x_v - 2) = 0 for each edge uv, and the field equation x_v^3 - x_v = 0 for
each vertex, over F_3 (the field equations are added to avoid working over the algebraic
closure), and states: The solution of this polynomial system is equivalent to graph 3 coloring.
This file states that equivalence for a finite simple graph G and solutions taken in an
arbitrary field K of characteristic 3 (so F_3 itself and its algebraic closure are covered):
the system has a solution in K^V if and only if G is 3-colourable.
-/

namespace OMA.S_mo_507706

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (K : Type) [Field K] [CharP K 3],
    (∃ x : V → K, (∀ u v, G.Adj u v → (x u - x v - 1) * (x u - x v - 2) = 0) ∧
        ∀ v, x v ^ 3 - x v = 0) ↔ G.Colorable 3 := by
  sorry

end OMA.S_mo_507706
