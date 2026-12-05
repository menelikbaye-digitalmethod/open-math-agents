import Mathlib

/-!
# Bipartite graphs with alternating edge colorings

Source: https://mathoverflow.net/questions/331510 (asked May 2019).

The question looks for graphs with these properties: the graph is bipartite with vertex
classes `A` and `B`; every edge has one of two colours `x` and `y`; every `A`-vertex lies on
exactly `p_x` edges of colour `x` and `p_y` edges of colour `y`; every `B`-vertex lies on
exactly `q_x` edges of colour `x` and `q_y` edges of colour `y`; and the colour ratios point
in opposite directions, `p_x / p_y > 1` but `q_x / q_y < 1`. A special case suggested in the
question is `p = q`, `p_x = q_y`, `p_y = q_x`. The asker found only the Bethe lattice (an
infinite tree) and the finite Cayley tree, and asks: Are there others as well?

Reading. Counting the edges of each colour from both sides shows that no finite graph meets
the degree conditions at every vertex, and the comments point out that many trees work. So
others is read as graphs that are not trees: we state that some
connected graph satisfies the conditions at every vertex (no boundary vertices are exempt)
and contains a cycle. The witness is even required to lie in the special case, which only
makes the claim stronger. The general characterization (which graphs satisfy the
conditions) is not stated.

Encoding. `G` is the graph and `Gx ≤ G` is its subgraph of `x`-coloured edges, so the
`y`-coloured edges form `G \ Gx`. The set `A` is one class of the bipartition and its
complement is the other. Degrees are counted with `Set.encard`, which is infinite for an
infinite neighbour set, so the equalities force all degrees to be finite. The ratio
conditions are written as `0 < p_y < p_x` and `q_x < q_y` (which forces `q_y > 0`).

This file only states the claim; it proves nothing.
-/

namespace OMA.S_mo_331510

/-- MathOverflow 331510: there is a connected graph which is not a tree (it is not acyclic),
with a bipartition into `A` and its complement and an edge colouring by `x` (the edges of
`Gx`) and `y` (the edges of `G \ Gx`), such that every vertex of `A` has `px` edges of colour
`x` and `py` of colour `y`, every other vertex has `qx` of colour `x` and `qy` of colour `y`,
`px / py > 1`, `qx / qy < 1`, and moreover `px = qy` and `py = qx`. -/
theorem main : ∃ (V : Type) (G Gx : SimpleGraph V) (A : Set V) (px py qx qy : ℕ),
    Gx ≤ G ∧ (∀ u v, G.Adj u v → (u ∈ A ↔ v ∉ A)) ∧
    0 < py ∧ py < px ∧ qx < qy ∧ px = qy ∧ py = qx ∧
    (∀ v ∈ A, (Gx.neighborSet v).encard = px ∧ ((G \ Gx).neighborSet v).encard = py) ∧
    (∀ v ∉ A, (Gx.neighborSet v).encard = qx ∧ ((G \ Gx).neighborSet v).encard = qy) ∧
    G.Connected ∧ ¬ G.IsAcyclic := by
  sorry

end OMA.S_mo_331510
