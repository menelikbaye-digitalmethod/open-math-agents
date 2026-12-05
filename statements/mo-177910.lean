import Mathlib

/-!
# BFS centrality center versus closeness center in trees

Source: https://mathoverflow.net/questions/177910
Credit: @t1c1

For a vertex v of a finite tree the question proposes the centrality
B(v) = prod_{i=1}^{ecc(v)} |D_i(v)|!, where D_i(v) is the set of vertices at distance i from v,
and asks, as its example of a relation to study, whether the vertices maximizing B coincide with
the closeness center (the vertices minimizing the total distance sum_w d(v, w)). main states the
inclusion that coincidence would give: in every finite tree, every maximizer of B minimizes the
total distance. Trees are SimpleGraph.IsTree on a Fintype, d is SimpleGraph.dist.
-/

namespace OMA.S_mo_177910

/-- The number of vertices at graph distance exactly `i` from `v`. -/
noncomputable def layer {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun w => G.dist v w = i)).card

/-- The proposed centrality `B(v)`: the product of `|D_i(v)|!` over the distance layers
`D_i(v)`, `i ≥ 1`. Layers beyond the eccentricity of `v` are empty and contribute `0! = 1`,
so the product over `1 ≤ i ≤ |V|` equals the product up to the eccentricity. -/
noncomputable def bfsCentrality {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∏ i ∈ Finset.Icc 1 (Fintype.card V), (layer G v i).factorial

/-- The total distance from `v` to all vertices; the closeness center minimizes it. -/
noncomputable def totalDist {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ w, G.dist v w

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree →
    ∀ v : V, (∀ w, bfsCentrality G w ≤ bfsCentrality G v) →
      ∀ w, totalDist G v ≤ totalDist G w := by
  sorry

end OMA.S_mo_177910
