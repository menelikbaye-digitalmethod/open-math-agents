import Mathlib

/-!
# Bounds on the closeness centrality of a graph

Source: https://arxiv.org/abs/2204.11283 (Thomas Britz, Xin Hu, Abdellah Islam,
Hopein Christofen Tang), abstract, Section 1 and Theorem 1.

Abstract of the source (v1): We present new bounds on the (normalised) closeness centrality
$\bar{C}_C$ of connected graphs. The main result is the fundamental and elegant new bound
$\bar{C}_C \bar{l} \geq 1$ relating the closeness centrality to the mean distance $\bar{l}$ of a
graph. [...]

Definitions (Section 1 of the source): for a connected graph `G = (V, E)` on `n` vertices,
* the normalised closeness centrality of a vertex `v` is `C(v) = (n - 1) / ∑_{w ∈ V} d(v, w)`;
* the closeness centrality of `G` is the average `C(G) = (1 / n) ∑_{v ∈ V} C(v)`;
* the mean distance of `G` is `l(G) = (1 / (n (n - 1))) ∑_{u, v ∈ V} d(u, v)`,
where `d` is the graph distance (`SimpleGraph.dist`).

Formalization notes:
* `main` is Theorem 1 of the source, the main result of its abstract: `C(G) * l(G) ≥ 1` for every
  connected graph `G`. The graph is required to have at least two vertices, so that the
  quotients above are the ones of the source (with one vertex both sums vanish).
* The later upper bound `l(G) C(G) < 2` of version 2 of the source and the density conjecture in
  its abstract are not asserted here.
-/

namespace OMA.S_arxiv_2204_11283

open Finset

variable {V : Type} [Fintype V]

/-- The sum of the distances from `v` to all vertices of `G`. -/
noncomputable def totalDistance (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ w : V, (G.dist v w : ℝ)

/-- The normalised closeness centrality of the vertex `v`: `(n - 1) / ∑_w d(v, w)`. -/
noncomputable def vertexCloseness (G : SimpleGraph V) (v : V) : ℝ :=
  ((Fintype.card V : ℝ) - 1) / totalDistance G v

/-- The (normalised) closeness centrality of `G`: the average of the vertex closeness
centralities. -/
noncomputable def closeness (G : SimpleGraph V) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v : V, vertexCloseness G v

/-- The mean distance of `G`: `(1 / (n (n - 1))) ∑_{u, v} d(u, v)`. -/
noncomputable def meanDistance (G : SimpleGraph V) : ℝ :=
  (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
    ∑ u : V, ∑ v : V, (G.dist u v : ℝ)

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V → 1 ≤ closeness G * meanDistance G := by
  sorry

end OMA.S_arxiv_2204_11283
