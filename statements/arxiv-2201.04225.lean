import Mathlib

/-!
# Far vertices of a graph and of its complement

Source: https://arxiv.org/abs/2201.04225, Proposition 2.1 (Wayne Barrett, Emily Evans,
H. Tracy Hall and Mark Kempton, "New conjectures on algebraic connectivity and the
Laplacian spread of graphs")

For a graph `G`, let `D(G)` be the set of vertices `v` for which some vertex `x` has
`d(x, v) ≥ 3`, that is, the vertices of eccentricity at least 3 (a vertex in a different
component is at distance `∞`). For every graph `G` on `n` vertices,
`|D(G)| + |D(Gᶜ)| ≤ n`.

Distances are extended distances `SimpleGraph.edist`, which equal `⊤` between vertices in
different components.
-/

namespace OMA.S_arxiv_2201_04225

/-- The vertices of `G` that have some vertex at distance at least 3. -/
def farSet {V : Type*} (G : SimpleGraph V) : Set V :=
  {v | ∃ x, 3 ≤ G.edist x v}

/-- Proposition 2.1: `|D(G)| + |D(Gᶜ)| ≤ n` for every graph on `n` vertices. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (farSet G).ncard + (farSet Gᶜ).ncard ≤ n := by
  sorry

end OMA.S_arxiv_2201_04225
