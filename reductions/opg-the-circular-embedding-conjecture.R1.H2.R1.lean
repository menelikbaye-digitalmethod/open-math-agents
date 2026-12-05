import OMAReductions.R_opg_the_circular_embedding_conjecture_R1

-- Credit: @Oceanswave

/-!
# The Circular Embedding Conjecture (Non-Cycle 2-Connected Graphs): `Fin n` Reduction, `n ≥ 4`, and Branch Vertex

`opg-the-circular-embedding-conjecture.R1.H2` asks that every finite 2-connected non-cycle
simple graph `G` on an arbitrary finite vertex type `V : Type` admits a circular embedding.

This reduction establishes four unconditional structural simplifications:
1. Canonical finite vertex type: transports `G` via `Fintype.equivFin V` to an isomorphic
   graph `H : SimpleGraph (Fin n)` while pulling back `HasCircularEmbedding H` to
   `HasCircularEmbedding G`.
2. Minimum degree `≥ 2`: proves from `TwoConnected H` that every vertex `v : Fin n` satisfies
   `2 ≤ (H.neighborSet v).ncard`.
3. Existence of a branch vertex: combining `∀ v, 2 ≤ (H.neighborSet v).ncard` with
   `¬ H.IsCycles` yields a vertex `v : Fin n` of degree at least `3`.
4. Discharges `n = 3`: a simple graph with a vertex of degree `≥ 3` necessarily has `4 ≤ n`.

* `H1`: Bridge proving the `Fin n` isomorphism transport, `4 ≤ n`, `TwoConnected H`, minimum
  degree `≥ 2`, and existence of a vertex of degree `≥ 3`.
* `H2`: Concrete `Fin n` circular embedding conjecture for 2-connected graphs with `4 ≤ n`,
  minimum degree `≥ 2`, and at least one vertex of degree `≥ 3`.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1

open OMA.S_opg_the_circular_embedding_conjecture

/-- Bridge: any 2-connected non-cycle finite simple graph `G` is isomorphic to a 2-connected
graph `H` on `Fin n` with `4 ≤ n`, minimum degree `≥ 2`, and a branch vertex of degree `≥ 3`,
whose circular embedding lifts back to `G`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    TwoConnected G → ¬ G.IsCycles →
    ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
      4 ≤ n ∧ TwoConnected H ∧
      (∀ v : Fin n, 2 ≤ (H.neighborSet v).ncard) ∧
      (∃ v : Fin n, 3 ≤ (H.neighborSet v).ncard) ∧
      (HasCircularEmbedding H → HasCircularEmbedding G)

/-- Concrete `Fin n` core: every 2-connected simple graph on `Fin n` (`4 ≤ n`) with minimum
degree `≥ 2` and at least one vertex of degree `≥ 3` has a circular embedding. -/
def H2 : Prop :=
  ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
    4 ≤ n → TwoConnected H →
    (∀ v : Fin n, 2 ≤ (H.neighborSet v).ncard) →
    (∃ v : Fin n, 3 ≤ (H.neighborSet v).ncard) →
    HasCircularEmbedding H

theorem main : H1 → H2 → OMA.R_opg_the_circular_embedding_conjecture_R1.H2 := by
  intro h1 h2 V _ G h2c hnc
  obtain ⟨n, H, hn4, hH2c, hdeg2, hdeg3, htrans⟩ := h1 V G h2c hnc
  exact htrans (h2 n H hn4 hH2c hdeg2 hdeg3)

end OMA.R_opg_the_circular_embedding_conjecture_R1_H2_R1
