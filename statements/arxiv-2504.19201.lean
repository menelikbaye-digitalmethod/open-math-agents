import Mathlib

/-!
# A bound on triangle expansions in bridgeless cubic multigraphs

Source: https://arxiv.org/html/2504.19201, Conjecture 8 and Remark 1.

A perfect matching after expansion uses one or three of the old edges
incident to each expanded vertex. Each old edge lies in one or two of
the four matchings, since the expanded graph is cubic. Conversely, at
a vertex with a degree-three parity subgraph, the other three parity
subgraphs must use distinct incident edges. This covers all three new
triangle edges when the four parity subgraphs are extended to matchings.
Thus it suffices to count vertices of degree three in some parity
subgraph of such a cover.
-/

namespace OMA.S_arxiv_2504_19201

noncomputable def degreeIn {n m : ℕ} (G : Graph (Fin n) (Fin m))
    (edges : Set (Fin m)) (v : Fin n) : ℕ :=
  (G.incidenceSet v ∩ edges).ncard

def Bridgeless {n m : ℕ} (G : Graph (Fin n) (Fin m)) : Prop :=
  ∀ S : Set (Fin n),
    {e : Fin m | ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y}.ncard ≠ 1

theorem main :
    ∀ (n m : ℕ) (G : Graph (Fin n) (Fin m)),
      (∀ (e : Fin m) (v : Fin n), ¬ G.IsLoopAt e v) →
      (∀ v ∈ G.vertexSet, (G.incidenceSet v).ncard = 3) →
      Bridgeless G →
      ∃ J : Fin 4 → Set (Fin m),
        (∀ i, J i ⊆ G.edgeSet) ∧
        (∀ i, ∀ v ∈ G.vertexSet, Odd (degreeIn G (J i) v)) ∧
        (∀ e ∈ G.edgeSet, (∃ i, e ∈ J i) ∧ {i : Fin 4 | e ∈ J i}.ncard ≤ 2) ∧
        10 * {v : Fin n | ∃ i, degreeIn G (J i) v = 3}.ncard ≤ G.vertexSet.ncard := by
  sorry

end OMA.S_arxiv_2504_19201
