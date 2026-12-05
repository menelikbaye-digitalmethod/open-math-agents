import FormalConjectures.Wikipedia.VizingConjecture

/-!
# Vizing's conjecture: split off the Barcalkin–German class

Credit: @mht77

Barcalkin and German (1979) proved Vizing's inequality whenever the vertex set of one factor
can be partitioned into as many cliques as its domination number; this is a known result.
The condition is stated as a colouring `c : α → Fin γ(G)` whose colour classes are cliques.
A clique partition always has at least `γ(G)` nonempty parts (one vertex from each part
dominates), so this is the same as a partition into exactly `γ(G)` cliques.

* `H1`: the Barcalkin–German theorem, for the first factor having such a partition.
* `H2`: the open remainder, where neither factor has such a partition.

The main theorem uses the symmetry of the box product to cover the case where only the
second factor has the partition.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R3

open SimpleGraph

/-- Barcalkin and German (1979): if the vertices of `G` split into `γ(G)` cliques, then
`γ(G) γ(H) ≤ γ(G □ H)` for every `H`. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- The open remainder: neither factor splits into as many cliques as its domination number. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (¬ ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y) →
    (¬ ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y) →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

lemma dominationNumber_boxProd_comm_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (H □ G).dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  refine (dominationNumber_le_of_isDominating _ (D.image Prod.swap) fun v => ?_).trans
    (hc ▸ Finset.card_image_le)
  rcases hD v.swap with h | ⟨w, hw, hadj⟩
  · exact .inl (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, Finset.mem_coe.1 h, Prod.swap_swap v⟩))
  · refine .inr ⟨w.swap, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hw)), ?_⟩
    simpa [boxProd_adj, or_comm, and_comm] using hadj

theorem main : H1 → H2 → type_of% @VizingConjecture.vizing_conjecture := by
  intro h1 h2 α β _ _ _ _ G H
  by_cases hG : ∃ c : α → Fin G.dominationNumber, ∀ x y, x ≠ y → c x = c y → G.Adj x y
  · exact h1 G H hG
  by_cases hH : ∃ d : β → Fin H.dominationNumber, ∀ x y, x ≠ y → d x = d y → H.Adj x y
  · rw [mul_comm]
    exact (h1 H G hH).trans (dominationNumber_boxProd_comm_le G H)
  · exact h2 G H hG hH

end OMA.R_VizingConjecture_vizing_conjecture_R3
