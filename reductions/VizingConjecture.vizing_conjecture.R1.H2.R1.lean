import OMAReductions.R_VizingConjecture_vizing_conjecture_R1

/-!
# Vizing's conjecture with both domination numbers at least two: split by the smaller one

Credit: @mht77

Step H2 of reduction R1 asks for Vizing's inequality when both factors have domination number
at least two. This reduction splits it by the smaller of the two domination numbers. These are
known results, not new ones.

* `H1`: the first factor has domination number two. This is a theorem of Barcalkin and German
  (1979): a graph with domination number two can be completed, without changing its domination
  number, to a graph whose vertices split into two cliques.
* `H2`: the first factor has domination number three. This is a theorem of Sun (2004), with a
  shorter proof by Brešar (2015).
* `H3`: the open remainder, both domination numbers at least four.

The main theorem uses the symmetry of the box product for the cases where only the second
factor has domination number two or three.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1

open SimpleGraph

/-- Barcalkin and German (1979): Vizing's inequality when `γ(G) = 2`. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.dominationNumber = 2 →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Sun (2004), Brešar (2015): Vizing's inequality when `γ(G) = 3`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.dominationNumber = 3 →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- The open remainder: both domination numbers are at least four. -/
def H3 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    4 ≤ G.dominationNumber → 4 ≤ H.dominationNumber →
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

theorem main : H1 → H2 → H3 → OMA.R_VizingConjecture_vizing_conjecture_R1.H2 := by
  intro h1 h2 h3 α β _ _ _ _ G H hG hH
  have swap : H.dominationNumber * G.dominationNumber ≤ (H □ G).dominationNumber →
      G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber := fun h => by
    rw [mul_comm]
    exact h.trans (dominationNumber_boxProd_comm_le G H)
  by_cases g2 : G.dominationNumber = 2
  · exact h1 G H g2
  by_cases k2 : H.dominationNumber = 2
  · exact swap (h1 H G k2)
  by_cases g3 : G.dominationNumber = 3
  · exact h2 G H g3
  by_cases k3 : H.dominationNumber = 3
  · exact swap (h2 H G k3)
  exact h3 G H (by omega) (by omega)

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1
