import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1

/-!
# Linear arboricity for graphs with a Hamiltonian decomposition

For a current linear forest with j edges and a graph C of maximum degree two, at most 2j
edges of C are unusable. Edges incident to saturated vertices number at most twice the
number of degree-two vertices. After those are excluded, an edge closing a component
must have two degree-one endpoints. The graph of these edges has at most as many edges
as there are degree-one vertices. The degree sum of the forest is 2j.

This allows one edge to be selected from each color cycle so the selected edges together
form a linear forest. The other edges of each color form a path.
-/

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2

open LinearArboricityConjecture
open scoped Classical

/-- The Hamiltonian-decomposable case. A connected spanning 2-regular graph is one cycle. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ),
    2*k < Fintype.card W →
    (∃ C : Fin k → SimpleGraph W,
      (∀ i, (C i).Connected ∧ (∀ v, (C i).degree v = 2) ∧ C i ≤ G) ∧
        ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v) →
    HasLinearForestDecomposition G (k+1)

/-- The residual even-regular graphs without a Hamiltonian decomposition. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ), k ≠ 1 →
    (∀ w, G.degree w = 2*k) →
    ¬ (∃ C : Fin k → SimpleGraph W,
      (∀ i, (C i).Connected ∧ (∀ v, (C i).degree v = 2) ∧ C i ≤ G) ∧
        ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v) →
    HasLinearForestDecomposition G (k+1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 W _ G _ k hk hd
  by_cases hW : Nonempty W
  · obtain ⟨w⟩ := hW
    have hs : 2*k < Fintype.card W := hd w ▸ G.degree_lt_card_verts w
    by_cases hp : ∃ C : Fin k → SimpleGraph W,
        (∀ i, (C i).Connected ∧ (∀ v, (C i).degree v = 2) ∧ C i ≤ G) ∧
          ∀ u v, G.Adj u v ↔ ∃! i, (C i).Adj u v
    · exact h1 W G k hs hp
    · exact h2 W G k hk hd hp
  · refine ⟨fun _ => ⊥, fun _ => ⟨isLinearForest_bot, bot_le⟩, fun u _ => ?_⟩
    exact (hW ⟨u⟩).elim

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R2
