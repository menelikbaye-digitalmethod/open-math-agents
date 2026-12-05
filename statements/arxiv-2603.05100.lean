import Mathlib

/-!
# Minimal toughness above one in noncomplete chordal graphs

Sources: https://arxiv.org/html/2603.05100 and https://arxiv.org/html/2210.00383v4.

The toughness of a noncomplete finite graph is the minimum of the ratio
of the number of removed vertices to the number of remaining components,
over removals that leave at least two components. Minimal toughness means
that deleting any edge strictly reduces the toughness. Chordal graphs
exclude all induced cycles of length at least four.
-/

namespace OMA.S_arxiv_2603_05100

noncomputable def componentsAfterRemoving {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce (↑S : Set (Fin n))ᶜ).ConnectedComponent

def ToughAtLeast {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℚ) : Prop :=
  ∀ S : Finset (Fin n), 1 < componentsAfterRemoving G S →
    t * (componentsAfterRemoving G S : ℚ) ≤ (S.card : ℚ)

def MinimallyTough {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℚ) : Prop :=
  ToughAtLeast G t ∧
    (∃ S : Finset (Fin n), 1 < componentsAfterRemoving G S ∧
      t * (componentsAfterRemoving G S : ℚ) = (S.card : ℚ)) ∧
    ∀ e ∈ G.edgeSet, ¬ ToughAtLeast (G.deleteEdges {e}) t

def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, 4 ≤ k → IsEmpty (SimpleGraph.cycleGraph k ↪g G)

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
      G ≠ ⊤ → Chordal G → 1 < t → ¬ MinimallyTough G t := by
  sorry

end OMA.S_arxiv_2603_05100
