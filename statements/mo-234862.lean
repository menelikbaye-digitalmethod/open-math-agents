import Mathlib

/-!
# Directed graphs and bipartite graphs on two labeled copies

Source: https://mathoverflow.net/questions/234862
Credit: @marcusbuffett
-/

namespace OMA.S_mo_234862

/-- Restrict to a prescribed bipartition with both shores indexed by V.
The cross-edge from the left copy of i to the right copy of j stands
for the arc i → j, including the possibility i = j. -/
def Bipartite (V : Type*) :=
  { G : SimpleGraph (V ⊕ V) //
    (∀ i j, ¬ G.Adj (.inl i) (.inl j)) ∧ (∀ i j, ¬ G.Adj (.inr i) (.inr j)) }

theorem main : ∀ (V : Type*),
    ∃ e : Bipartite V ≃ (V → V → Prop),
      ∀ G i j, e G i j ↔ G.val.Adj (.inl i) (.inr j) := by
  sorry

end OMA.S_mo_234862
