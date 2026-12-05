import Mathlib

/-!
# A shortest-path bound for separating spanning forests

Source: https://mathoverflow.net/questions/235797

The question asks for a sharper bound on the number of two-component spanning
forests separating two specified vertices in a connected simple graph. This
number is at most the number of spanning trees times the distance between
the specified vertices.
-/

namespace OMA.S_mo_235797

def spanningTrees {V : Type} (G : SimpleGraph V) :=
  {T : SimpleGraph V // T ≤ G ∧ T.IsTree}

def separatingForests {V : Type} (G : SimpleGraph V) (s t : V) :=
  {F : SimpleGraph V // F ≤ G ∧ F.IsAcyclic ∧ ¬ F.Reachable s t ∧
    ∀ v : V, F.Reachable s v ∨ F.Reachable t v}

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (s t : V),
    G.Connected → s ≠ t →
    Nat.card (separatingForests G s t) ≤ G.dist s t * Nat.card (spanningTrees G) := by
  sorry

end OMA.S_mo_235797
