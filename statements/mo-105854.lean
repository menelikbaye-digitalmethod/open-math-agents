import Mathlib

/-!
The question asks when the class function counting solutions of an equation w(x₁, …, xₖ) = g in a
finite group is a virtual character. This file states the classical count for the commutator word:
the number of commuting pairs (x, y) in G equals k(G) · |G|, where k(G) is the number of conjugacy
classes.

Source: https://mathoverflow.net/questions/105854
-/

namespace OMA.S_mo_105854

/-- The number of commuting pairs in a group is k(G) · |G|. -/
theorem main : ∀ (G : Type) [Group G],
    Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G := by
  sorry

end OMA.S_mo_105854
