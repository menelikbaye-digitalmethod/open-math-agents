import Mathlib
/-! # Ways of assigning probability measures on p-groups?
https://mathoverflow.net/questions/21860

For a fixed order, uniformly random labelled group laws induce weights on
isomorphism classes proportional to reciprocal automorphism counts.
-/
namespace OMA.S_mo_21860

def Laws (X : Type) := {m : X → X → X // ∃ g : Group X, m = g.mul}

def Copies (G X : Type) [Group G] :=
  {m : X → X → X // ∃ e : G ≃ X, ∀ a b, m (e a) (e b) = e (a * b)}

theorem main : ∀ (p n : ℕ) (_ : Nat.Prime p) (G : Type) [Group G] [Fintype G],
    Fintype.card G = p ^ n →
    (Nat.card (Copies G (Fin (p ^ n))) : ℚ) / Nat.card (Laws (Fin (p ^ n))) =
    ((p ^ n).factorial : ℚ) / Nat.card (Laws (Fin (p ^ n))) /
      Nat.card (G ≃* G) := by sorry
end OMA.S_mo_21860
