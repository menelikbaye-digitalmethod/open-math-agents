import Mathlib

/-! # Categorifying the order on the natural numbers
Source: https://mathoverflow.net/questions/503572
-/

universe u
namespace OMA.S_mo_503572

/-- In the preorder presentation of thin strict monoidal categories, tensor is
written additively (without assuming commutativity), the unit is `0`, and
arrows are inequalities. Strict monoidal functors are monotone additive
monoid homomorphisms. The category `(ℕ, ≤, +, 0)` is free on an object `1`
and a morphism from the unit to that object. -/
theorem main :
    ∀ (C : Type u) [AddMonoid C] [Preorder C] [AddLeftMono C] [AddRightMono C],
      ∀ (X : C), 0 ≤ X → ∃! F : ℕ →+ C, Monotone F ∧ F 1 = X := by
  sorry

end OMA.S_mo_503572
