import Mathlib

/-!
# Obstruction to lifting homomorphism of groups

Source: https://mathoverflow.net/questions/408019
Credit: @marcusbuffett
-/

namespace OMA.S_mo_408019

open scoped BigOperators

/-- In a commutative square of groups, the image and kernel conditions
give a set-theoretic lift extending the upper arrow. For any such lift,
its relative nonabelian factor set can be removed by a correction in the
kernel exactly when the square has a group-homomorphic lift. -/
theorem main : ∀ (W H X Y : Type) [Group W] [Group H] [Group X] [Group Y]
    (α : W →* H) (β : X →* Y) (f : W →* X) (b : H →* Y)
    (hcomm : β.comp f = b.comp α),
    (∃ lift : H →* X, lift.comp α = f ∧ β.comp lift = b) ↔
      (∀ h, ∃ x, β x = b h) ∧
      (∀ w, α w = 1 → f w = 1) ∧
      ∀ t : H → X, (∀ h, β (t h) = b h) → (∀ w, t (α w) = f w) →
        ∃ d : H → β.ker, (∀ w, d (α w) = 1) ∧
          ∀ u v, (d u : X) * (t u * d v * (t u)⁻¹) *
            (t u * t v * (t (u * v))⁻¹) = (d (u * v) : X) := by sorry

end OMA.S_mo_408019
