import Mathlib

/-!
# A parametrization of a plane

The question states that the map (a, b, c) ↦ (a - b, b - c, a - c)
parametrizes the plane x + y = z over the complex numbers. We formalize
both the containment and the surjectivity of this parametrization.

Source: https://mathoverflow.net/questions/421176
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_421176

theorem main : (∀ a b c : ℂ, (a - b) + (b - c) = a - c) ∧
    (∀ x y z : ℂ, x + y = z →
      ∃ a b c : ℂ, a - b = x ∧ b - c = y ∧ a - c = z) := by sorry

end OMA.S_mo_421176