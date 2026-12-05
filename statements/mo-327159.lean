import Mathlib

/-!
# A complex form of the two real quadrics

Source: https://mathoverflow.net/questions/327159

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The two displayed real equations are equivalent to the single complex equation
(x₁+i x₂)(y₁+i y₂)=(z₁+i z₂)². This gives an algebraic reduction of the
intersection; no projective isomorphism is asserted.
-/
namespace OMA.S_mo_327159

theorem main : ∀ (x₁ x₂ y₁ y₂ z₁ z₂ : ℝ),
    (Complex.mk x₁ x₂) * (Complex.mk y₁ y₂) = (Complex.mk z₁ z₂)^2 ↔
    x₁*y₁ - x₂*y₂ - z₁^2 + z₂^2 = 0 ∧
    x₂*y₁ + x₁*y₂ - 2*z₁*z₂ = 0 := by
  sorry
end OMA.S_mo_327159
