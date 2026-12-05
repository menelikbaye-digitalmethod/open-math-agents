import Mathlib

/-!
Source: https://mathoverflow.net/questions/310624
Formalization: AI-generated with Codex, submitted by @Genbox.

Linking is additive in each component. The abstract biadditivity calculation
below gives the sum of all four pairwise terms for two two-component links;
a single term need not equal the sum. Linking numbers, orientations and the
Hopf invariant themselves are not constructed.
-/
namespace OMA.S_mo_310624

theorem main : ∀ {X Y Z : Type*} [AddCommMonoid X] [AddCommMonoid Y] [AddCommMonoid Z] (B : X →+ Y →+ Z) (x₁ x₂ : X) (y₁ y₂ : Y),
    B (x₁+x₂) (y₁+y₂) = B x₁ y₁ + B x₁ y₂ + B x₂ y₁ + B x₂ y₂ := by
  sorry

end OMA.S_mo_310624
