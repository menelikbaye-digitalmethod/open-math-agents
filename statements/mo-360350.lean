import Mathlib

/-!
# Split inclusion for a free module

The proposed split inclusion exists for every nonzero finite free module:
inclusion into one coordinate is split by projection. This does not address
arbitrary projective modules or Krull-dimension bounds.

Source: https://mathoverflow.net/questions/360350
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_360350

theorem main : ∀ (A : Type*) [CommRing A] (k : ℕ),
  ∃ f : A →ₗ[A] (Fin (k+1) → A), ∃ g : (Fin (k+1) → A) →ₗ[A] A,
    g.comp f = LinearMap.id := by sorry

end OMA.S_mo_360350