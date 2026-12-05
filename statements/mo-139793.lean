import Mathlib

/-!
# Twisted similarity preserves the twisted product up to conjugation
The question studies matrices A with A conjugate(A) = ±I under the change
B = U⁻¹ A conjugate(U). The identity below holds for any group with an
involutive automorphism; matrix conjugation is one instance. In particular,
when A σ(A) is central it is unchanged by the transformation.

Source: https://mathoverflow.net/questions/139793
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_139793

theorem main : ∀ (G : Type*) [Group G] (σ : G ≃* G),
    (∀ x, σ (σ x) = x) → ∀ a u : G,
    (u⁻¹*a*σ u) * σ (u⁻¹*a*σ u) = u⁻¹ * (a*σ a) * u := by sorry

end OMA.S_mo_139793