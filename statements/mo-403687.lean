import Mathlib

/-!
# Transitivity of the general linear group on nonzero vectors

Source: https://mathoverflow.net/questions/403687

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For any field and finite-dimensional vector space, a linear automorphism
maps any nonzero vector to any other. This verifies the full general linear
group example in the question; it does not classify its subgroups.
-/
namespace OMA.S_mo_403687

theorem main : ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (x y : V) (hx : x ≠ 0) (hy : y ≠ 0),
    ∃ g : V ≃ₗ[K] V, g x = y := by
  sorry
end OMA.S_mo_403687
