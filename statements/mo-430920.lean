import Mathlib

namespace OMA.S_mo_430920

/-- Title: Set of equivalence classes of a Lie algebra under the action of the automorphism group.
Source: https://mathoverflow.net/questions/430920

A one-dimensional Lie algebra over a field has exactly two automorphism orbits:
the zero element and all nonzero elements. -/
theorem main : ∀ (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L],
    Module.finrank K L = 1 → ∀ x y : L,
    (∃ φ : L ≃ₗ⁅K⁆ L, φ x = y) ↔ (x = 0 ↔ y = 0) := by
  sorry

end OMA.S_mo_430920
