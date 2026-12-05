import Mathlib

/-! Source: https://mathoverflow.net/questions/436269 -/

open Module

namespace OMA.S_mo_436269

/-- For a finite vector space, transitivity on nonzero vectors always
implies transitivity on nonzero covectors under the semilinear dual action.
P can be taken to be the prime subfield, which every coefficient-field
automorphism fixes. -/
theorem main : ∀ (P K V G : Type)
    [Field P] [Fintype P] [Field K] [Fintype K] [Algebra P K]
    [FiniteDimensional P K] [Algebra.IsSeparable P K]
    [AddCommGroup V] [Module K V] [Module P V] [IsScalarTower P K V] [Finite V]
    [Group G] [Fintype G]
    (ρ : G →* (V ≃ₗ[P] V)) (σ : G →* (K ≃ₐ[P] K)),
    (∀ g a v, ρ g (a • v) = σ g a • ρ g v) →
    (∀ u v : V, u ≠ 0 → v ≠ 0 → ∃ g, ρ g u = v) →
    ∀ f h : Dual K V, f ≠ 0 → h ≠ 0 →
      ∃ g, ∀ v, σ g (f (ρ g⁻¹ v)) = h v := by sorry

end OMA.S_mo_436269
