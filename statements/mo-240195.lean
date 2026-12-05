import Mathlib

/-!
# Non unitary representations

Source: https://mathoverflow.net/questions/240195

The tensor product of two unitary representations is unitary on the
completed Hilbert tensor product, with no compactness assumption on the
group. On every invariant closed subspace each operator is still an
inner-product-preserving bijection.
-/

namespace OMA.S_mo_240195

open scoped TensorProduct InnerProductSpace
open UniformSpace

theorem main : ∀ {G H K : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (π : G →* (K ≃ₗᵢ[ℂ] K)),
    let L := Completion (H ⊗[ℂ] K)
    ∃ τ : G →* (L ≃ₗᵢ[ℂ] L),
      (∀ g x y, τ g (↑(x ⊗ₜ[ℂ] y) : L) = ↑(ρ g x ⊗ₜ[ℂ] π g y)) ∧
      ∀ U : Submodule ℂ L, IsClosed (U : Set L) →
        (∀ g, Set.MapsTo (τ g) U U) →
        ∀ g, Set.BijOn (τ g) U U ∧
          ∀ x ∈ U, ∀ y ∈ U, ⟪τ g x, τ g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  sorry

end OMA.S_mo_240195
