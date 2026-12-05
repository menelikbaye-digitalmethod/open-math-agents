import Mathlib

/-! Source: https://mathoverflow.net/questions/510048 -/

namespace OMA.S_mo_510048

open scoped ComplexOrder InnerProductSpace

/-- A state of a unital C-star algebra is a vector state in a fixed representation exactly when its GNS pre-Hilbert space is realized there by an intertwining isometry. -/
theorem main : ∀ (A H : Type) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (φ : A →ₚ[ℂ] ℂ), φ 1 = 1 →
    ((∃ v : H, ∀ a : A, φ a = ⟪v, π a v⟫_ℂ) ↔
    (∃ T : φ.PreGNS →ₗᵢ[ℂ] H, ∀ (a : A) (b : φ.PreGNS),
      T (φ.leftMulMapPreGNS a b) = π a (T b))) := by sorry

end OMA.S_mo_510048
