import Mathlib

/-! Source: https://mathoverflow.net/questions/260997 -/

namespace OMA.S_mo_260997

open scoped Kronecker Matrix

/-- The generalized character sum is a single trace of the shifted tensor
operator against a precomputable projection onto the invariant tensors. -/
theorem main :
    ∀ (G I J K : Type) [Group G] [Fintype G]
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ),
    ∃ P : Matrix ((I × J) × K) ((I × J) × K) ℂ,
      (∀ v : (I × J) × K → ℂ,
        (∃ w, P *ᵥ w = v) ↔ ∀ g, ((ρ g ⊗ₖ τ g) ⊗ₖ υ g) *ᵥ v = v) ∧
      P * P = P ∧
      ∀ h k : G,
        (Fintype.card G : ℂ)⁻¹ *
          (∑ g, (ρ g).trace * (τ (g * h)).trace * (υ (g * k)).trace) =
          (P * ((1 ⊗ₖ τ h) ⊗ₖ υ k)).trace := by sorry

end OMA.S_mo_260997
