import Mathlib

/-! Source: https://mathoverflow.net/questions/256123 -/

namespace OMA.S_mo_256123

open LinearMap
universe u

/-- A ring cogenerates every quotient of its left regular module exactly when each left ideal is the left annihilator of its right annihilator. -/
theorem main : ∀ (R : Type u) [Ring R],
    (∀ (I : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]
      (f g : M →ₗ[R] R ⧸ (I : Submodule R R)), f ≠ g →
      ∃ h : (R ⧸ (I : Submodule R R)) →ₗ[R] R, h.comp f ≠ h.comp g) ↔
    (∀ (I : Ideal R) (a : R),
      a ∈ I ↔ ∀ b : R, (∀ x ∈ I, x * b = 0) → a * b = 0) := by sorry

end OMA.S_mo_256123
