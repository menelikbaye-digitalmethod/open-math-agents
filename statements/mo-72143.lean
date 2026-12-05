import Mathlib

/-! MathOverflow 72143, Eugene. Is the action of the shifted inverse
determined by the shift, the vector, and the action of the original inverse
on that vector? Both matrices are required to be invertible. -/
namespace OMA.S_mo_72143

theorem main : ∀ n : ℕ,
    ∃ F : ℂ → (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ),
    ∀ (A : Matrix (Fin n) (Fin n) ℂ) (α : ℂ) (v : Fin n → ℂ),
      IsUnit A.det → IsUnit (A + α • (1 : Matrix (Fin n) (Fin n) ℂ)).det →
      (A + α • 1)⁻¹.mulVec v = F α v (A⁻¹.mulVec v) := by sorry

end OMA.S_mo_72143
