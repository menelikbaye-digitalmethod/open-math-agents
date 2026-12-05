import Mathlib

/-!
MathOverflow 426292. Solve a sparse system with a nested inverse.
https://mathoverflow.net/questions/426292
Credit: @marcusbuffett

Use one augmented sparse system with unknowns (y,x). Its coefficient blocks
are E, -C, A and zero, so assembly needs only the given nonzero entries.
Projection to x recovers all the solutions, including in the singular case.
-/

namespace OMA.S_mo_426292

open Matrix

theorem main : ∀ (m n : ℕ), m < n →
    ∀ (A : Matrix (Fin m) (Fin n) ℝ) (E : Matrix (Fin n) (Fin n) ℝ)
      (C : Matrix (Fin n) (Fin m) ℝ),
    A.rank = m → C.transpose.rank = m → IsUnit E.det →
    ∀ (b x : Fin m → ℝ),
      (A * E⁻¹ * C) *ᵥ x = b ↔
        ∃! y : Fin n → ℝ, (Matrix.fromBlocks E (-C) A 0) *ᵥ (Sum.elim y x) =
          Sum.elim (0 : Fin n → ℝ) b := by sorry

end OMA.S_mo_426292
