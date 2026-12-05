import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

open scoped Matrix

namespace OMA.S_mo_101234

/-- Ratios of Perron-vector coordinates are convex combinations of the corresponding
columnwise row ratios. The Perron root alone cannot bound the coordinate ratio:
positive two-by-two matrices with a prescribed root can have arbitrary ratios. -/
theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (ρ : ℝ),
      (∀ i j, 0 < A i j) → (∀ i, 0 < v i) → 0 < ρ → A *ᵥ v = ρ • v →
      ∀ i j, ∃ w : Fin n → ℝ, (∀ k, 0 < w k) ∧ (∑ k, w k) = 1 ∧
        v i / v j = ∑ k, w k * (A i k / A j k)) ∧
    (∀ ρ T : ℝ, 0 < ρ → 1 ≤ T →
      ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
        (∀ i j, 0 < A i j) ∧ (∀ i, 0 < v i) ∧ A *ᵥ v = ρ • v ∧
        A * A = ρ • A ∧ v 0 = 1 ∧ v 1 = T) := by
  sorry

end OMA.S_mo_101234
