import Mathlib

namespace OMA.S_mo_288100

open Matrix
open scoped Matrix Matrix.Norms.Operator

variable {n p : ℕ}

noncomputable def gram (A : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :=
  Aᵀ * S⁻¹ * A

noncomputable def fit (A : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :=
  (gram A S)⁻¹ * (Aᵀ * S⁻¹)

noncomputable def residualPrecision (A : Matrix (Fin n) (Fin p) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) := S⁻¹ * (1 - A * fit A S)

theorem main : ∀ (n p : ℕ) (A : Matrix (Fin n) (Fin p) ℝ)
    (S E : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ),
    S.PosDef → (S + E).PosDef → IsUnit (gram A S).det → IsUnit (gram A (S + E)).det →
    let T := fit A S
    let P := residualPrecision A S
    let δ := fit A (S + E) *ᵥ y - T *ᵥ y
    δ = -((T * E) *ᵥ (residualPrecision A (S + E) *ᵥ y)) ∧
      (‖P * E‖ < 1 →
        ‖δ‖ ≤ ‖T * E‖ * ‖P *ᵥ y‖ / (1 - ‖P * E‖) ∧
        ‖δ + (T * E) *ᵥ (P *ᵥ y)‖ ≤
          ‖T * E‖ * ‖P * E‖ * ‖P *ᵥ y‖ / (1 - ‖P * E‖)) := by
  sorry

end OMA.S_mo_288100
