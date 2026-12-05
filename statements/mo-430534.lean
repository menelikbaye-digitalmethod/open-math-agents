import Mathlib

/-! Source: https://mathoverflow.net/questions/430534 -/

namespace OMA.S_mo_430534

open Matrix

/-- Real QZ factors with orthogonal changes of basis and triangular factors. -/
def IsQZ {n : ℕ} (A B U S T V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
    (∀ i j, j < i → S i j = 0 ∧ T i j = 0) ∧
    A = U * S * Vᵀ ∧ B = U * T * Vᵀ

/-- The objective that sums every entry of every factor. -/
def objective {n : ℕ} (U S T V : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (U i j + S i j + T i j + V i j)

/-- The sum of entries of the QZ factors need not be a function of the input matrices. -/
theorem main : ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ), A.det ≠ 0 ∧ B.det ≠ 0 ∧
    ∀ f : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ,
      ∃ U S T V, IsQZ A B U S T V ∧ objective U S T V ≠ f A B := by sorry

end OMA.S_mo_430534
