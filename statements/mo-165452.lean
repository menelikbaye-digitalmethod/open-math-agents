import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Euclidean operator norm of a compressed perturbation

Algebraic Pavel asks for the displayed quantitative bound, and hence strict
contraction, for the two real symmetric matrices below. The matrix norm here
is Mathlib's Euclidean operator norm (spectral norm). No positive
semidefiniteness assumption is imposed on F.

Source: https://mathoverflow.net/questions/165452/bound-on-the-2-norm-of-a-special-matrix
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace OMA.S_mo_165452

theorem main :
    ∀ n m : ℕ, m < n →
      ∀ (S : Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin m) ℝ)
        (F : Matrix (Fin m) (Fin m) ℝ),
      ‖S‖ ≤ 1 → Pᵀ * P = 1 → F.IsHermitian → ‖F‖ < 1 →
      let E := Sᵀ * (1 - P * Pᵀ) * S
      let T := Sᵀ * (1 - P * (1 - F) * Pᵀ) * S
      ‖E‖ < 1 → ‖T‖ ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖) ∧ ‖T‖ < 1 := by
  sorry

end OMA.S_mo_165452
