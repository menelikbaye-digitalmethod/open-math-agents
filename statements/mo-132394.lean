import Mathlib

/-! Source: https://mathoverflow.net/questions/132394 -/

namespace OMA.S_mo_132394

/-- The characteristic determinant tests complex eigenvalues of the real matrix. -/
def eigen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Prop :=
  (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (fun t => (t : ℂ))).det = 0

theorem main : ∃ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (rho : ℝ),
    A.IsPrimitive ∧ (∀ i, ∑ j, A i j = 1) ∧
    0 ≤ rho ∧ rho < 1 ∧ eigen A rho ∧
    eigen (A.submatrix Fin.succ Fin.succ) rho ∧
    ∀ z, eigen (A.submatrix Fin.succ Fin.succ) z → ‖z‖ ≤ rho := by sorry

end OMA.S_mo_132394
