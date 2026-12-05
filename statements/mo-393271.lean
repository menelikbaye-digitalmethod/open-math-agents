import Mathlib

open Matrix

namespace OMA.S_mo_393271

-- Source https://mathoverflow.net/questions/393271.
-- A positive lower bound from determinant and trace for every eigenvalue.
-- This applies in particular to a positive-definite Gram matrix A * Aᵀ.
theorem main : ∀ (n : ℕ) (G : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (h : G.PosDef) (i : Fin (n+1)),
    0 < G.det / (G.trace / (n : ℝ)) ^ n ∧
    G.det / (G.trace / (n : ℝ)) ^ n ≤ h.isHermitian.eigenvalues i ∧
    h.isHermitian.eigenvalues i ≤ G.trace := by sorry

end OMA.S_mo_393271
