import Mathlib

/-!
# Positive definite form of the preconditioned Schur complement

Golo A. Wimmer, Ben S. Southworth, Thomas J. Gregory, and Xian-Zhu Tang,
*A Fast Algebraic Multigrid Solver and Accurate Discretization for Highly
Anisotropic Heat Flux I: Open Field Lines*, Section 4.1, equation (4.6).
https://arxiv.org/abs/2301.13351

In the purely anisotropic case, the diagonal transport block preconditions
the Schur complement to the matrix of equation (4.5). Conjugation by the
positive square root of the mass matrix gives the symmetric positive definite
matrix in equation (4.6).
-/

namespace OMA.S_arxiv_2301_13351

open Matrix
open scoped MatrixOrder

theorem main : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (M G : Matrix n n ℝ) (Δt κ : ℝ),
    M.PosDef → IsUnit G → 0 < Δt → 0 < κ →
    let S := CFC.sqrt M
    let c := (Δt * κ)⁻¹
    let A := 1 + c • ((G⁻¹)ᵀ * M * G⁻¹ * M)
    let B := 1 + c • (S * (G⁻¹)ᵀ * M * G⁻¹ * S)
    IsUnit S ∧ S * A * S⁻¹ = B ∧ B.PosDef := by
  sorry

end OMA.S_arxiv_2301_13351
