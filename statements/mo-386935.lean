import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Eigenvalues of Hadamard product of two Wishart-type matrices

Source: https://mathoverflow.net/questions/386935
Credit: @yhay81

The question asks for a non-trivial lower bound on the smallest eigenvalue of the Hadamard
product `(AAᵀ) ∘ (BBᵀ)` of two Wishart-type matrices with Gaussian `A ∈ ℝ^{n×p}`,
`B ∈ ℝ^{n×q}`, `max(p, q) < n`. A comment asks whether one should always have
`λ_min((AAᵀ) ∘ (BBᵀ)) ≥ λ_min((AAᵀ) ⊗ (BBᵀ)) ≥ λ_min(AAᵀ) λ_min(BBᵀ)`.

Stated here is the resulting bound `λ_min(P ∘ Q) ≥ λ_min(P) λ_min(Q)`, for all real square
matrices `P, Q`, in Loewner form without eigenvalues: if `a, b ≥ 0`, `P - a I` and `Q - b I`
are positive semidefinite (in particular `P` and `Q` are symmetric with smallest eigenvalues
at least `a` and `b`), then `P ∘ Q - a b I` is positive semidefinite. Taking `P = AAᵀ`,
`Q = BBᵀ`, `a = λ_min(AAᵀ)` and `b = λ_min(BBᵀ)` gives the comment's outer inequality.

Not stated here: the comment's intermediate Kronecker-product step, and the question itself
(when `max(p, q) < n` the smallest eigenvalues of `AAᵀ` and `BBᵀ` are `0`, so this bound is
trivial there).
-/

namespace OMA.S_mo_386935

theorem main :
    ∀ (n : Type) [Fintype n] [DecidableEq n] (P Q : Matrix n n ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (P - a • (1 : Matrix n n ℝ)).PosSemidef → (Q - b • (1 : Matrix n n ℝ)).PosSemidef →
        (Matrix.hadamard P Q - (a * b) • (1 : Matrix n n ℝ)).PosSemidef := by
  sorry

end OMA.S_mo_386935
