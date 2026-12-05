import Mathlib

/-!
# Selecting 2 × 2 submatrices with optimally bounded inverses

Source: https://arxiv.org/abs/2611.34506 (Bonan Sun, 2026)
Credit: @marcusbuffett

The Goreinov–Tyrtyshnikov–Zamarashkin (GTZ) conjecture says that every `U ∈ ℝ^{n×k}` with
orthonormal columns has a `k × k` row submatrix `U_I` with `‖U_I⁻¹‖₂ ≤ √n`; the source notes
that it is open for `3 ≤ k ≤ n - 3`. The paper settles `k = 2` through a weighted
strengthening, its Theorem 1.1: for `n ≥ 2`, `U ∈ ℝ^{n×2}` with `Uᵀ U = I₂` and weights
`w₁, …, wₙ ∈ (0, 1)` with `∑ w_r ≤ 1`, there is a pair `i < j` such that `U_{i,j}` is invertible
and `‖U_{i,j}⁻¹ diag(√w_i, √w_j)‖₂ ≤ 1`. Setting every `w_r = 1/n` gives the GTZ bound for
`k = 2`.

`main` states Theorem 1.1 together with the GTZ bound for `k = 2` that it implies. The row
submatrix `U_{i,j}` is `U.submatrix ![i, j] id` (rows `i` and `j`, both columns), and `‖·‖` is
the spectral norm, the operator norm for the Euclidean norm (`Matrix.Norms.L2Operator`).
-/

namespace OMA.S_arxiv_2611_34506

open Matrix
open scoped Matrix.Norms.L2Operator

/-- Theorem 1.1 of arXiv:2611.34506 and its corollary, the GTZ bound for `k = 2`. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → ∀ U : Matrix (Fin n) (Fin 2) ℝ, Uᵀ * U = 1 →
      ∀ w : Fin n → ℝ, (∀ r, 0 < w r ∧ w r < 1) → ∑ r, w r ≤ 1 →
      ∃ i j : Fin n, i < j ∧ IsUnit (U.submatrix ![i, j] id) ∧
        ‖(U.submatrix ![i, j] id)⁻¹ * diagonal ![√(w i), √(w j)]‖ ≤ 1) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ U : Matrix (Fin n) (Fin 2) ℝ, Uᵀ * U = 1 →
      ∃ i j : Fin n, i < j ∧ IsUnit (U.submatrix ![i, j] id) ∧
        ‖(U.submatrix ![i, j] id)⁻¹‖ ≤ √n) := by
  sorry

end OMA.S_arxiv_2611_34506
