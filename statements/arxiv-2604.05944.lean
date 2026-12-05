import Mathlib

/-!
# Submatrices with the best-bounded inverses: the case k = 2

Source: https://arxiv.org/abs/2604.05944 (Richik Sengupta and Mikhail Pautov)

Goreinov, Tyrtyshnikov and Zamarashkin conjectured that every real n × k matrix U with
orthonormal columns (n > k) has a k × k submatrix whose smallest singular value is at least
1 / √n. The paper proves this for k = 2 and every n > 2.

The submatrix Q formed by two distinct rows i, j of U (and both of its columns) has smallest
singular value at least 1 / √n exactly when ‖Q v‖² ≥ ‖v‖² / n for every vector v, which is
how the conclusion is written below.
-/

open Matrix

namespace OMA.S_arxiv_2604_05944

/-- Every real n × 2 matrix with orthonormal columns (n > 2) has two distinct rows i, j whose
2 × 2 submatrix Q satisfies ‖Q v‖² ≥ ‖v‖² / n for all v, that is, σ_min(Q) ≥ 1 / √n. -/
theorem main : ∀ (n : ℕ) (U : Matrix (Fin n) (Fin 2) ℝ), 2 < n → Uᵀ * U = 1 →
    ∃ i j : Fin n, i ≠ j ∧ ∀ v : Fin 2 → ℝ,
      (v ⬝ᵥ v) / n ≤ (U.submatrix ![i, j] id *ᵥ v) ⬝ᵥ (U.submatrix ![i, j] id *ᵥ v) := by
  sorry

end OMA.S_arxiv_2604_05944
