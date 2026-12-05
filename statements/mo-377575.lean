import Mathlib

/-!
# Has a complex-orthogonal analog of the Schur decomposition ever been studied?

Source: https://mathoverflow.net/questions/377575
Credit: @yhay81

The question considers the decomposition `A = Q U Qᵀ` of a complex matrix `A`, where
`Q Qᵀ = I` (a complex orthogonal matrix, not a unitary one) and `U` is upper triangular, and asks
whether it has been studied. It says that not every matrix has such a factorization, and gives
the example `A = [[2i, 1], [1, 0]]`: it is symmetric but not diagonalizable, so it has no such
decomposition.

Stated here is that example: there are no complex `2 × 2` matrices `Q`, `U` with `Q Qᵀ = 1`,
`U` upper triangular and `A = Q U Qᵀ` for this `A`. The question whether the decomposition has
been studied in the literature is not stated.
-/

namespace OMA.S_mo_377575

theorem main :
    ¬ ∃ Q U : Matrix (Fin 2) (Fin 2) ℂ, Q * Q.transpose = 1 ∧ (∀ i j, j < i → U i j = 0) ∧
      !![2 * Complex.I, 1; 1, 0] = Q * U * Q.transpose := by
  sorry

end OMA.S_mo_377575
