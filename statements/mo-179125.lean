import Mathlib

/-!
# Toda flow embeddings: diagonals of tridiagonal matrices with spectrum (-3, 1, 2)

Source: https://mathoverflow.net/questions/179125
Credit: @yhay81

The question asks for coordinates on the hexagon that pictures the Toda flow on the
`3 × 3` symmetric tridiagonal (Jacobi) matrices with a fixed spectrum. In the comments, the
natural candidate is tested: the map `δ` sending such a matrix (off-diagonal entries
nonnegative) to its diagonal. A comment computes the image of `δ` for the spectrum
`(-3, 1, 2)`: writing the matrix as
`!![a, x, 0; x, -a-b, y; 0, y, b]`, the image is the "bow tie"
`[-3, 1] × [1, 2] ∪ [1, 2] × [-3, 1]` in the coordinates `(a, b)`, not the whole hexagon.

That computation is stated here: a diagonal `(a, c, b)` is the diagonal of a real symmetric
tridiagonal matrix with nonnegative off-diagonal entries and characteristic polynomial
`(X + 3)(X - 1)(X - 2)` (that is, eigenvalues `-3, 1, 2` with multiplicity) iff
`a + c + b = 0` and `(a, b)` lies in the bow tie.

Not stated here: the question's request for a natural coordinate system on the hexagon, for
which the comments give no definite answer.
-/

namespace OMA.S_mo_179125

open Polynomial

/-- The image of the diagonal map on Jacobi matrices with spectrum `(-3, 1, 2)` is the bow tie. -/
theorem main :
    ∀ a c b : ℝ,
      (∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        (!![a, x, 0; x, c, y; 0, y, b] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
          (X + 3) * (X - 1) * (X - 2)) ↔
      a + c + b = 0 ∧
        ((-3 ≤ a ∧ a ≤ 1 ∧ 1 ≤ b ∧ b ≤ 2) ∨ (1 ≤ a ∧ a ≤ 2 ∧ -3 ≤ b ∧ b ≤ 1)) := by
  sorry

end OMA.S_mo_179125
