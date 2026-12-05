import Mathlib

/-!
# Cubic spectral reduction for scalar three-block supersymmetric matrices

Source: https://mathoverflow.net/questions/284826
Credit: @jaredwilder

READING CHOICES:
- The source explicitly asks the full complex-scalar version A,B,C ∈ ℂ as
  an alternative to general unbounded operators.
- A star denotes complex conjugation, using Mathlib's star operation.
- The zero-diagonal 3-by-3 Hermitian matrix is exactly the one in the question.
- The method computes its full characteristic polynomial, allowing its three
  eigenvalues to be determined from the roots of a single cubic.
- We retain arbitrary complex scalar entries, without restrictions or examples.
- This is an answer to the explicit complex-scalar subquestion; it does not
  claim an analogous cubic identity for arbitrary operator blocks.
-/

namespace OMA.S_mo_284826

def scalarThreeBlock (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, star a, star b; a, 0, star c; b, c, 0]

theorem main :
  ∀ (a b c : ℂ),
    Matrix.charpoly (scalarThreeBlock a b c) =
      Polynomial.X ^ 3 -
        Polynomial.C (star a * a + star b * b + star c * c) * Polynomial.X -
        Polynomial.C (star a * star c * b + star b * a * c) := by
  sorry

end OMA.S_mo_284826
