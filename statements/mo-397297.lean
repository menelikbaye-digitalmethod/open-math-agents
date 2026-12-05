import Mathlib

/-!
# Characteristic polynomial of the 2 by 2 Vandermonde matrix
The question asks about characteristic polynomials of Vandermonde matrices.
For n = 2, this calculates the characteristic polynomial after specializing
the two variables to arbitrary rational numbers x and y.

Source: https://mathoverflow.net/questions/397297
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_397297

theorem main : ∀ x y : ℚ,
    Matrix.charpoly (!![1, x; 1, y] : Matrix (Fin 2) (Fin 2) ℚ) =
      Polynomial.X^2 - Polynomial.C (1+y)*Polynomial.X + Polynomial.C (y-x) := by sorry

end OMA.S_mo_397297