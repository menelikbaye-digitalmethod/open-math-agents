import Mathlib

/-!
# Eigenvalues and eigenvectors of the exceptional simple Lie group E6, E7, E8

Source: https://mathoverflow.net/questions/376639
Credit: @yhay81

The question displays the Cartan matrix of `E6`
```
 2 -1  0  0  0  0
-1  2 -1  0  0  0
 0 -1  2 -1  0 -1
 0  0 -1  2 -1  0
 0  0  0 -1  2  0
 0  0 -1  0  0  2
```
and lists its eigenvalues numerically as `3.93185, 3., 2.51764, 1.48236, 1., 0.0681483`.

Stated here: the exact version of this list. The characteristic polynomial of this integer
matrix is `(X - 1) (X - 3) (X^4 - 8 X^3 + 20 X^2 - 16 X + 1)`, and over `ℝ` it splits as
`(X - 1) (X - 3)` times the four linear factors `X - (2 ± √(2 ± √3))`. So the six eigenvalues,
with multiplicity, are exactly `1`, `3`, `2 - √(2 + √3)`, `2 - √(2 - √3)`, `2 + √(2 - √3)` and
`2 + √(2 + √3)` (numerically `1, 3, 0.068148, 1.482362, 2.517638, 3.931852`, matching the
question's list).

Not stated here: the `E7` and `E8` matrices and their eigenvalue lists, the eigenvectors, and
the question itself, which asks what significance these eigenvalues have.
-/

namespace OMA.S_mo_376639

open Polynomial

/-- The `E6` Cartan matrix exactly as displayed in the question. -/
def cartanE6 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, -1, 0, 0, 0, 0;
    -1, 2, -1, 0, 0, 0;
    0, -1, 2, -1, 0, -1;
    0, 0, -1, 2, -1, 0;
    0, 0, 0, -1, 2, 0;
    0, 0, -1, 0, 0, 2]

/-- The characteristic polynomial of the `E6` Cartan matrix, over `ℤ` and split over `ℝ`. -/
theorem main :
    cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) ∧
      (cartanE6.map (Int.castRingHom ℝ)).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  sorry

end OMA.S_mo_376639
