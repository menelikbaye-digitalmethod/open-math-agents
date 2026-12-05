import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# action of complex conjugation on Tate modules of elliptic curves

Source: https://mathoverflow.net/questions/251723 (2016).
Credit: @yhay81

The question asks whether, for an elliptic curve `E` over `ℚ`, the image `ρ_{E,ℓ}(c)` of complex
conjugation has characteristic polynomial `x² - 1`. A comment settles it: the determinant is
`-1` (cyclotomic character), and "a `2 × 2` matrix of order `2` in characteristic `0` with
determinant `-1` must have eigenvalues `1` and `-1`".

That linear-algebra fact is stated here: for a field `K` of characteristic `0` and
`M ∈ M₂(K)` with `M² = 1` and `det M = -1`, the characteristic polynomial of `M` is `X² - 1`,
and both `1` and `-1` are eigenvalues (`det (M - 1) = det (M + 1) = 0`).

Not stated here: the arithmetic part (that `det ρ_{E,ℓ}(c) = -1` via the cyclotomic character,
for elliptic curves over fields embedded in `ℝ`).
-/

namespace OMA.S_mo_251723

open Polynomial

/-- A `2 × 2` matrix of order dividing `2` with determinant `-1` has characteristic polynomial
`X² - 1` and eigenvalues `1` and `-1`. -/
theorem main :
    ∀ (K : Type) [Field K] [CharZero K] (M : Matrix (Fin 2) (Fin 2) K),
      M * M = 1 → M.det = -1 →
        M.charpoly = X ^ 2 - 1 ∧ (M - 1).det = 0 ∧ (M + 1).det = 0 := by
  sorry

end OMA.S_mo_251723
