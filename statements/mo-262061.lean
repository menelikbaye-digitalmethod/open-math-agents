import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# p-adic analogue of self-adjoint operator

Source: https://mathoverflow.net/questions/262061 (2017).
Credit: @yhay81

The question asks for a `p`-adic analogue of the spectral theorem for Hermitian matrices. It
explains why symmetric matrices over `ℚ_p` do not work, with an example: the symmetric matrix
`A = [[2, 1], [1, 1]]` over `ℚ₇`, whose characteristic polynomial `x² - 3x + 1` has discriminant
`5`, not a square mod `7`, "so the eigenvalues don't lie in `ℚ₇`".

That example is stated here: `x² - 3x + 1` has no root in `ℚ₇`, and `A` has no eigenvalue in
`ℚ₇` (no `x ∈ ℚ₇` and nonzero `v ∈ ℚ₇²` with `A v = x v`). In particular `A` is not
diagonalizable over `ℚ₇`, let alone of the form `U D Uᵀ`. (The primality of `7`, needed to form `ℚ₇`, is taken as an
instance argument.)

Not stated here: the question (which `p`-adic matrices admit such a decomposition), and the
comments on the Cartan decomposition and hermitian forms.
-/

namespace OMA.S_mo_262061

/-- The symmetric matrix `[[2, 1], [1, 1]]` has no eigenvalue in `ℚ₇`. -/
theorem main : ∀ [Fact (Nat.Prime 7)],
    (∀ x : ℚ_[7], x ^ 2 - 3 * x + 1 ≠ 0) ∧
      ¬ ∃ (x : ℚ_[7]) (v : Fin 2 → ℚ_[7]), v ≠ 0 ∧ (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℚ_[7]).mulVec v = x • v := by
  sorry

end OMA.S_mo_262061
