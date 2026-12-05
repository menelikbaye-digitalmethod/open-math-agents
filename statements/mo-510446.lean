import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Complex.Basic

/-!
# Statistics of truncated unitary symmetric matrix

Source: https://mathoverflow.net/questions/510446
Credit: @yhay81

The question deletes the third row and the third column of a `3 × 3` complex unitary matrix `U`
to obtain a sub-unitary `2 × 2` matrix `S`, and remarks that the two eigenvalues of `S S^†` are
`1` and `λ`: unitarity of `U` pins one of the singular values of `S` to unity.

That remark is stated here, for every `3 × 3` complex unitary matrix `U` (the symmetry
`U = V V^T` and the random choice of `V` play no role in it): `1` is an eigenvalue of `S S^†`,
that is, `(S S^†) v = v` for some nonzero `v ∈ ℂ^2`.

Not stated here: the law of the other eigenvalue `λ` (uniform on `(0, 1)` for the circular
orthogonal ensemble), the law of `Tr S S^†`, and the probability density of the twisted trace
`T` that the question asks about.
-/

namespace OMA.S_mo_510446

/-- The truncation of a `3 × 3` matrix: delete the third row and the third column. -/
def trunc (U : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => U (Fin.castSucc i) (Fin.castSucc j)

/-- For a `3 × 3` unitary `U`, `1` is an eigenvalue of `S S^†` where `S` is its truncation. -/
theorem main :
    ∀ U ∈ Matrix.unitaryGroup (Fin 3) ℂ, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (trunc U * (trunc U).conjTranspose).mulVec v = v := by
  sorry

end OMA.S_mo_510446
