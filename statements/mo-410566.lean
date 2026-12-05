import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic

/-!
# Matrix-free linear solve for nullspace

Source: https://mathoverflow.net/questions/410566
Credit: @yhay81

The question asks how to find a nonzero vector in the kernel of a matrix `A` that is only
available through products `A v`. An answer (Federico Poloni) partitions
`A = (A₁₁, a₁₂; a₂₁, α₂₂)` with sizes `(n - 1, 1)` and states that `v = (v₁, 1)` is in the
kernel iff `A₁₁ v₁ + a₁₂ = 0`, an `(n-1) × (n-1)` system; the method works when `A₁₁` is
nonsingular. The asker doubted the backward direction (does the last equation
`a₂₁ v₁ + α₂₂ = 0` not also have to hold?). The answerer replied in the comments: assuming that
`A` is singular and `A₁₁` is nonsingular, the last row of `A` must be a combination of the
previous ones.

That claim is stated here over `ℝ`: if `A₁₁` is invertible and `A` is singular, then for every
`v₁`, `A (v₁, 1) = 0` iff `A₁₁ v₁ + a₁₂ = 0`. The matrix `A` is indexed by `Fin m ⊕ Unit`
(the first `m = n - 1` coordinates, then the last one), with `a₁₂` as a column and `a₂₁` as a
row.

Not stated here: the matrix-free algorithms of the question and of the other answers.
-/

namespace OMA.S_mo_410566

/-- The block matrix `A = (A₁₁, a₁₂; a₂₁, α)`. -/
def blockA {m : ℕ} (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) (α : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks A11 (Matrix.replicateCol Unit a12) (Matrix.replicateRow Unit a21)
    (Matrix.of fun _ _ => α)

/-- If `A₁₁` is nonsingular and `A` is singular, then `(v₁, 1)` is in the kernel of `A` iff
`A₁₁ v₁ + a₁₂ = 0`. -/
theorem main :
    ∀ (m : ℕ) (A11 : Matrix (Fin m) (Fin m) ℝ) (a12 a21 : Fin m → ℝ) (α : ℝ),
      A11.det ≠ 0 → (blockA A11 a12 a21 α).det = 0 →
        ∀ v1 : Fin m → ℝ,
          (blockA A11 a12 a21 α).mulVec (Sum.elim v1 (fun _ => 1)) = 0 ↔
            A11.mulVec v1 + a12 = 0 := by
  sorry

end OMA.S_mo_410566
