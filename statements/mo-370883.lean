import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic

/-!
# Generic linear subspaces of symmetric matrices

Source: https://mathoverflow.net/questions/370883
Credit: @yhay81

The question considers linear subspaces `L` of the real traceless symmetric `n × n` matrices
such that every nonzero `A ∈ L` has `n` distinct eigenvalues, and asks for the largest
possible dimension. A comment (YCor) names it `b(n)` and says: "so far I only see `b(n) ≥ 2`
for `n` even and `b(n) ≥ 1` for `n` odd. Any better lower bound? Do you know what is
`b(3) ∈ {1,2,3,4}`?"

Stated here: `b(3) ≥ 2`, that is, there is a `2`-dimensional subspace `L` of the real `3 × 3`
matrices, all of whose elements are symmetric and traceless, such that every nonzero `A ∈ L`
has three distinct eigenvalues. A real symmetric matrix has only real eigenvalues, counted by
its characteristic polynomial, so "three distinct eigenvalues" is written as: the
characteristic polynomial of `A` is `(X - λ₁)(X - λ₂)(X - λ₃)` with real `λ₁ < λ₂ < λ₃`.

Not stated here: the exact value of `b(3)`, and the optimal bound for general `n`.
-/

namespace OMA.S_mo_370883

open Polynomial

/-- There is a plane of traceless symmetric real `3 × 3` matrices whose nonzero elements all
have three distinct eigenvalues. -/
theorem main :
    ∃ L : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ), Module.finrank ℝ L = 2 ∧
      (∀ A ∈ L, A.IsSymm ∧ A.trace = 0) ∧
      ∀ A ∈ L, A ≠ 0 → ∃ l₁ l₂ l₃ : ℝ, l₁ < l₂ ∧ l₂ < l₃ ∧
        A.charpoly = (X - C l₁) * (X - C l₂) * (X - C l₃) := by
  sorry

end OMA.S_mo_370883
