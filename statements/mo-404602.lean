import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Maximize the product of Hadamard matrix and a vector

Source: https://mathoverflow.net/questions/404602.
Credit: @yhay81

For an `n × n` Hadamard matrix `X` (entries in `{-1, 1}`, rows orthogonal) and a vector `w`, the
question asks for the `X` maximizing `min_i |(X w)_i|`. Since only absolute values matter, it
fixes the first column of `X` to be all ones, and says that for `n = 4` the matrices
`[[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]]` and
`[[1,-1,-1,-1],[1,-1,1,1],[1,1,-1,1],[1,1,1,-1]]` are the only two possible ones.

Taken literally this is not right (permuting the rows of a Hadamard matrix gives another one),
but the objective `min_i |(X w)_i|` only depends on the set of rows of `X`. Stated here: the
claim in that form. Every `4 × 4` integer matrix with entries in `{-1, 1}`, first column all
ones and pairwise orthogonal rows has, as its set of rows, the set of rows of one of the two
matrices above.

Not stated here: the actual optimization question for general `n` (e.g. `n = 32`).
-/

namespace OMA.S_mo_404602

/-- The rows of the first matrix of the question. -/
def rows₁ : Finset (Fin 4 → ℤ) :=
  {![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]}

/-- The rows of the second matrix of the question. -/
def rows₂ : Finset (Fin 4 → ℤ) :=
  {![1, -1, -1, -1], ![1, -1, 1, 1], ![1, 1, -1, 1], ![1, 1, 1, -1]}

/-- Up to the order of the rows, the two matrices are the only `4 × 4` Hadamard matrices with
first column all ones. -/
theorem main :
    ∀ X : Fin 4 → Fin 4 → ℤ,
      (∀ i j, X i j = 1 ∨ X i j = -1) → (∀ i, X i 0 = 1) →
      (∀ i j, i ≠ j → ∑ k, X i k * X j k = 0) →
      Finset.univ.image X = rows₁ ∨ Finset.univ.image X = rows₂ := by
  sorry

end OMA.S_mo_404602
