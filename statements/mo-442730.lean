import Mathlib

/-!
# The positive semidefinite solutions of X A Xᵀ = B

Source: https://mathoverflow.net/questions/442730
Credit: @t1c1

Let `A, B` be real symmetric positive semidefinite `n × n` matrices of full rank. The question asks
to understand the set of symmetric positive semidefinite `X` with `X A Xᵀ = B` (any solution has
the form `B^{1/2} O A^{-1/2}` with `O` orthogonal; which `O` give a symmetric positive
semidefinite `X`?). This file states that the set has exactly one element.

Conventions: positive semidefinite is Mathlib's `Matrix.PosSemidef`, which includes symmetry; full
rank means a nonzero determinant.
-/

namespace OMA.S_mo_442730

open Matrix

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ), A.PosSemidef → A.det ≠ 0 →
    B.PosSemidef → B.det ≠ 0 →
    ∃! X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef ∧ X * A * Xᵀ = B := by
  sorry

end OMA.S_mo_442730
