import Mathlib

/-!
# Convex reformulation of minimum diagonal determinant

Source: https://mathoverflow.net/questions/440182

The author clarifies in the comments that a convex reformulation suffices.
The statement concerns reformulation and does not assert a complexity bound.

For a real matrix A we add a diagonal to the symmetric matrix with A
and its transpose in the off-diagonal blocks. In logarithmic coordinates
the positive semidefinite constraint on this sum defines a convex set.
The product of the diagonal entries is the exponential of the sum of
their logarithms, so minimizing that product is equivalent to minimizing
a linear objective over the convex set. With no zero row or column the
positive semidefinite constraint forces every diagonal entry to be positive.
If a row or column vanishes, a feasible diagonal achieves product zero.
-/

namespace OMA.S_mo_440182

open scoped BigOperators

def block {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 A A.transpose 0

noncomputable def logFeasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Set ((Fin n ⊕ Fin n) → ℝ) :=
  {u | (block A + Matrix.diagonal (fun i => Real.exp (u i))).PosSemidef}

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    Convex ℝ (logFeasible A) ∧
    (∀ u : (Fin n ⊕ Fin n) → ℝ, (∏ i, Real.exp (u i)) = Real.exp (∑ i, u i)) ∧
    (∀ d : (Fin n ⊕ Fin n) → ℝ,
      (∀ i : Fin n, ∃ j, A i j ≠ 0) →
      (∀ j : Fin n, ∃ i, A i j ≠ 0) →
      (block A + Matrix.diagonal d).PosSemidef →
      ∃ u ∈ logFeasible A, ∀ i, Real.exp (u i) = d i) ∧
    (((∃ i : Fin n, ∀ j, A i j = 0) ∨ (∃ j : Fin n, ∀ i, A i j = 0)) →
      ∃ d : (Fin n ⊕ Fin n) → ℝ, (block A + Matrix.diagonal d).PosSemidef ∧
        (∏ i, d i) = 0) := by
  sorry

end OMA.S_mo_440182
