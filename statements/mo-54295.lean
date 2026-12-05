import Mathlib

open scoped Kronecker Matrix

namespace OMA.S_mo_54295

/-- The matrix-free action of `X ⊗ X + Xᵀ ⊗ Xᵀ`. Under vectorization an
eigenvector can be represented by an `n × n` matrix, and each step of an
iterative eigensolver can use ordinary matrix products. -/
theorem main : ∀ (n : ℕ) (X Y : Matrix (Fin n) (Fin n) ℝ),
    (X ⊗ₖ X + X.transpose ⊗ₖ X.transpose) *ᵥ Y.vec =
      (X * Y * X.transpose + X.transpose * Y * X).vec := by
  sorry

end OMA.S_mo_54295
