import Mathlib

open scoped BigOperators TensorProduct

namespace OMA.S_mo_225782

/-- The generic matrix has one indeterminate for each row and column pair. -/
noncomputable def genericMatrix (k : Type*) [Field k] (m n : ℕ) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- Increasing row and column embeddings index the minors in their usual order. -/
noncomputable def minorIdeal (k : Type*) [Field k] (m n r : ℕ) :
    Ideal (MvPolynomial (Fin m × Fin n) k) :=
  Ideal.span (Set.range fun p : (Fin (r + 1) ↪o Fin m) × (Fin (r + 1) ↪o Fin n) =>
    ((genericMatrix k m n).submatrix p.1 p.2).det)

/-- The map on coordinate rings sends a generic matrix to the product of two generic matrices. -/
noncomputable def multiplicationMap (k : Type*) [Field k] (m n r : ℕ) :
    MvPolynomial (Fin m × Fin n) k →ₐ[k]
      (MvPolynomial (Fin m × Fin r) k ⊗[k] MvPolynomial (Fin r × Fin n) k) :=
  MvPolynomial.aeval fun p =>
    ∑ l : Fin r, MvPolynomial.X (p.1, l) ⊗ₜ[k] MvPolynomial.X (l, p.2)

/-- MathOverflow 225782 asks whether the ideal of the `(r + 1)`-minors is prime and
whether it is the kernel of the coordinate-ring map induced by matrix multiplication.
The row, column and intermediate index sets have sizes `m`, `n` and `r`. -/
theorem main :
    ∀ (k : Type*) [Field k] (m n r : ℕ), 0 < m → 0 < n → 0 < r →
      (minorIdeal k m n r).IsPrime ∧
        minorIdeal k m n r = RingHom.ker (multiplicationMap k m n r).toRingHom := by
  sorry

end OMA.S_mo_225782
