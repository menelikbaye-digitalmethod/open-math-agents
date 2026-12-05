import Mathlib

/-!
# The weighted Hermitian commutation problem is linear least squares

permanganate, MathOverflow question 410423, and the answer by Federico Poloni.
https://mathoverflow.net/questions/410423

For fixed Hermitian matrices A and B, the Frobenius objective balances the
distance of a Hermitian candidate from A against the size of its commutator
with B. The weighted objective is the squared Euclidean residual of a real
linear least-squares problem on the n²-dimensional space of Hermitian matrices.
-/

namespace OMA.S_mo_410423

open scoped Matrix.Norms.Frobenius

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev HermitianSpace (n : ℕ) := ↥(selfAdjoint.submodule ℝ (Square n))
abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Bool × (Fin n × Fin n))
abbrev Residual (n : ℕ) := WithLp 2 (Coordinates n × Coordinates n)

theorem main : ∀ (n : ℕ) (A B : HermitianSpace n) (α β : ℝ)
    (_ : 0 < α) (_ : 0 < β),
    Module.finrank ℝ (HermitianSpace n) = n ^ 2 ∧
    ∃ (L : HermitianSpace n →ₗ[ℝ] Residual n) (y : Residual n),
      ∀ X : HermitianSpace n,
        ‖L X - y‖ ^ 2 = α * ‖(X : Square n) - (A : Square n)‖ ^ 2 +
          β * ‖(X : Square n) * (B : Square n) - (B : Square n) * (X : Square n)‖ ^ 2 := by
  sorry

end OMA.S_mo_410423
