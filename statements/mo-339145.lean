import Mathlib

/-!
# Leading eigenvector value problem as an optimisation problem for asymmetric matrices

Source: https://mathoverflow.net/questions/339145
Credit: @jaredwilder

READING CHOICES:
- Matrices are arbitrary square real matrices indexed by Fin n, matching the source.
- The Frobenius norm squared is the sum of squared entries of A - x xᵀ.
- The symmetric part is (A + Aᵀ)/2, exactly as in the question.
- Generalization to asymmetric A is stated as equality of global minimizer sets
  of the rank-one objective for A and its symmetric part, not as an assertion
  that eigenvectors of the non-symmetric A itself solve the problem.
- No positive definiteness or nonzero leading eigenvalue assumption is added.
- Dimension zero is included because the identity also applies there.
- The theorem expresses coincidence of global minima, not just stationary points.
-/
namespace OMA.S_mo_339145

def rankOneCost {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - x i * x j) ^ 2

noncomputable def symmetricPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j + A j i) / 2

/-- Minimizing the rank-one Frobenius error for an arbitrary real square matrix
is equivalent to minimizing it for its symmetric part. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      (∀ y : Fin n → ℝ, rankOneCost A x ≤ rankOneCost A y) ↔
      (∀ y : Fin n → ℝ,
        rankOneCost (symmetricPart A) x ≤ rankOneCost (symmetricPart A) y) := by
  sorry

end OMA.S_mo_339145
