import Mathlib

/-!
# Is every stable matrix orthogonally similar to a D-skew-symmetric matrix?

Source: https://mathoverflow.net/questions/312794
Credit: @JeremyDevs

Question (MathOverflow 312794, 2018). A matrix `A ∈ ℝ^{n×n}` is said to be `D`-skew-symmetric if
there exists a diagonal matrix `D ≻ 0` such that `(A - diag(A)) D` is skew-symmetric, where
`diag(A)` is the diagonal matrix with the diagonal entries of `A`. Let `A ∈ ℝ^{n×n}` be a matrix
with eigenvalues `λ_i` such that `Re(λ_i) < 0`. Is `A` orthogonally similar to a
`D`-skew-symmetric matrix with non-positive diagonal? (True for `n = 2` and when `A + Aᵀ ⪯ 0`.)

`main` states the affirmative answer.

Conventions:
* The eigenvalue hypothesis is on the spectrum of `A` viewed as a complex matrix.
* "Orthogonally similar" means `B = Qᵀ A Q` with `Qᵀ Q = 1`; `D` is `Matrix.diagonal d` with all
  `d i > 0`.
-/

namespace OMA.S_mo_312794

/-- Every real matrix whose eigenvalues have negative real part is orthogonally similar to a
`D`-skew-symmetric matrix with non-positive diagonal. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.re < 0) →
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), Q.transpose * Q = 1 ∧ (∀ i, 0 < d i) ∧
      (∀ i, (Q.transpose * A * Q) i i ≤ 0) ∧
      ((Q.transpose * A * Q - Matrix.diagonal fun i => (Q.transpose * A * Q) i i) *
        Matrix.diagonal d).transpose =
      -((Q.transpose * A * Q - Matrix.diagonal fun i => (Q.transpose * A * Q) i i) *
        Matrix.diagonal d) := by
  sorry

end OMA.S_mo_312794
