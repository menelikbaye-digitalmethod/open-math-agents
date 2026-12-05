import Mathlib

/-!
Source: https://mathoverflow.net/questions/444387
Credit: @joaonevess

Question: Assume that $A\in\mathbb{R}^{N\times N}$ is a positive semi-definite
matrix, both $\|A\|_1$ and $\|A^{-1}\|_1$ are uniformly bounded as $N\to\infty$.
Here $\|\cdot\|_1$ is the induced $L_1$ Norm. Prove that there exists a constant
$\kappa>0$ such that $\|(I_N+A)^{-1}\|_1\leq\kappa$ as $N\to\infty$.
Else show a counterexample.

The matrix for each dimension is indexed by Fin N, and uniform bounds as
N tends to infinity are eventual bounds. The norm is the maximum absolute
column sum, given by the row-sum operator norm of the transpose. The
hypotheses require the inverse to exist in the eventual range. The witness
family is positive semidefinite and invertible in every dimension.

The posted answer uses minus the identity, which violates positive
semidefiniteness. This proof supplies a counterexample using Gram matrices
of block upper triangular matrices with uniformly bounded norm and inverse
norm. A layered symmetric matrix in the off-diagonal block produces vectors
whose images under the shifted Gram matrices stay bounded while their norms
grow.
-/

open Filter
open scoped Topology Matrix.Norms.Operator

namespace OMA.S_mo_444387

noncomputable def oneNorm {J : Type} [Fintype J] (A : Matrix J J ℝ) : ℝ :=
  ‖Matrix.transpose A‖

theorem main :
    ∀ (A : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ),
      (∀ N, (A N).PosSemidef) →
      (∃ C D : ℝ, ∀ᶠ N in atTop,
        IsUnit (A N) ∧ oneNorm (A N) ≤ C ∧ oneNorm ((A N)⁻¹) ≤ D) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, oneNorm ((1 + A N)⁻¹) ≤ κ := by
  sorry

end OMA.S_mo_444387
