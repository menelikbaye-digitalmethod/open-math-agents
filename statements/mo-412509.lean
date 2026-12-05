import Mathlib

/-!
# Analysis proof of dual number spectral theorem

Source: https://mathoverflow.net/questions/412509 (wlad, 25 December 2021)
Credit: @sobrien032

Is there an analysis-type proof of the above spectral theorem? I imagine the statement is then:

> Given a smooth symmetric-matrix-valued function $M(\varepsilon)$, there exist matrix-valued functions $U(\varepsilon)$ and $S(\varepsilon)$ (which are always orthogonal and diagonal as matrices respectively) such that $M(\varepsilon) = U(\varepsilon) S(\varepsilon) U(\varepsilon)^T$ and the functions $U$ and $S$ are differentiable at $0$.

A stronger statement is likely possible. Also, we are not assuming that the eigenvalues are pairwise distinct.

`main` states the proposed exact smooth factorization.

Conventions:
* The parameter runs over the reals, with zero an interior point. All matrices are real square
  matrices of one arbitrary finite size, indexed by `Fin n`.
* Smooth means `ContDiff ℝ ∞`. Differentiability of both factors is at zero in the ambient real
  matrix space, using Mathlib's entrywise sup norm.
* Symmetry is `Matrix.IsSymm`, orthogonality is membership in `Matrix.orthogonalGroup`,
  and diagonality is `Matrix.IsDiag`. These and the exact factorization hold at every
  parameter value. There is no condition on eigenvalue multiplicities.
* The statement formalizes the displayed analytic claim. The request for a style of proof,
  the possibility of a stronger statement, and the algebraic dual-number background are
  omitted. The displayed equality has no error term.
-/

namespace OMA.S_mo_412509

open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- The smooth spectral factorization proposed in the question. -/
theorem main : ∀ (n : ℕ) (M : ℝ → Matrix (Fin n) (Fin n) ℝ),
    ContDiff ℝ ∞ M →
    (∀ t, (M t).IsSymm) →
    ∃ U S : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, U t ∈ Matrix.orthogonalGroup (Fin n) ℝ) ∧
      (∀ t, (S t).IsDiag) ∧
      (∀ t, M t = U t * S t * (U t)ᵀ) ∧
      DifferentiableAt ℝ U 0 ∧ DifferentiableAt ℝ S 0 := by
  sorry

end OMA.S_mo_412509
