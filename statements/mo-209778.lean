import Mathlib

/-!
# Spectral radius of a rank-one perturbation

Source: https://mathoverflow.net/questions/209778
Problem by an anonymous user (MathOverflow; CC BY-SA 3.0).

The question asks what can be said about the spectral radius of `A + u vᵀ`.
A comment by Christian Remling points out that it cannot be bounded in terms
of the spectral radius of `A` and the norms of `u` and `v` alone. The statement
below formalizes this: no function `F` gives
`ρ(A + u vᵀ) ≤ F (ρ(A), ‖u‖, ‖v‖)` for all complex square matrices `A` and
vectors `u`, `v`, where `ρ` is the largest modulus of an eigenvalue and `‖·‖`
is the Euclidean norm.
-/

namespace OMA.S_mo_209778

/-- `μ` is an eigenvalue of the square matrix `M`. -/
def IsEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, x ≠ 0 ∧ Matrix.mulVec M x = μ • x

/-- The spectral radius: the largest modulus of an eigenvalue. -/
noncomputable def specRad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ μ : ℂ, IsEigenvalue M μ ∧ r = ‖μ‖}

/-- The Euclidean norm of a vector. -/
noncomputable def euclNorm {n : ℕ} (u : Fin n → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖u i‖ ^ 2)

/-- The spectral radius of `A + u vᵀ` admits no bound in terms of the spectral
radius of `A` and the norms of `u` and `v`. -/
theorem main : ¬ ∃ F : ℝ → ℝ → ℝ → ℝ, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ),
    specRad (A + Matrix.vecMulVec u v) ≤ F (specRad A) (euclNorm u) (euclNorm v) := by
  sorry

end OMA.S_mo_209778
