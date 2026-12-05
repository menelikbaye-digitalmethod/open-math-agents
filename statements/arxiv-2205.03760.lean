import Mathlib

/-!
# Regularized sampling and covariance identities

Rui Meng and Xianjin Yang, *Sparse Gaussian processes for solving nonlinear PDEs*,
Lemma 3.3, equations (3.14)–(3.16).
https://arxiv.org/abs/2205.03760

In orthonormal coordinates on the finite-dimensional inducing space, the rows of
the sampling matrix are the representers of the sampling functionals. Its transpose
is the adjoint and their Gram matrix is the sampled covariance. Both regularized
operators are bijective and satisfy the three identities of the lemma.
-/

namespace OMA.S_arxiv_2205_03760

open Matrix

theorem main : ∀ (m n : ℕ) (S : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ), 0 < γ →
    let Q := S * Sᵀ
    let A := Sᵀ * S + γ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let B := Q + γ • (1 : Matrix (Fin m) (Fin m) ℝ)
    Function.Bijective A.mulVec ∧ Function.Bijective B.mulVec ∧
    Sᵀ * B⁻¹ = A⁻¹ * Sᵀ ∧
    (∀ c : Fin m → ℝ, (A⁻¹ * Sᵀ) *ᵥ c = fun j => ∑ i, S i j * (B⁻¹ *ᵥ c) i) ∧
    1 - S * A⁻¹ * Sᵀ = γ • B⁻¹ := by
  sorry

end OMA.S_arxiv_2205_03760
