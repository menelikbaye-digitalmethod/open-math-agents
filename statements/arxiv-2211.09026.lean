import Mathlib

/-!
# Trace obstruction in the classification of ω-Lie algebras

Zhiqi Chen, Junna Ni, and Jianhua Yu, *The classification of ω-Lie algebras*,
Section 3.1, case 2, obstruction immediately before the NP₁ normalization.
https://arxiv.org/abs/2211.09026

On the nonzero abelian summand, the ω-Jacobi identity becomes the matrix
identity aA + bB − AB + BA = I. Taking traces determines the weighted
trace and rules out the simultaneous vanishing of both bracket
coefficients a and b in this classification case.
-/

namespace OMA.S_arxiv_2211_09026

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (a b : ℂ),
    0 < n → a • A + b • B - A * B + B * A = 1 →
    a * A.trace + b * B.trace = (n : ℂ) ∧ (a ≠ 0 ∨ b ≠ 0) := by
  sorry

end OMA.S_arxiv_2211_09026
