import Mathlib

/-!
# The horizontal dimension of a Heisenberg-type Lie algebra is even

Roberto Bramati, Paolo Ciatti, John Green, and James Wright,
*Oscillating spectral multipliers on groups of Heisenberg type*, Section 2,
the dimension consequence of the defining identity for J.
https://arxiv.org/abs/2011.13987

The volume form on the horizontal coordinates detects the parity obstruction.
Choose a nonzero central covector and write its endomorphism in an orthonormal
basis. The determinant of its square is nonnegative, while the determinant of
the negative squared-length scalar matrix is negative in odd dimension.
-/

namespace OMA.S_arxiv_2011_13987

theorem main : ∀ (d₁ d₂ : ℕ), 0 < d₂ →
    ∀ J : (Fin d₂ → ℝ) → Matrix (Fin d₁) (Fin d₁) ℝ,
      (∀ μ ≠ 0, J μ * J μ = - (∑ i, μ i ^ 2) • 1) →
      Even d₁ := by
  sorry

end OMA.S_arxiv_2011_13987
