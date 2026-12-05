import Mathlib

/-!
The question asks for geometric interpretations of the spectral theorem beyond finite dimensions.
This file states the finite-dimensional real theorem being extended: a symmetric operator T on an
n-dimensional real inner product space has an orthonormal basis of eigenvectors, T bᵢ = μᵢ bᵢ.

Source: https://mathoverflow.net/questions/513908
-/

namespace OMA.S_mo_513908

/-- Spectral theorem: a symmetric operator has an orthonormal eigenbasis. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (n : ℕ) (T : E →ₗ[ℝ] E), T.IsSymmetric → Module.finrank ℝ E = n →
    ∃ (b : OrthonormalBasis (Fin n) ℝ E) (μ : Fin n → ℝ), ∀ i, T (b i) = μ i • b i := by
  sorry

end OMA.S_mo_513908
