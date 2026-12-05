import Mathlib

/-!
The question asks whether one must take weak closures to apply the spectral theorem to operators.
This file states the finite-dimensional case, where no closure is needed: a self-adjoint (symmetric)
operator T on an n-dimensional complex inner product space has an orthonormal basis of eigenvectors
with real eigenvalues.

Source: https://mathoverflow.net/questions/24440
-/

namespace OMA.S_mo_24440

/-- Spectral theorem over ℂ: a symmetric operator has an orthonormal eigenbasis with real
eigenvalues. -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (n : ℕ) (T : E →ₗ[ℂ] E), T.IsSymmetric → Module.finrank ℂ E = n →
    ∃ (b : OrthonormalBasis (Fin n) ℂ E) (μ : Fin n → ℝ), ∀ i, T (b i) = (μ i : ℂ) • b i := by
  sorry

end OMA.S_mo_24440
