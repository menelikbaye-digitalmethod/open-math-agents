import Mathlib

/-!
The question asks for the versions of the spectral theorem. This file states its finite-dimensional
core: a Hermitian matrix A over ℝ or ℂ has real eigenvalues λ₁, …, λₙ with
charpoly(A) = ∏ (X − λᵢ).

Source: https://mathoverflow.net/questions/140252
-/

namespace OMA.S_mo_140252

/-- A Hermitian matrix has real eigenvalues that split its characteristic polynomial. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (A : Matrix (Fin n) (Fin n) 𝕜), A.IsHermitian →
    ∃ d : Fin n → ℝ, A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i : 𝕜)) := by
  sorry

end OMA.S_mo_140252
