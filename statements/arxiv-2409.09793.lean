import Mathlib

/-!
# Principal 2 × 2 and 3 × 3 minors of the Fourier matrix of square-free order

Source: https://arxiv.org/abs/2409.09793, Theorem 1.1 for r ∈ {2, 3} (Alexander Caragea and
Dae Gwan Lee, On the principal minors of Fourier matrices)

The N-dimensional Fourier matrix is F_N = (ω^(kℓ)) for 0 ≤ k, ℓ ≤ N − 1, where
ω = exp(2πi/N). For a set K ⊆ {0, …, N − 1} the principal submatrix F_N[K] keeps the rows
and columns indexed by K. The abstract states that if N ≥ 4 is square-free, then every 2 × 2
and every 3 × 3 principal minor of F_N is nonzero. (Theorem 1.1 also covers r = N − 3 and
r = N − 2 through a complementarity argument; only r = 2 and r = 3 are stated here.)
-/

namespace OMA.S_arxiv_2409_09793

open Complex

/-- The primitive N-th root of unity exp(2πi/N). -/
noncomputable def ω (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- The principal submatrix F_N[K] of the Fourier matrix, indexed by the elements of K. -/
noncomputable def fourierPrincipal (N : ℕ) (K : Finset (Fin N)) : Matrix K K ℂ :=
  Matrix.of fun i j => ω N ^ ((i : Fin N).val * (j : Fin N).val)

theorem main : ∀ N : ℕ, 4 ≤ N → Squarefree N → ∀ K : Finset (Fin N),
    (K.card = 2 ∨ K.card = 3) → (fourierPrincipal N K).det ≠ 0 := by
  sorry

end OMA.S_arxiv_2409_09793
