import Mathlib

/-!
# Spectral Gram factor of a real positive semidefinite matrix

Source: https://mathoverflow.net/questions/41808

For the orthogonal eigenvector matrix U and the diagonal matrix D of eigenvalues,
X = U√D is a spectral Gram factor. It satisfies X Xᵀ = M. The positive semidefinite
square root is instead X Uᵀ = U√D Uᵀ.
-/

namespace OMA.S_mo_41808

open Matrix Unitary

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef),
      let h := hM.isHermitian
      let U := h.eigenvectorUnitary
      let D := diagonal (Real.sqrt ∘ h.eigenvalues)
      let X := (U : Matrix (Fin n) (Fin n) ℝ) * D
      let S := X * (star U : Matrix (Fin n) (Fin n) ℝ)
      X * Xᵀ = M ∧ S.PosSemidef ∧ S * S = M := by
  sorry

end OMA.S_mo_41808
