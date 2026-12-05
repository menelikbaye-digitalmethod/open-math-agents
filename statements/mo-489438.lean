import Mathlib

namespace OMA.S_mo_489438

theorem main : ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) ℂ), T.IsUpperTriangular →
    ∀ i : Fin n,
      Real.sqrt ((∏ j, Complex.normSq (T j j)) /
        ((∑ j, ∑ k, Complex.normSq (T k j)) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1)) ≤
      Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self T).eigenvalues i) := by sorry

end OMA.S_mo_489438
