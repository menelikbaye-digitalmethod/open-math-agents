import Mathlib

/-!
# Approximating singular values from positive off-diagonal entries

Source: https://mathoverflow.net/questions/235812
Credit: @marcusbuffett

A finite error guarantee on the singular values would in particular give a finite upper bound for every completion with the specified rank and off-diagonal data. The nonnegative singular values below are defined by the eigenvalue equation for the Gram matrix.
-/

namespace OMA.S_mo_235812

theorem main : ∀ (n k : ℕ), k < n →
    ∀ D : Matrix (Fin n) (Fin n) ℝ, (∀ i j, i ≠ j → 0 < D i j) →
    ∃ K : ℝ, ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsSymm → A.rank = k →
      (∀ i, 0 < A i i) → (∀ i j, i ≠ j → A i j = D i j) →
      ∀ s : ℝ, 0 ≤ s → (∃ v : Fin n → ℝ, v ≠ 0 ∧
        (A.transpose * A).mulVec v = s ^ 2 • v) → s ≤ K := by sorry

end OMA.S_mo_235812
