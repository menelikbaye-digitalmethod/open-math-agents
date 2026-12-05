import Mathlib

/-!
# Quantitative estimates for diagonally dominant matrices

Source: https://arxiv.org/abs/2303.12172, Lemma 4.13 and Corollary 4.14 of
*Algorithmic Threshold for Multi-Species Spherical Spin Glasses*,
by Brice Huang and Mark Sellke.

For a real matrix with positive diagonal and negative off-diagonal entries,
zero row sums give a bound on the spread of a vector from a one-sided bound
on its image. Positive row sums give a bound on every absolute coordinate
from a two-sided bound on its image, and in particular imply a trivial kernel.
-/

namespace OMA.S_arxiv_2303_12172

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, 0 < A i i) → (∀ i j, i ≠ j → A i j < 0) →
    (∀ a ε : ℝ, 0 < a → 0 ≤ ε →
      (∀ i j, i ≠ j → a ≤ |A i j|) →
      (∀ i, ∑ j, A i j = 0) →
      ∀ v : Fin n → ℝ, (∀ i, A.mulVec v i ≤ ε) →
        ∀ i j, |v i - v j| ≤ ε / a) ∧
    (∀ d ε : ℝ, 0 < d → 0 ≤ ε →
      (∀ i, d ≤ ∑ j, A i j) →
      ∀ v : Fin n → ℝ, (∀ i, |A.mulVec v i| ≤ ε) →
        ∀ i, |v i| ≤ ε / d) ∧
    ((∀ i, 0 < ∑ j, A i j) → ∀ v : Fin n → ℝ, A.mulVec v = 0 → v = 0) := by
  sorry

end OMA.S_arxiv_2303_12172
