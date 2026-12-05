import Mathlib

namespace OMA.S_mo_301969

theorem main : ∀ (m n k : ℕ), m ≤ n → m + 1 ≤ k →
    (∫ z : ℝ in 0..1, ordinaryHypergeometric ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) z *
      ordinaryHypergeometric ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) z) =
    ∑ i ∈ Finset.range (n - m + 1), ∑ j ∈ Finset.range (k - (m + 1) + 1),
      ordinaryHypergeometricCoefficient ((m : ℝ) - n) (m + n + 1 : ℝ) (m + 1 : ℝ) i *
      ordinaryHypergeometricCoefficient ((m : ℝ) - k + 1) (m + k + 2 : ℝ) (m + 2 : ℝ) j /
      (i + j + 1 : ℝ) := by sorry

end OMA.S_mo_301969
