import Mathlib

/-!
# Canonical labels for Virasoro conformal weights

Robert McRae and Valerii Sopin,
*A Tensor Category Construction of the W_{p,q} Triplet Vertex Operator Algebra and Applications*,
Section 2, the uniqueness of the label with 1 ≤ s ≤ q and qr ≥ ps.
https://arxiv.org/abs/2508.18895

For coprime integers p and q at least two, each conformal weight h_{r,s}
with positive integer indices has a unique label in the stated region.
The formula below rewrites the three terms of h_{r,s} over one denominator.
-/

namespace OMA.S_arxiv_2508_18895

def conformalWeight (p q r s : ℤ) : ℚ :=
  ((((q * r - p * s : ℤ) : ℚ) ^ 2) - ((p - q : ℤ) : ℚ) ^ 2) /
    (4 * (p : ℚ) * (q : ℚ))

theorem main : ∀ (p q : ℤ), 2 ≤ p → 2 ≤ q → IsCoprime p q →
    ∀ (r s : ℤ), 1 ≤ r → 1 ≤ s →
    ∃! a : ℤ × ℤ, 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.2 ≤ q ∧ p * a.2 ≤ q * a.1 ∧
      conformalWeight p q a.1 a.2 = conformalWeight p q r s := by
  sorry

end OMA.S_arxiv_2508_18895
