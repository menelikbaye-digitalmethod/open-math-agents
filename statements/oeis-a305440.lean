import Mathlib

/-!
# OEIS A305440: indices k with A292518(k) = 0

Source: https://oeis.org/A305440
Credit: @max-otc

Claim: for k > 3957 there are no more terms, i.e. the coefficient A292518(k) is nonzero for every k > 3957.
A292518(k) is the coefficient of x^k in Product_{j>=1} (1 - x^(j(j+1)/2)), offset 0.
Convention: the product is truncated to j in 1..k, which does not change the coefficient of x^k,
because every factor with j > k has exponent j(j+1)/2 > k.
-/

namespace OMA.S_oeis_a305440

/-- A292518(k): coefficient of x^k in the product over j ≥ 1 of (1 - x^(j(j+1)/2)). -/
noncomputable def a (k : ℕ) : ℤ :=
  ((∏ j ∈ Finset.Icc 1 k, (1 - Polynomial.X ^ (j * (j + 1) / 2) : Polynomial ℤ))).coeff k

theorem main : ∀ k : ℕ, 3957 < k → a k ≠ 0 := by
  sorry

end OMA.S_oeis_a305440
