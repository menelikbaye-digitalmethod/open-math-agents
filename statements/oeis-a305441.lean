import Mathlib

/-!
# OEIS A305441: indices k where A305355(k) = 0

Source: https://oeis.org/A305441
Credit: @max-otc

Claim: for k > 10316 there are no more terms, i.e. the coefficient of x^k in
Product_{j>=1} (1 - x^(j*(3*j-1)/2)) is nonzero for every k > 10316.
Convention: A305355 has offset 0; the product is truncated to j in 1..k, which does not change
the coefficient of x^k because the factor for j has lowest nonconstant term of degree j(3j-1)/2 ≥ j.
-/

namespace OMA.S_oeis_a305441

open Polynomial

/-- A305355(k): coefficient of x^k in the product of (1 - x^(j(3j-1)/2)) over j ≥ 1
(truncated to j ≤ k, which suffices). -/
noncomputable def a (k : ℕ) : ℤ :=
  ((∏ j ∈ Finset.Icc 1 k, (1 - (X : ℤ[X]) ^ (j * (3 * j - 1) / 2))).coeff k)

theorem main : ∀ k : ℕ, 10316 < k → a k ≠ 0 := by
  sorry

end OMA.S_oeis_a305441
