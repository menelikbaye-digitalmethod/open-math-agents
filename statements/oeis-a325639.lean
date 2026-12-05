import Mathlib

/-!
# OEIS A325639: all terms after the first are even

Source: https://oeis.org/A325639

Credit: @max-otc

Claim: every n ≥ 1 with A091255(n, sigma(n)) = n, other than n = 1, is even.
Conventions: A091255(x, y) is the gcd of the GF(2)[X] polynomials whose coefficients are the binary digits of x and y, converted back to a number by evaluating at X = 2. Over GF(2) the only unit is 1, so the gcd is unique.
Not stated here: the remark that this would imply there are no odd perfect numbers.
-/

namespace OMA.S_oeis_a325639

open Polynomial

/-- The polynomial over GF(2) whose coefficients are the binary digits of n. -/
noncomputable def toPoly (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n.size, if n.testBit i then (X : (ZMod 2)[X]) ^ i else 0

/-- Convert a polynomial over GF(2) back to the natural number with the same binary digits. -/
noncomputable def ofPoly (p : (ZMod 2)[X]) : ℕ :=
  ∑ i ∈ p.support, 2 ^ i

/-- A091255(x, y): gcd of the GF(2) polynomials of x and y, converted back to a number. -/
noncomputable def A091255 (x y : ℕ) : ℕ :=
  ofPoly (EuclideanDomain.gcd (toPoly x) (toPoly y))

/-- Membership in A325639: n ≥ 1 and A091255(n, sigma(n)) = n. -/
def InSeq (n : ℕ) : Prop :=
  0 < n ∧ A091255 n (ArithmeticFunction.sigma 1 n) = n

theorem main : ∀ n : ℕ, InSeq n → n ≠ 1 → Even n := by
  sorry

end OMA.S_oeis_a325639
