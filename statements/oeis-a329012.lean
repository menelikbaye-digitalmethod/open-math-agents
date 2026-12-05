import Mathlib

/-!
# OEIS A329012

Source: https://oeis.org/A329012
Related sequence: https://oeis.org/A327322
Credit: @krezojh

Conjecture:
The lengths of blocks of consecutive equal decimal
digits occurring in the terms of A329012 are unbounded.
-/

namespace OMA.S_oeis_a329012

/-- Coefficient of x^(n-k) in
    (5*x + 5)^n - (5*x - 1)^n, for k ≤ n. -/
def coeff (n k : ℕ) : ℕ :=
  n.choose k * 5 ^ (n - k) *
    (if k % 2 = 0 then 5 ^ k - 1 else 5 ^ k + 1)

/-- The gcd of all coefficients of the polynomial. -/
def content (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).gcd (coeff n)

/-- The sequence A329012, indexed from 1, obtained
    by evaluating the primitive integer polynomial
    at x = 1. -/
def a (n : ℕ) : ℕ :=
  (10 ^ n - 4 ^ n) / content n

/-- The decimal representation of m contains a block
    of L consecutive equal digits.
    Artificial leading zeros are excluded. -/
def HasRepeatedDigits (m L : ℕ) : Prop :=
  ∃ j d : ℕ,
    d < 10 ∧
    10 ^ (j + L - 1) ≤ m ∧
    ∀ i : ℕ, i < L →
      (m / 10 ^ (j + i)) % 10 = d

/-- The lengths of consecutive equal-digit blocks
    occurring in A329012 are unbounded. -/
theorem main :
    ∀ L : ℕ, 0 < L →
      ∃ n : ℕ, 0 < n ∧ HasRepeatedDigits (a n) L := by
  sorry

end OMA.S_oeis_a329012
