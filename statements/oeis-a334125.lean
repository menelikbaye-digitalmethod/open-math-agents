import Mathlib

/-!
# A334125: Subsets of {1, 3, ..., 2n-1} summing to 0 mod 2n-1

Source: https://oeis.org/A334125
-- Credit: @julianibarz

Statement:
Formula line of A334125: Conjecture: a(n) = 2*abs(A178738(n)),
where a(n) is the number of subsets of {1, 3, ..., 2*n-1} which sum to 0 modulo 2*n-1.

Conventions:
- Offset 1: the claim is for all n >= 1.
- `a n` counts subsets S of {2i+1 : i < n} with (sum of S) mod (2n-1) = 0; the empty
  set counts (its sum is 0). For n = 1 the modulus is 1, so all subsets count.
- A178738 (offset 1) is defined as in its OEIS programs (Maple by R. J. Mathar,
  Mathematica by J. F. Alcover): with c(d) = (-1)^binomial((d+1)/2, 2) * 2^((d-1)/2)
  (A016116(d-1) with signs in blocks of four), b(m) = Sum_{d | m} moebius(m/d) c(d) is
  its Moebius transform, and A178738(n) = b(2n-1)/(2n-1).
- The division is taken in the rationals, so no integer truncation is involved; the
  conjecture is stated as an equality of rationals.
- The OEIS entry also gives a later proof sketch (A. Ferudun, 2026); the statement
  below is the conjecture as written.
-/

namespace OMA.S_oeis_a334125

/-- The set {1, 3, ..., 2n-1}. -/
def oddSet (n : ℕ) : Finset ℕ := (Finset.range n).image (fun i => 2 * i + 1)

/-- A334125: number of subsets of {1, 3, ..., 2n-1} whose sum is 0 modulo 2n-1. -/
def a (n : ℕ) : ℕ :=
  ((oddSet n).powerset.filter (fun S => S.sum id % (2 * n - 1) = 0)).card

/-- A016116(d-1) with negative signs in blocks of four, evaluated at odd d. -/
def signedPow (d : ℕ) : ℤ := (-1) ^ Nat.choose ((d + 1) / 2) 2 * 2 ^ ((d - 1) / 2)

/-- Moebius transform of `signedPow`. -/
def b (m : ℕ) : ℤ :=
  ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℤ) * signedPow d

/-- A178738(n) = b(2n-1)/(2n-1). -/
def A178738 (n : ℕ) : ℚ := (b (2 * n - 1) : ℚ) / ((2 * n - 1 : ℕ) : ℚ)

theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℚ) = 2 * |A178738 n| := by
  sorry

end OMA.S_oeis_a334125
