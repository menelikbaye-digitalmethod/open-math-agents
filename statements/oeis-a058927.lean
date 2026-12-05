import Mathlib

/-!
# A058927: Numerators of series related to triangular cacti

Source: https://oeis.org/A058927
Related: https://oeis.org/A034940 (rooted labeled triangular cacti), https://oeis.org/A052750,
https://oeis.org/A000165, https://oeis.org/A058928 (denominators).

Conjecture (L. Edson Jeffery, Jan 09 2012), as stated in the entry:
S(x) = Sum_{n>=0} ((2*n+1)^(n-1)/(n!*2^n))*x^(2*n+1) = (A052750(n)/A000165(n))*x^(2*n+1).
Letting D_n be the set of divisors of n! and d_n = max(k in D_n : k | (2*n+1)^(n-1)),
then a(n)=A052750(n)/d_n.
The entry adds (Andrew Howroyd, Aug 30 2018) that the conjecture is correct and follows from
the formula for A034940.

Formalization notes.
* The series S(x) is the e.g.f. of A034940 restricted to odd powers:
  S(x) = Sum_{n>=0} A034940(n) x^(2n+1)/(2n+1)!, so its coefficient of x^(2n+1) is
  `coeffS n = A034940(n)/(2n+1)!` (entry formula: a(n) = numerator(A034940(n)/(2n+1)!)).
  A034940(n) is taken in the closed form (2n-1)!! (2n+1)^n given in that entry (Elkies).
* `a n` is the numerator of `coeffS n`, offset 0, matching the data 1, 1, 5, 49, 243, ...
* A052750(n) = (2n+1)^(n-1); in the rational coefficient this is a power with integer
  exponent n-1 (equal to 1 at n = 0). As a natural number we use `(2n+1)^(n-1)` with truncated
  exponent, which agrees since the base is 1 at n = 0.
* `d n` is the largest divisor of n! dividing A052750(n), written as a supremum over the
  (nonempty, as it contains 1) finite set of such divisors.
* The conjecture is the conjunction of the coefficient formula and a(n) = A052750(n)/d_n,
  stated in ℚ so the division is not truncated.
-/

namespace OMA.S_oeis_a058927

/-- A034940(n) = (2n-1)!! (2n+1)^n, rooted labeled triangular cacti with 2n+1 nodes. -/
def A034940 (n : ℕ) : ℕ := Nat.doubleFactorial (2 * n - 1) * (2 * n + 1) ^ n

/-- Coefficient of x^(2n+1) in S(x) = Sum A034940(n) x^(2n+1)/(2n+1)!. -/
def coeffS (n : ℕ) : ℚ := (A034940 n : ℚ) / (Nat.factorial (2 * n + 1) : ℚ)

/-- A058927(n): numerator of the coefficient of x^(2n+1) in S(x). -/
def a (n : ℕ) : ℤ := (coeffS n).num

/-- A052750(n) = (2n+1)^(n-1). -/
def A052750 (n : ℕ) : ℕ := (2 * n + 1) ^ (n - 1)

/-- d_n = max of the divisors k of n! with k | (2n+1)^(n-1). -/
def d (n : ℕ) : ℕ := ((Nat.divisors (Nat.factorial n)).filter (fun k => k ∣ A052750 n)).sup id

theorem main : ∀ n : ℕ,
    coeffS n = ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1)) / ((Nat.factorial n : ℚ) * 2 ^ n) ∧
    (a n : ℚ) = (A052750 n : ℚ) / (d n : ℚ) := by
  sorry

end OMA.S_oeis_a058927
