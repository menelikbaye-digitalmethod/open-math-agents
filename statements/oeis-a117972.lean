import Mathlib

/-!
# A117972: Numerator of zeta'(-2n), n >= 0

Source: https://oeis.org/A117972 (Eric W. Weisstein, Apr 06 2006)

The claim stated here, from the COMMENTS of the entry:

  a(n), n >= 2: Denominators of Maclaurin series for 1 - ((sin x)/x)^2, the correlation
  function in Montgomery's pair correlation conjecture. - Daniel Forgues, Oct 16 2011

Formalization notes.
* The sequence. zeta'(-2n) itself is irrational; as explained in the entry (Andrei Zabolotskii,
  Sep 23 2021), a(n) is the numerator of the rational number
  f(n) = (-1)^n * (2n)! / 2^(2n+1)
  (FORMULA section: a(n) = numerator(f(n)) where f(n) = (2*n)!/2^(2*n + 1)(-1)^n), which for
  n > 0 equals Pi^(2n) * zeta'(-2n) / zeta(2n+1), by the classical value
  zeta'(-2n) = (-1)^n (2n)! zeta(2n+1) / (2 (2 Pi)^(2n)). The EXAMPLE section lists
  f(1), f(2), ... = -1/4, 3/4, -45/8, 315/4, ...; the DATA starts 1, -1, 3, -45, 315, -14175.
  Here `f n : ℚ` is this rational and `a n := (f n).num` (an integer, with the sign of the
  data). Offset 0 as in the entry.
* The Maclaurin series. It is taken as a formal power series over ℚ. `PowerSeries.sin ℚ` is
  Mathlib's series of sin x; (sin x)/x is the series obtained by dividing it by x, that is
  `sinOverX` with coefficient of x^k equal to the coefficient of x^(k+1) in sin x. The series
  of 1 - ((sin x)/x)^2 is `M = 1 - sinOverX ^ 2`.
  It begins x^2/3 - 2x^4/45 + x^6/315 - 2x^8/14175 + ...; only even powers occur and its
  constant term is 0, so the n-th nonzero term (n >= 2, matching the n >= 2 of the comment)
  is the coefficient of x^(2n-2), i.e. a(2) = 3 belongs to x^2, a(3) = -45 to x^4, etc.
* Denominators are positive (`Rat.den`) while the terms a(n) alternate in sign, so the claim
  is stated with the absolute value |a(n)|.
* `main`: for every n >= 2, the denominator of the coefficient of x^(2n-2) in M equals |a(n)|.
-/

namespace OMA.S_oeis_a117972

open PowerSeries

/-- f(n) = (-1)^n (2n)! / 2^(2n+1); a(n) is its numerator. -/
def f (n : ℕ) : ℚ := (-1) ^ n * ((2 * n).factorial : ℚ) / 2 ^ (2 * n + 1)

/-- A117972(n). -/
def a (n : ℕ) : ℤ := (f n).num

/-- The power series of (sin x)/x. -/
noncomputable def sinOverX : PowerSeries ℚ := PowerSeries.mk fun k => coeff (k + 1) (sin ℚ)

/-- The power series of 1 - ((sin x)/x)^2. -/
noncomputable def M : PowerSeries ℚ := 1 - sinOverX ^ 2

theorem main : ∀ n : ℕ, 2 ≤ n → ((coeff (2 * n - 2) M).den : ℤ) = |a n| := by
  sorry

end OMA.S_oeis_a117972
