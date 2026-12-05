import Mathlib

/-!
# A322202: G.f.: exp( Sum_{n>=1} A322201(n)*x^n/n ), where A322201(n) is the coefficient of x^n*y^n/(2*n) in Sum_{n>=1} -log(1 - (x^n + y^n)).

Source: https://oeis.org/A322202
Credit: @kristianstoyl

The conjecture stated here, from the COMMENTS section of the entry (Vaclav Kotesovec, Dec 12 2020):

  Conjecture: Euler transform of A123611.

This single sentence is the whole conjecture of the entry; `main` states exactly it. The
formalisation follows the one of the companion entry A322204 (Euler transform of A003239), whose
statement is already merged in this repository; here the weights are doubled
(A322201 = 2*A322203 and A123611(n) = 2*A003239(n) for n > 0).

Conventions and reading choices.
* A322201 (`c`, offset 0 with c(0) = 0). -log(1 - u) is the series Sum_{j>=1} u^j/j, so the
  coefficient of x^n*y^n in Sum_{m>=1} -log(1 - (x^m + y^m)) is the sum over m >= 1 and j >= 1 of
  1/j times the coefficient of x^n*y^n in the polynomial (x^m + y^m)^j. That polynomial is
  homogeneous of degree m*j and only has exponents that are multiples of m, so only m <= n and
  j <= 2*n can contribute; `c n` is the finite sum over 1 <= m <= n, 1 <= j <= 2*n, times 2*n
  (coefficient of x^n*y^n/(2*n)). The polynomials are `MvPolynomial (Fin 2) ℚ`, x = X 0, y = X 1.
  The truncation of the two infinite sums and the unfolding of -log are done by hand.
* A322202 (`a`, offset 0) is the coefficient sequence of the formal power series over ℚ obtained
  by substituting L = Sum_{k>=1} A322201(k)*x^k/k into the exponential series (`PowerSeries.exp`,
  `PowerSeries.subst`); the constant coefficient of L is 0 (in Lean c 0 / 0 = 0). `a` is rational
  valued; its values are the integers of the DATA.
* A123611 (offset 0). The NAME of A123611 is "Row sums of triangle A123610". It is defined here by
  the (non-conjectural) formula of its entry, due to Andrew Howroyd:
  a(n) = (1/n) * Sum_{d | n} phi(n/d) * binomial(2*d, d) for n > 0, with a(0) = 1,
  as a rational number. The value at 0 does not enter the Euler transform.
* Euler transform. b is the Euler transform of (s(k))_{k>=1} iff
  Sum_{n>=0} b(n) x^n = Product_{k>=1} (1 - x^k)^(-s(k)). It is stated here in the usual
  equivalent recurrence form (logarithmic derivative of the product): b(0) = 1 and
  n*b(n) = Sum_{k=1..n} (Sum_{d|k} d*s(d)) * b(n-k) for n >= 1. `eulerTransform s` is the unique
  sequence with this recurrence (rational valued).
* `main`: a(n) = (Euler transform of A123611)(n) for every n >= 0.

Numerical check: a Python copy of these definitions (exact rationals, the coefficient of
(x^m + y^m)^j by literal expansion, exp of the series by composition) gives
A322201: 0, 2, 10, 26, 90, 262, 994, 3446, 13050, 48698, 185310, 705454, ... (identical to the
DATA of A322201 for all 32 terms);
A322202: 1, 2, 7, 20, 63, 190, 613, 1976, 6604, 22368, 77270, 270208, 956780, 3419212, ...
(identical to the DATA of A322202 for all 36 terms);
A123611: 1, 2, 4, 8, 20, 52, 160, 492, 1620, 5408, 18504, 64132, ... (identical to the DATA of
A123611 for all 26 terms);
and the Euler transform of A123611 agrees with A322202 for n = 0..35.
-/

namespace OMA.S_oeis_a322202

/-- A322201(n): the coefficient of x^n*y^n/(2*n) in Sum_{m>=1} -log(1 - (x^m + y^m)), with
-log(1 - u) = Sum_{j>=1} u^j/j; only m <= n and j <= 2*n contribute. -/
noncomputable def c (n : ℕ) : ℚ :=
  (2 * (n : ℚ)) * ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (2 * n),
    (1 / (j : ℚ)) * MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 n)
      ((MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) ℚ) ^ j)

/-- A322202 (offset 0): the coefficients of exp( Sum_{k>=1} A322201(k)*x^k/k ). -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((PowerSeries.exp ℚ).subst (PowerSeries.mk fun k => c k / k))

/-- A123611 (offset 0) by the formula of its entry:
a(n) = (1/n) * Sum_{d|n} phi(n/d)*binomial(2*d, d) for n > 0, a(0) = 1. -/
def A123611 (n : ℕ) : ℚ :=
  if n = 0 then 1
  else (∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (Nat.choose (2 * d) d : ℚ)) / n

/-- The Euler transform b of a sequence (s(k))_{k>=1}, in recurrence form: b(0) = 1 and
(n+1)*b(n+1) = Sum_{k=0..n} (Sum_{d | k+1} d*s(d)) * b(n-k). -/
def eulerTransform (s : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1),
      (∑ d ∈ (k.val + 1).divisors, (d : ℚ) * s d) * eulerTransform s (n - k.val)) / (n + 1)
termination_by n => n
decreasing_by omega

/-- Kotesovec's conjecture: A322202 is the Euler transform of A123611. -/
theorem main : ∀ n : ℕ, a n = eulerTransform A123611 n := by
  sorry

end OMA.S_oeis_a322202
