import Mathlib

/-!
# A322204: G.f. exp( Sum_{n>=1} A322203(n)*x^n/n ); conjectured Euler transform of A003239

Source: https://oeis.org/A322204
Credit: @xor2k

Georg Fischer (Dec 10 2020), in the comment section of A322204:
  Conjecture: Euler transform of A003239.
This single sentence is the whole conjecture of the row; `main` states exactly it.

Entry A322204 (offset 0), NAME: G.f.: exp( Sum_{n>=1} A322203(n)*x^n/n ), where A322203(n) is the
coefficient of x^n*y^n/n in Sum_{n>=1} -log(1 - (x^n + y^n)).
Entry A003239 (offset 0), NAME: Number of rooted planar trees with n non-root nodes: circularly
cycling the subtrees at the root gives equivalent trees. FORMULA of that entry:
a(n) = Sum_{d|n} (phi(n/d)*binomial(2*d, d))/(2*n) for n > 0.

Conventions and reading choices (review flags):
* A322203 (`c`, offset 1). -log(1 - u) is the series Sum_{j>=1} u^j/j, so the coefficient of
  x^n*y^n in Sum_{m>=1} -log(1 - (x^m + y^m)) is the sum over m >= 1 and j >= 1 of 1/j times the
  coefficient of x^n*y^n in the polynomial (x^m + y^m)^j. That polynomial is homogeneous of degree
  m*j in x and y together and only has exponents that are multiples of m, so only m <= n and
  j <= 2*n can contribute; `c` is the finite sum over 1 <= m <= n, 1 <= j <= 2*n, times n
  (coefficient of x^n*y^n/n). The polynomials are `MvPolynomial (Fin 2) ℚ`, x = X 0, y = X 1.
  REVIEW FLAG: the truncation of the two infinite sums and the unfolding of -log are done by hand.
* A322204 (`a`, offset 0) is the coefficient sequence of the formal power series over ℚ obtained by
  substituting L = Sum_{k>=1} A322203(k) x^k/k into the exponential series (`PowerSeries.exp`,
  `PowerSeries.subst`); the constant coefficient of L is 0 (in Lean c 0 / 0 = 0). `a` is rational
  valued; its values are the integers of the DATA.
* A003239. REVIEW FLAG: the NAME of A003239 is combinatorial (rooted planar trees up to rotation
  at the root, equivalently necklaces with n white and n black beads). It is NOT formalized as a
  count; `A003239` is defined by the formula of the entry quoted above (the Burnside count),
  as a rational number, with A003239(0) = 1. The value at 0 does not enter the Euler transform.
* Euler transform. b is the Euler transform of (s(k))_{k>=1} iff
  Sum_{n>=0} b(n) x^n = Product_{k>=1} (1 - x^k)^(-s(k)). REVIEW FLAG: it is stated here in the
  usual equivalent recurrence form (logarithmic derivative of the product): b(0) = 1 and
  n*b(n) = Sum_{k=1..n} (Sum_{d|k} d*s(d)) * b(n-k) for n >= 1. `eulerTransform s` is the unique
  sequence with this recurrence (rational valued).
* `main`: a(n) = (Euler transform of A003239)(n) for every n >= 0.

Numerical check: a Python copy of these definitions (exact rationals, the coefficient of
(x^m + y^m)^j by expansion) gives
A322203: 1, 5, 13, 45, 131, 497, 1723, 6525, 24349, 92655, 352727, 1353177, ... (compared with
DATA: identical for all 32 terms);
A322204: 1, 1, 3, 7, 20, 54, 168, 518, 1702, 5672, 19413, 67329, 236994, 842362, 3022320,
10924142, 39749219, 145457241, 534996370, 1976582432, ... (compared with DATA: identical for all
36 terms);
A003239: 1, 1, 2, 4, 10, 26, 80, 246, 810, 2704, 9252, 32066, ... (compared with DATA: identical
for all 30 terms);
the Euler transform of A003239 agrees with A322204 for n = 0..35.
-/

namespace OMA.S_oeis_a322204

/-- A322203(n): the coefficient of x^n*y^n/n in Sum_{m>=1} -log(1 - (x^m + y^m)), with
-log(1 - u) = Sum_{j>=1} u^j/j; only m <= n and j <= 2*n contribute. -/
noncomputable def c (n : ℕ) : ℚ :=
  n * ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 (2 * n),
    (1 / (j : ℚ)) * MvPolynomial.coeff (Finsupp.single 0 n + Finsupp.single 1 n)
      ((MvPolynomial.X 0 ^ m + MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) ℚ) ^ j)

/-- A322204 (offset 0): the coefficients of exp( Sum_{k>=1} A322203(k)*x^k/k ). -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((PowerSeries.exp ℚ).subst (PowerSeries.mk fun k => c k / k))

/-- A003239 (offset 0) by the formula of its entry:
a(n) = Sum_{d|n} phi(n/d)*binomial(2*d, d)/(2*n) for n > 0, a(0) = 1. -/
def A003239 (n : ℕ) : ℚ :=
  if n = 0 then 1
  else (∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * (Nat.choose (2 * d) d : ℚ)) / (2 * n)

/-- The Euler transform b of a sequence (s(k))_{k>=1}, in recurrence form: b(0) = 1 and
(n+1)*b(n+1) = Sum_{k=0..n} (Sum_{d | k+1} d*s(d)) * b(n-k). -/
def eulerTransform (s : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (∑ k : Fin (n + 1),
      (∑ d ∈ (k.val + 1).divisors, (d : ℚ) * s d) * eulerTransform s (n - k.val)) / (n + 1)
termination_by n => n
decreasing_by omega

/-- Fischer's conjecture: A322204 is the Euler transform of A003239. -/
theorem main : ∀ n : ℕ, a n = eulerTransform A003239 n := by
  sorry

end OMA.S_oeis_a322204
