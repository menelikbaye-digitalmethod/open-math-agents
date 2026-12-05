import Mathlib

/-!
# A291561: Diagonal in triangle A291560: a(n) = -A291560(n+1, n) for n>=1.

Source: https://oeis.org/A291561
Credit: @timlantin

Conjecture (Thomas Scheuerle, Jan 27 2025, formula section of A291561):

  a(n) = 4^n*gamma(-1/2 + n)*gamma(3/2 + n)*n/(3*Pi).

## How the entry defines the sequence

The lines of A291561 that bear on the definition, quoted exactly:

  %N Diagonal in triangle A291560: a(n) = -A291560(n+1, n) for n>=1.
  %C The e.g.f. G(x,k) of triangle A291560 satisfies: sin(G(x,k)) = k * sin(x).
  %o (PARI) {A291560(n, r) = (2*n-1)! * polcoeff( polcoeff( asin( k*sin(x + O(x^(2*n)))), 2*n-1,x), 2*r-1, k)}
     (followed by a loop printing -A291560(n+1, n) for n = 1..20)
  %O 1,2

and of A291560:

  %N E.g.f. A(x,k) satisfies: sin(A(x,k)) = k * sin(x).
  %F E.g.f. A(x,k) = Sum_{n>=1, r=1..n} T(n,r) * x^(2*n-1) * k^(2*r-1)/(2*n-1)!, satisfies:
     (1) sin(A(x,k)) = k * sin(x).
     (2) A(x,k) = asin(k * sin(x)).
  %o (PARI) {T(n, r) = (2*n-1)! * polcoeff( polcoeff( asin( k*sin(x + O(x^(2*n)))), 2*n-1,x), 2*r-1, k)}

So T(n,r) = (2n-1)! * [x^(2n-1)] [k^(2r-1)] asin(k*sin(x)), and a(n) = -T(n+1,n). The definition
below is the entry's PARI program, read literally:

* asin(y) = Sum_{i>=0} C(2i,i)/(4^i*(2i+1)) * y^(2i+1) is the Maclaurin series of the arcsine;
  `asinCoeff j` is its coefficient of y^j (zero for even j).
* The coefficients live in ℚ[k] (`Polynomial ℚ`, the variable k is `Polynomial.X`), and the
  series in x is a `PowerSeries (Polynomial ℚ)`; sin(x) is Mathlib's `PowerSeries.sin`.
* The composition asin(k*sin(x)) = Sum_j asinCoeff(j) * (k*sin(x))^j is truncated at j < N
  (`asinSin N`). Since k*sin(x) has x-order 1, the term j only affects coefficients of x^m with
  m >= j, so the coefficient of x^m in `asinSin N` is the coefficient of x^m in asin(k*sin(x))
  for every N > m. `T n r` uses N = 2n and m = 2n-1, which is the precision O(x^(2n)) of the PARI
  program.

`T` reproduces the first rows of the data of A291560 and `a` the data of A291561 (exact
arithmetic).

## Reading of the conjecture

* Range: n >= 1, the offset of the entry (%O 1). (At n = 0 the index n+1, n of the triangle is
  out of range.)
* gamma is the Gamma function, here `Real.Gamma`, at the half-integers n - 1/2 and n + 3/2;
  Pi is `Real.pi`. The value a(n) is a rational number (an integer), cast to ℝ.
-/

namespace OMA.S_oeis_a291561

/-- Coefficient of y^j in the Maclaurin series of asin(y):
C(2i,i)/(4^i (2i+1)) for j = 2i+1, and 0 for even j. -/
def asinCoeff (j : ℕ) : ℚ :=
  if Even j then 0 else (Nat.centralBinom (j / 2) : ℚ) / (4 ^ (j / 2) * j)

/-- asin(k*sin(x)) as a power series in x over ℚ[k], with the arcsine series truncated to its
terms of degree < N. Its coefficient of x^m is that of asin(k*sin(x)) for every m < N. -/
noncomputable def asinSin (N : ℕ) : PowerSeries (Polynomial ℚ) :=
  ∑ j ∈ Finset.range N,
    PowerSeries.C (Polynomial.C (asinCoeff j)) *
      (PowerSeries.C (Polynomial.X : Polynomial ℚ) * PowerSeries.sin (Polynomial ℚ)) ^ j

/-- A291560: T(n,r) = (2n-1)! [x^(2n-1)] [k^(2r-1)] asin(k*sin(x)). -/
noncomputable def T (n r : ℕ) : ℚ :=
  ((2 * n - 1).factorial : ℚ) *
    (PowerSeries.coeff (2 * n - 1) (asinSin (2 * n))).coeff (2 * r - 1)

/-- A291561: a(n) = -A291560(n+1, n). -/
noncomputable def a (n : ℕ) : ℚ := -T (n + 1) n

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((a n : ℚ) : ℝ) =
      4 ^ n * Real.Gamma (-1 / 2 + n) * Real.Gamma (3 / 2 + n) * n / (3 * Real.pi) := by
  sorry

end OMA.S_oeis_a291561
