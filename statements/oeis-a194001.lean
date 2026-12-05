import Mathlib

/-!
# A194001: Mirror of the triangle A194000.

Source: https://oeis.org/A194001
Credit: @xor2k

Comment section of A194001 (the entry's author, Clark Kimberling):
  Here, we extend of the conjecture begun at A194000. Suppose n is an odd positive integer and
  r(n+1,x) is the polynomial matched to row n+1 of A194001 as in the Mathematica program, where
  the first row is counted as row 0.
  Conjecture: r(n+1,x) is the product of the following two polynomials whose coefficients are
  Fibonacci numbers:
  linear factor: F(n+2)+x*F(n+3)
  other: F(2)+F(4)*x^2+F(6)*x^4+...+F(n+1)*x^(n-1).
  Example, for n=5:
  r(6,x)=168*x^5+104*x^4+63*x^3+39^x^2+21*x+13 factors as
  13+21x times 1+3x^2+8x^4.

REVIEW FLAG: the triangle is defined in the entry ONLY by its Mathematica program (the name says
`Mirror of the triangle A194000`, and A194000 is in turn defined by the same program; the word
definition, self-fission of the polynomials p(n,x), points to yet another entry). The definitions
below transcribe that program:
  p[n_, x_] := Sum[Fibonacci[k + 1]*x^(n - k), {k, 0, n}];  q = p;
  p1[n_, k_] := Coefficient[p[n, x], x^k];
  d[n_, x_] := Sum[p1[n, k]*q[n - 1 - k, x], {k, 0, n - 1}]
  h[n_] := CoefficientList[d[n, x], {x}]
  Flatten[Table[h[n], {n, -1, z}]]  (* A194001 *)

Conventions and reading choices:
* F = A000045 = `Nat.fib` (F(0) = 0, F(1) = 1).
* `p1 n k` is the coefficient of x^k in p(n,x) = Sum_{k=0..n} F(k+1) x^(n-k), that is F(n-k+1)
  for k ≤ n and 0 for k > n (unfolded by hand so that the definitions are computable).
* `h m t` is the coefficient of x^t in d(m,x) = Sum_{k=0..m-1} p1(m,k) p(m-1-k,x), that is
  Sum_{k=0..m-1} p1(m,k) p1(m-1-k,t). The list h[m] has the m entries t = 0..m-1; h[0] is empty.
* Row numbering: the rows of the program are h[1], h[2], ... (h[-1] and h[0] are empty). The
  entry's sentence `row n+1 ... where the first row is counted as row 0` is read through its
  worked example: for n = 5 the polynomial r(6,x) has the six coefficients 168, 104, 63, 39, 21, 13,
  which is h[6], the row of length 6 (the sixth nonempty row, index 5 if the triangle of the DATA is
  numbered from 0, index 6 if the empty h[0] is counted as row 0). So r(n+1,x) belongs to h[n+1],
  the row of length n+1.
* Coefficient order: by the same example the entries of the row are the coefficients in DESCENDING
  powers, r(m,x) = Sum_{t=0..m-1} h[m][t] x^(m-1-t) (168 = h[6][0] is the coefficient of x^5). This
  is the reversal of the program's d(m,x), i.e. d(m,x) is the polynomial of the mirror triangle
  A194000 in that sense; with the opposite order the example and the conjecture would be false.
  In the example `39^x^2` is read as the typo for 39*x^2.
* The second factor F(2)+F(4)x^2+...+F(n+1)x^(n-1) is Sum_{i=0..(n-1)/2} F(2i+2) x^(2i).
* The identity is stated in Polynomial ℤ for every odd natural n (odd positive integer).
* `a` is the flattened triangle with offset 0: a(i) = h[n+1][k] for i = n(n+1)/2 + k, 0 ≤ k ≤ n.

Numerical check: a Python copy of the definitions gives
1, 3, 2, 9, 5, 3, 24, 15, 8, 5, 64, 39, 24, 13, 8, 168, 104, 63, 39, 21, 13, ...; compared with
DATA of A194001: identical for all 56 terms; the reversed rows are identical with all 57 DATA terms
of A194000. The factorization was checked exactly for all odd n < 80.
-/

namespace OMA.S_oeis_a194001

/-- Coefficient of x^k in p(n,x) = Sum_{k=0..n} F(k+1) x^(n-k). -/
def p1 (n k : ℕ) : ℕ := if k ≤ n then Nat.fib (n - k + 1) else 0

/-- Coefficient of x^t in d(m,x) = Sum_{k=0..m-1} p1(m,k) p(m-1-k,x): entry t of the row h[m]. -/
def h (m t : ℕ) : ℕ := ∑ k ∈ Finset.range m, p1 m k * p1 (m - 1 - k) t

/-- A194001 (offset 0), the triangle read by rows: row n (n ≥ 0) is h[n+1][0..n]. -/
def a (i : ℕ) : ℕ :=
  let n := (Nat.sqrt (8 * i + 1) - 1) / 2
  h (n + 1) (i - n * (n + 1) / 2)

/-- The polynomial matched to the row h[m]: entries are the coefficients in descending powers. -/
noncomputable def r (m : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range m, Polynomial.C (h m t : ℤ) * Polynomial.X ^ (m - 1 - t)

/-- Kimberling's conjecture: for odd n, r(n+1,x) = (F(n+2) + x F(n+3)) (F(2) + F(4) x^2 + ... +
F(n+1) x^(n-1)). -/
theorem main : ∀ n : ℕ, Odd n →
    r (n + 1) = (Polynomial.C (Nat.fib (n + 2) : ℤ) + Polynomial.X * Polynomial.C (Nat.fib (n + 3) : ℤ)) *
      ∑ i ∈ Finset.range ((n + 1) / 2), Polynomial.C (Nat.fib (2 * i + 2) : ℤ) * Polynomial.X ^ (2 * i) := by
  sorry

end OMA.S_oeis_a194001
