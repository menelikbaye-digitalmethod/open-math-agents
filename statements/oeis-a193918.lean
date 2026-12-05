import Mathlib

/-!
# A193918: Kimberling's Fibonacci factorization of the row polynomials of the mirror of A193917

Source: https://oeis.org/A193918
Credit: @kristianstoyl

A193918 (Clark Kimberling, Aug 09 2011), offset 0: "Mirror of the triangle A193917." (A193917 is the self-fusion
of the polynomials p(n,x) = sum{F(k+1)*x^(n-k) : 0<=k<=n}, F = A000045.) First rows: 1; 1, 1; 3, 2, 1;
9, 6, 3, 2; 24, 15, 9, 5, 3; 64, 40, 24, 15, 8, 5.

Comment section of the entry:
  Here, we extend of the conjecture begun at A193917. Suppose n is an even positive integer and r(n+1,x) is the
  polynomial matched to row n+1 of A193918 as in the Mathematica program, where the first row is counted as
  row 0.
  Conjecture: r(n+1,x) is the product of the following two polynomials whose coefficients are Fibonacci numbers:
    linear factor: F(n+1)+x*F(n+2)
    other factor: F(n+2)+F(n)*x^2+F(n-2)*x^4+...+F(2)*x^n.
  Example, for n=4:
    r(5,x)=64*x^5+40*x^4+24*x^3+15^x^2+8*x+5 factors as
    8x+5 times 8x^4+3x^2+1.

The triangle is defined in the entry by its Mathematica program, which the definitions below transcribe:
  p[n_, x_] := Sum[Fibonacci[k + 1]*x^(n - k), {k, 0, n}];  q = p;
  t[n_, k_] := Coefficient[p[n, x], x^k];
  w[n_, x_] := Sum[t[n, k]*q[n + 1 - k, x], {k, 0, n}]; w[-1, x_] := 1
  g[n_] := CoefficientList[w[n, x], {x}]
  Flatten[Table[g[n], {n, -1, z}]]  (* A193918 *)

Conventions and reading choices:
- `F = Nat.fib` (F(0) = 0, F(1) = 1).
- `p1 n k` is `t[n,k]`, the coefficient of x^k in p(n,x): `F(n-k+1)` for `k ≤ n` and `0` for `k > n`.
- `g m t` is the coefficient of x^t in `w[m,x]`, i.e. entry `t` of the list `g[m]` (which has the `m + 2`
  entries `t = 0..m+1`).
- Rows: the rows of A193918 are `g[-1] = {1}`, `g[0]`, `g[1]`, ...; counting the first row as row 0, row `m ≥ 1`
  is `g[m-1]` and has `m + 1` entries. So row `n+1` is `g[n]`; e.g. row 5 is `g[4]` = 64, 40, 24, 15, 8, 5.
- Coefficient order of r: by the worked example (`r(5,x) = 64*x^5 + 40*x^4 + ... + 5` for the row 64, 40, 24,
  15, 8, 5) the entries of a row are the coefficients in DESCENDING powers:
  `r(m,x) = Sum_{t=0..m} g[m-1][t] * x^(m-t)`.
- The "other factor": the entry prints it as `F(n+2)+F(n)*x^2+...+F(2)*x^n`, but its own example gives, for
  `n = 4`, the factor `8x^4+3x^2+1 = F(2) + F(4)*x^2 + F(6)*x^4`, with the Fibonacci numbers attached to the
  powers of x in the opposite order. The example is followed (with the printed order the product for `n = 4`
  would be `(5+8x)(8+3x^2+x^4)`, which is not `r(5,x)`), so the factor is `Sum_{i=0..n/2} F(2i+2) * x^(2i)`;
  this is also the shape of the factor in the sister entry A194001 (`F(2)+F(4)*x^2+...`). In the example
  `15^x^2` is read as the typo for `15*x^2`.
- The identity is stated in `Polynomial ℤ` for every even positive `n`.

Data check: rows 1..10 computed from `g` (`g 0`, ..., `g 9`), preceded by the row `1`, reproduce the 60 DATA
terms of A193918 (the last row partially), and the example `r(5,x)` row 64, 40, 24, 15, 8, 5 is `g 4`.
-/

namespace OMA.S_oeis_a193918

open Polynomial

/-- `t[n,k]` of the program: the coefficient of x^k in p(n,x) = Sum_{k=0..n} F(k+1) x^(n-k). -/
def p1 (n k : ℕ) : ℕ := if k ≤ n then Nat.fib (n - k + 1) else 0

/-- Coefficient of x^t in w(m,x) = Sum_{k=0..m} t[m,k] p(m+1-k,x): entry t of the list g[m]. -/
def g (m t : ℕ) : ℕ := ∑ k ∈ Finset.range (m + 1), p1 m k * p1 (m + 1 - k) t

/-- The polynomial matched to row `m ≥ 1` of A193918 (rows counted from 0), which is the list g[m-1]:
its entries are the coefficients in descending powers. -/
noncomputable def r (m : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (m + 1), C (g (m - 1) t : ℤ) * X ^ (m - t)

/-- Kimberling's conjecture: for even positive n,
r(n+1,x) = (F(n+1) + x F(n+2)) (F(2) + F(4) x^2 + ... + F(n+2) x^n). -/
theorem main : ∀ n : ℕ, Even n → 0 < n →
    r (n + 1) = (C (Nat.fib (n + 1) : ℤ) + X * C (Nat.fib (n + 2) : ℤ)) *
      ∑ i ∈ Finset.range (n / 2 + 1), C (Nat.fib (2 * i + 2) : ℤ) * X ^ (2 * i) := by
  sorry

end OMA.S_oeis_a193918
