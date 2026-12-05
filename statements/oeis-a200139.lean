import Mathlib

/-!
# A200139: Triangle T(n,k), read by rows, given by (1,1,0,0,0,0,0,0,0,...) DELTA (1,0,0,0,0,0,0,0,0,...) where DELTA is the operator defined in A084938.

Source: https://oeis.org/A200139
Credit: @xor2k

Tom Copeland (Oct 11 2014), in the comment section of A200139:
  Apparently, rows of this array are unsigned diagonals of A028297.
Tom Copeland (Nov 14 2016), next comment (the catalogue row):
  Unsigned A118800, so my conjecture above is true.

What is stated: the conjecture of Oct 11 2014 that the row of Nov 14 2016 refers to
(my conjecture above). The same sentence appears in A028297 (Apparently, unsigned diagonals
of this array are rows of A200139).

Left out: the remark Unsigned A118800 of the row. A118800 is named by the matrix equations
C*T*C = T^-1 and T*C*T = C^-1 with C the Pascal triangle, which do not determine a triangle
(the entry itself lists a one-parameter family of solutions), so it has no faithful definition
by its name; the remark is the reason Copeland gives, not the conjecture.

Conventions and reading choices (review flags):
* DELTA is defined exactly as in the formula section of A084938: q(k) = x*r_k + y*s_k,
  P(0,k) = 1, P(n,-1) = 0 for n ≥ 1, P(n,k) = P(n,k-1) + q(k)*P(n-1,k+1) for n ≥ 1, k ≥ 0, and
  T(n,k) is the coefficient of x^(n-k)*y^k in P(n,0). Here x is the variable 0 and y the
  variable 1 of MvPolynomial (Fin 2) ℤ; the case k = 0 of the recursion is written out with
  P(n,-1) = 0.
* A200139 is DELTA of r = (1,1,0,0,...) and s = (1,0,0,...), offset 0, 0 ≤ k ≤ n.
* A028297 is the irregular triangle of the coefficients of the Chebyshev polynomial of the
  first kind T_n (cos(n*t) = T_n(cos t)) in descending powers, zeros omitted: row n has the
  entries A(n,j) = coefficient of x^(n-2j) in T_n, 0 ≤ j ≤ n/2 (rounded down). T_n is the
  Mathlib polynomial Polynomial.Chebyshev.T ℤ n (defined by T_0 = 1, T_1 = X,
  T_(n+2) = 2*X*T_(n+1) - T_n; this is the recurrence of the formula section of A028297).
* Reading choice: the n-th diagonal of A028297 is the sequence A(n,0), A(n+1,1), A(n+2,2), ...,
  going down one row and right one column each step; it stops at A(2n,n), the last entry of
  row 2n, and so has n+1 entries, as many as row n of A200139. Unsigned means absolute values.
  The statement is: T(n,k) = |A(n+k,k)| for all 0 ≤ k ≤ n.

Numerical check: a Python copy of these definitions gives
  T: 1, 1, 1, 2, 3, 1, 4, 8, 5, 1, 8, 20, 18, 7, 1, 16, 48, 56, 32, 9, 1, ...
  (compared with DATA of A200139: identical for all 66 terms),
  A: 1, 1, 2, -1, 4, -3, 8, -8, 1, 16, -20, 5, 32, -48, 18, -1, 64, -112, 56, -7, ...
  (compared with DATA of A028297: identical for all 53 terms),
and the claim holds for all 0 ≤ k ≤ n < 40.
-/

namespace OMA.S_oeis_a200139

/-- q(k) = x*r_k + y*s_k. -/
noncomputable def q (r s : ℕ → ℤ) (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.C (r k) * MvPolynomial.X 0 + MvPolynomial.C (s k) * MvPolynomial.X 1

/-- The polynomials P(n,k) of the DELTA operator (A084938). -/
noncomputable def P (r s : ℕ → ℤ) : ℕ → ℕ → MvPolynomial (Fin 2) ℤ
  | 0, _ => 1
  | n + 1, 0 => q r s 0 * P r s n 1
  | n + 1, k + 1 => P r s (n + 1) k + q r s (k + 1) * P r s n (k + 2)

/-- The triangle r DELTA s: coefficient of x^(n-k)*y^k in P(n,0). -/
noncomputable def DELTA (r s : ℕ → ℤ) (n k : ℕ) : ℤ :=
  MvPolynomial.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k) (P r s n 0)

/-- A200139: (1,1,0,0,...) DELTA (1,0,0,...). -/
noncomputable def T (n k : ℕ) : ℤ :=
  DELTA (fun i => if i ≤ 1 then 1 else 0) (fun i => if i = 0 then 1 else 0) n k

/-- A028297: coefficient of x^(n-2j) in the Chebyshev polynomial T_n. -/
noncomputable def A028297 (n j : ℕ) : ℤ :=
  (Polynomial.Chebyshev.T ℤ (n : ℤ)).coeff (n - 2 * j)

/-- Copeland's conjecture: rows of A200139 are unsigned diagonals of A028297. -/
theorem main : ∀ n k : ℕ, k ≤ n → T n k = |A028297 (n + k) k| := by
  sorry

end OMA.S_oeis_a200139
