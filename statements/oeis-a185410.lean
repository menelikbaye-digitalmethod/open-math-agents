import Mathlib

/-!
# A185410: A decomposition of the double factorials A001147.

Source: https://oeis.org/A185410
Credit: @timlantin

Conjecture (Peter Bala, Jul 24 2012, in the formula section of A185410; R(n,x) is the n-th row
polynomial of the triangle):

  The sequence of rational functions x*R(n,x)/(1-x)^(n+1) conjecturally occurs in the first
  column of (I - x*A112857)^(-1).

## Which line of the entry defines the triangle

The lines of the OEIS entry A185410 that bear on the definition, quoted exactly:

  %N A decomposition of the double factorials A001147.
  %F G.f.: 1/(1-x/(1-2xy/(1-3x/(1-4xy/(1-5x/(1-6xy/(1-7x/(1-8xy/(1- .... (continued fraction).
  %F From _Peter Bala_, Jul 24 2012: (Start)
  %F T(n,k) = sum {j=0..k}(-1)^(k-j)/4^j*C(n+1/2,k-j)*C(2*j,j)*(2*j+1)^n.
  %F Recurrence equation: T(n+1,k) = (2*k+1)*T(n,k) + 2*(n-k+1)*T(n,k-1).
  %t T[0, 0] := 1;  T[n_, -1] := 0;  T[n_, n_] := 0; T[n_, k_] := T[n, k] =
     (n - k)*T[n - 1, k - 1] + (2*k + 1)*T[n - 1, k]; Join[{1}, Table[If[k < 0, 0,
     If[k >= n, 0, 2^k*T[n, k]]], {n, 1, 5}, {k, 0, n}] // Flatten] (* G. C. Greubel, Jun 30 2017 *)
  %O 0,5

The name (%N) defines nothing. The author's continued fraction is the first formula; it is not
used here. The triangle is defined below by the recurrence, for these reasons:
* the recurrence is stated in the entry as a fact, with no conjecture label (the only statement
  of Bala's block labelled conjectural is the one formalized here), and it stands in the same
  block as the conjecture, so it is the description of the triangle its author had at hand;
* the entry's only program (%t) generates the data by this recurrence: with U(n,k) = 2^k*T[n,k]
  the Mathematica rule T[n,k] = (n-k)*T[n-1,k-1] + (2k+1)*T[n-1,k] reads
  U(n,k) = (2k+1)*U(n-1,k) + 2*(n-k)*U(n-1,k-1), which is Bala's recurrence with n+1 for n;
* it is the recurrence of the 1/k-Eulerian polynomials for k = 2 of Savage and Viswanathan
  (Elec. J. Combin. 19(1) (2012), #P9), which the entry identifies with this triangle.
Initial conditions: T(0,0) = 1 and T(n,k) = 0 outside 0 <= k <= n (the recurrence itself gives
T(n,n) = 0 for n >= 1). The definition `T` below reproduces the 55 terms of %S/%T/%U (rows 0..9).

## A112857

  %N Triangle T(n,k) read by rows: number of Green's R-classes in the semigroup of
     order-preserving partial transformations (of an n-element chain) consisting of elements of
     height k (height(alpha) = |Im(alpha)|).
  %C Riordan array (1/(1 - x), x/(1 - 2*x)). - Philippe Deléham, Jan 17 2014
  %F T(n,k) = 2*T(n-1,k) + T(n-1,k-1) for n >= 2 and 1 <= k <= n-1 with T(n,0) = 1 = T(n,n)
     for n >= 0.
  %p A112857 := proc(n,k) if k=0 or k=n then 1; elif k <0 or k>n then 0; else
     2*procname(n-1,k)+procname(n-1,k-1) ; end if; end proc: # R. J. Mathar, Jun 20 2011

`A` below is this recurrence (the entry's formula and its Maple program), with rows and columns
indexed from 0 as in the entry (%O 0), and A(n,k) = 0 for k > n. Written as
A(n,0) = 1, A(0,k+1) = 0, A(n+1,k+1) = 2*A(n,k+1) + A(n,k), it gives A(n,n) = 1 and agrees with
the entry's recurrence in the range 1 <= k <= n-1. It reproduces the 66 terms of the data
(rows 0..10). It is the Riordan array (1/(1-x), x/(1-2x)): column k is column k-1 times x/(1-2x).

## Reading of the conjecture

* A112857 is an infinite lower triangular matrix with 1 on the diagonal, so I - x*A112857 is
  lower triangular with diagonal entries 1 - x, and it is invertible over the formal power series
  in x (equivalently over the rational functions in x). The inverse of an infinite lower
  triangular matrix is computed on its finite top left blocks: for every N the N x N top left
  block of the inverse is the inverse of the N x N top left block. The statement is therefore
  made for every N and every row n < N, with Mathlib's matrix inverse over ℚ⟦X⟧; it does not
  depend on N.
* The first column is column 0, and the n-th term of the sequence sits in row n (rows from 0).
* The rational function x*R(n,x)/(1-x)^(n+1) is read as a formal power series in x: (1-x)^(n+1)
  has constant coefficient 1, so its inverse in ℚ⟦X⟧ is the expansion of 1/(1-x)^(n+1). Two
  rational functions regular at 0 are equal exactly when their expansions are.
* Range of n. The conjecture FAILS at n = 0: R(0,x) = 1 gives x/(1-x), while the (0,0) entry of
  the inverse is 1/(1-x). It is stated for n >= 1, which is the reading under which it is true
  (Bala's own formula for R(n,x) in the same block is a sum over k = 1..n, also meaningful only
  for n >= 1). Checked in exact arithmetic for n = 1, ..., 12 to 40 coefficients in x.
-/

namespace OMA.S_oeis_a185410

/-- A185410, by the recurrence T(n+1,k) = (2k+1) T(n,k) + 2 (n-k+1) T(n,k-1), with T(0,0) = 1 and
T(n,k) = 0 outside 0 ≤ k ≤ n. -/
def T : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => T n 0
  | n + 1, k + 1 => (2 * ((k : ℤ) + 1) + 1) * T n (k + 1) + 2 * ((n : ℤ) - k) * T n k

/-- The row polynomial R(n,x) = ∑_{k=0}^{n} T(n,k) x^k. -/
noncomputable def R (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (T n k : ℚ) * Polynomial.X ^ k

/-- A112857, the Riordan array (1/(1-x), x/(1-2x)), by its recurrence
A(n,k) = 2 A(n-1,k) + A(n-1,k-1) with A(n,0) = 1 (and A(n,k) = 0 for k > n). -/
def A : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => 2 * A n (k + 1) + A n k

theorem main :
    ∀ N n : ℕ, 1 ≤ n → ∀ hn : n < N,
      (PowerSeries.X : PowerSeries ℚ) * (R n : PowerSeries ℚ)
          * (((1 : PowerSeries ℚ) - PowerSeries.X) ^ (n + 1))⁻¹
        = (((1 : Matrix (Fin N) (Fin N) (PowerSeries ℚ))
              - (PowerSeries.X : PowerSeries ℚ) •
                  Matrix.of (fun i j : Fin N => PowerSeries.C (A i j : ℚ)))⁻¹)
            ⟨n, hn⟩ ⟨0, by omega⟩ := by
  sorry

end OMA.S_oeis_a185410
