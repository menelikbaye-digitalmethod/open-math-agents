import Mathlib

/-!
# OEIS A058404: the first column of the Pell-convolution polynomial triangle

A058404: Coefficient triangle of polynomials (falling powers) related to Pell
number convolutions. Companion triangle is A058405.  Offset 0.
Source: https://oeis.org/A058404

Conjecture quoted from the comments of the entry (Wolfdieter Lang):
  "a(k,0)= A057084(k), k >= 0 (conjecture)."
Here the row polynomials are p(k,x) = Sum_{m=0..k} a(k,m)*x^(k-m), so a(k,0) is
the coefficient of x^k in p(k,x). A057084 (https://oeis.org/A057084) is
1, 8, 56, 384, ... with a(n) = 8*(a(n-1) - a(n-2)), a(-1) = 0, a(0) = 1.

Definition. The entry (and A058402, the same polynomials with rising powers)
says: the k-th convolution of P0(n) = A000129(n+1) with itself is
  Pk(n) = (p(k-1,n)*(n+1)*2*P0(n+1) + q(k-1,n)*(n+2)*P0(n)) / (k!*8^k),
with companion polynomials q(k,n) (A058403/A058405), and refers to A058402
for the recursion of the row polynomials. With p(0,n) = 1, q(0,n) = 2
(row 0 of the two triangles) the recursion used below is, for k >= 1,
  p(k,n) = 4*(n+2)*p(k-1,n+1) + 2*(n+2*(k+1))*p(k-1,n) + (n+3)*q(k-1,n+1),
  q(k,n) = 4*(n+1)*p(k-1,n+1) + 2*(n+2*(k+1))*q(k-1,n).
Caution: A058402 prints the last terms as (n+3)*q(k-1,n) and
2*(n+2*(k+1))*q(k-1,n+1), i.e. with the shift of q in the other formula.
As printed, the recursion gives 56, 368, 564 for row 2 instead of the DATA
56, 376, 588; with the shift placed as above it reproduces the DATA. (The
placement of the shift does not change the leading coefficients, so the
statement below does not depend on this choice.)

`pq k` is the pair (p(k,x), q(k,x)) as polynomials over ℤ, `T k m` is the
triangle entry a(k,m) (the coefficient of x^(k-m) in p(k,x), for m <= k).

Checked (compiled Lean): rows 1..3 of the DATA against `pq` itself as
polynomial identities; all complete DATA rows 0..6 of A058404 (28 terms) and
rows 0..6 of the companion A058403 against the integer-valued form of the same
recursion (proved equal to evaluating `pq`), at n = 0..8; and the defining
convolution identity above for k = 1..6, n = 0..7. `A057084` reproduces the
first 12 DATA terms of that entry.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a058404
open Polynomial

/-- The pair (p(k,x), q(k,x)) of row polynomials. -/
noncomputable def pq : ℕ → ℤ[X] × ℤ[X]
  | 0 => (1, 2)
  | k + 1 =>
    (C 4 * ((X + C 2) * (pq k).1.comp (X + C 1))
        + C 2 * ((X + C (2 * ((k : ℤ) + 2))) * (pq k).1)
        + (X + C 3) * (pq k).2.comp (X + C 1),
     C 4 * ((X + C 1) * (pq k).1.comp (X + C 1))
        + C 2 * ((X + C (2 * ((k : ℤ) + 2))) * (pq k).2))

/-- A058404: T(k,m) is the coefficient of x^(k-m) in p(k,x). -/
noncomputable def T (k m : ℕ) : ℤ := (pq k).1.coeff (k - m)

/-- A057084: a(0) = 1, a(1) = 8, a(n) = 8*a(n-1) - 8*a(n-2). -/
def A057084 : ℕ → ℤ
  | 0 => 1
  | 1 => 8
  | n + 2 => 8 * A057084 (n + 1) - 8 * A057084 n

theorem main : ∀ k : ℕ, T k 0 = A057084 k := by
  sorry

end OMA.S_oeis_a058404
