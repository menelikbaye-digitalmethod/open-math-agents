import Mathlib

/-!
# A092119: Euler transform of A001511.

Source: https://oeis.org/A092119
Credit: @xor2k

Gary W. Adamson (Feb 13 2010), in the comment section of A092119:
  Let M = triangle A173238 as an infinite lower triangular matrix. Then A092119 =
  lim_{n->infinity} M^n. Let P(x) = polcoeff A000041 = (1 + x + 2x^2 + 3x^3 + ...), and
  A(x) = polcoeff A092119. Then P(x) = A(x) / A(x^2), an example of a conjectured infinite set
  of operations (cf. A173238).
`main` states both linked claims of this comment as one conjunction: the limit of the powers of
M, and P(x) = A(x)/A(x^2). The closing remark (an example of a conjectured infinite set of
operations, cf. A173238) refers to the general conjectures of A173238 for all shifts k; it is
not part of this row and is not stated (only the case of this row, shift 2, is stated).

Entries used (NAME, offset):
* A092119 (offset 0): Euler transform of A001511.
* A001511 (offset 1): The ruler function: exponent of the highest power of 2 dividing 2n.
  Equivalently, the 2-adic valuation of 2n.
* A000041 (offset 0): a(n) is the number of partitions of n (the partition numbers).
* A173238 (offset 0, read by rows): Triangle by columns, A000041 in every column shifted down
  twice for columns > 0. FORMULA of that entry: T(n,k) = A000041(n-2*k) for k=0..floor(n/2).

Conventions and reading choices (review flags):
* `p n` is the number of partitions of n, `Fintype.card (Nat.Partition n)`.
* `ruler n` is padicValNat 2 (2*n), the 2-adic valuation of 2n (used for n >= 1 only).
* Euler transform. b is the Euler transform of (s(k))_{k>=1} iff
  Sum_{n>=0} b(n) x^n = Product_{k>=1} (1 - x^k)^(-s(k)). `eulerTransform s n` is the
  coefficient of x^n in the finite product over 1 <= k <= n, computed in the formal power series
  ring over ℚ (with the inverse of 1 - x^k there). REVIEW FLAG: the factors with k > n are
  congruent to 1 modulo x^(n+1), so they do not change the coefficient of x^n; the truncation of
  the infinite product at k = n is done by hand.
* `a = eulerTransform ruler` is A092119 (rational valued; its values are the integers of DATA).
* The matrix M. As an infinite lower triangular matrix, M(n,k) = A000041(n-2k) if 2k <= n and
  0 otherwise (this places row n of the triangle A173238 in row n of the matrix, columns
  0..floor(n/2)). Since M is lower triangular, the entries of M^m in rows and columns < d only
  involve the leading d x d block: (M^m)(i,j) = (T_d^m)(i,j) with T_d the d x d truncation.
  REVIEW FLAG: lim_{n->infinity} M^n is read as the entrywise limit of the powers M^m as
  m -> infinity, stated for every truncation size d and every entry (i,j) of T_d^m: the entry is
  eventually constant, equal to A092119(i) in column 0 and to 0 in every column j > 0. So the
  limit matrix has A092119 as its first column and zeros elsewhere (the vector the comments of
  A092119 and A173238 identify with the sequence); both parts of this description are stated.
* P(x) = A(x)/A(x^2) is stated as an identity of formal power series over ℚ, with A(x^2) the
  series with coefficient A092119(n/2) at x^n for even n and 0 for odd n, and with the inverse of
  A(x^2) in ℚ[[x]] (its constant term is A092119(0) = 1, so it is invertible).

Numerical check (Python copy of these definitions, exact integers): A092119 =
1, 1, 3, 4, 10, 13, 26, 35, 66, 88, 150, 202, 331, 442, 688, 919, 1394, 1848, 2716, 3590, ...
(compared with DATA: identical for all 42 terms); A000041: identical with DATA for 43 terms;
A001511: identical with DATA for 42 terms; the triangle M(n,k), 0 <= k <= floor(n/2), read by
rows: identical with the DATA of A173238 for all 72 terms. The 43 x 43 truncation of M raised to
the 10th power has column 0 equal to A092119(0..42) and all other columns 0, and
A092119(n) = Sum_{i <= n/2} A000041(n-2i) A092119(i) holds for n <= 42.
-/

namespace OMA.S_oeis_a092119

/-- A000041: the number of partitions of n. -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- A001511 (offset 1): the ruler function, the 2-adic valuation of 2n. -/
def ruler (n : ℕ) : ℕ := padicValNat 2 (2 * n)

/-- The Euler transform of (s(k))_{k>=1}: the coefficient of x^n in
Product_{k>=1} (1 - x^k)^(-s(k)); only the factors with k <= n contribute. -/
noncomputable def eulerTransform (s : ℕ → ℕ) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, ((1 - PowerSeries.X ^ k : PowerSeries ℚ)⁻¹) ^ s k)

/-- A092119 (offset 0): the Euler transform of A001511. -/
noncomputable def a (n : ℕ) : ℚ := eulerTransform ruler n

/-- A173238 as an infinite lower triangular matrix: M(n,k) = A000041(n-2k) for 2k <= n. -/
def M (n k : ℕ) : ℕ := if 2 * k ≤ n then p (n - 2 * k) else 0

/-- The leading d x d block of M. -/
def T (d : ℕ) : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (M i j : ℚ)

/-- Adamson's claims: lim_{m->infinity} M^m has A092119 as column 0 (and zeros elsewhere), and
P(x) = A(x)/A(x^2) with P the partition generating function and A the g.f. of A092119. -/
theorem main :
    (∀ d : ℕ, ∀ i j : Fin d, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        (T d ^ m) i j = if (j : ℕ) = 0 then a i else 0) ∧
    PowerSeries.mk (fun n => (p n : ℚ)) =
      PowerSeries.mk a * (PowerSeries.mk fun n => if 2 ∣ n then a (n / 2) else 0)⁻¹ := by
  sorry

end OMA.S_oeis_a092119
