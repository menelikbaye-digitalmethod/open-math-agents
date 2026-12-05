import Mathlib

/-!
# A123071: Bishops on a 2n+1 X 2n+1 board (see Robinson paper for details).

Source: https://oeis.org/A123071
Credit: @xor2k

R. J. Mathar (Apr 02 2017), in the formula section of A123071:
  Conjecture: 2*a(n) +a(n-1) -2*n*a(n-2) +(-n-10)*a(n-3) -2*(n-2)*(n+2)*a(n-4)
  +(-n^2-2*n+23)*a(n-5) +2*(n-5)*(n^2-7*n+11)*a(n-6) +(n-6)*(n-5)^2*a(n-7)=0.

READING CHOICE (review flag). The name of the entry is combinatorial and not self-contained
(bishops on a (2n+1) X (2n+1) board, with a pointer to Robinson's paper for the details). The
sequence is NOT defined here by counting bishop placements. It is defined by the Maple program
that the author of the conjecture, R. J. Mathar, put into the entry A123071 on the same day
(Apr 02 2017) as the conjecture:
  B(0) = B(-2) = 1, B(n) = B(n-1) for odd n, B(n) = 2*B(n-2) + (n-2)*B(n-4) for even n
  (commented there as: this is A000898, replicated as 1,1,2,2,6,6,20,20,76,76,...),
  A123071(n) = B(n)*B(n+1).
The Mathematica program of the entry (J.-F. Alcover, after Mathar) is the same, and N. J. A.
Sloane's Maple program in A005635 gives the same product, S(n) = B(k)*B(k+1) for n = 2k+1
(there indexed by the odd side length n of the board; B is not defined in that program).

Conventions:
* `b k` is B(2k) = B(2k+1), that is A000898 (offset 0): b(0) = 1, b(1) = 2 (= 2*B(0) + 0*B(-2)),
  b(k+2) = 2*b(k+1) + 2*(k+1)*b(k), which is the even case of the Maple recurrence at n = 2k+4.
* a(n) = B(n)*B(n+1) = b(floor(n/2)) * b(floor((n+1)/2)), offset 0; so a(2k) = b(k)^2 and
  a(2k+1) = b(k)*b(k+1).
* The recurrence is stated in ℤ for every n ≥ 7, the range in which all of a(n), ..., a(n-7) are
  terms of the sequence (offset 0); the subtractions n-1, ..., n-7 in the indices are then exact.

Numerical check: a Python copy of the definition gives 1, 2, 4, 12, 36, 120, 400, 1520, 5776,
23712, 97344, 431808, 1915456, 9012608, 42406144, 210988800, 1049760000, 5475340800,
28558296064, 155672726528, 848579961856, 4810614454272, 27271456395264, 160376430784512,
943132599095296, 5735299537018880 for n = 0..25; compared with DATA: identical for all 26 terms
of the DATA field. The recurrence was checked numerically for 7 ≤ n < 3000.
-/

namespace OMA.S_oeis_a123071

/-- A000898 (offset 0): b(0) = 1, b(1) = 2, b(k+2) = 2*b(k+1) + 2*(k+1)*b(k). -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | (k + 2) => 2 * b (k + 1) + 2 * (k + 1) * b k

/-- A123071 (offset 0), as in the Maple program of the entry: a(n) = B(n)*B(n+1), where B is
A000898 with every term repeated twice. -/
def a (n : ℕ) : ℕ := b (n / 2) * b ((n + 1) / 2)

/-- Mathar's conjectured recurrence, for n ≥ 7. -/
theorem main : ∀ n : ℕ, 7 ≤ n →
    2 * (a n : ℤ) + (a (n - 1) : ℤ) - 2 * (n : ℤ) * (a (n - 2) : ℤ)
      + (-(n : ℤ) - 10) * (a (n - 3) : ℤ)
      - 2 * ((n : ℤ) - 2) * ((n : ℤ) + 2) * (a (n - 4) : ℤ)
      + (-(n : ℤ) ^ 2 - 2 * (n : ℤ) + 23) * (a (n - 5) : ℤ)
      + 2 * ((n : ℤ) - 5) * ((n : ℤ) ^ 2 - 7 * (n : ℤ) + 11) * (a (n - 6) : ℤ)
      + ((n : ℤ) - 6) * ((n : ℤ) - 5) ^ 2 * (a (n - 7) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a123071
