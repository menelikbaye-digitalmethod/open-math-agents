import Mathlib

/-!
# A114280: A triangle related to the Sierpinski related number triangle A114278.

Source: https://oeis.org/A114280
Credit: @kristianstoyl

The conjecture stated here, from the COMMENTS section of the entry (Paul Barry):

  Constructed as follows: Take inverse binomial transform of square array associated to A114278.
  Multiply by diagonal matrix with reciprocal of Gould numbers A001316 on diagonal. Transpose.
  The k-th column of A114278 has g.f. given by
  x^k*sum{j=0..k, A001316(j)*A114280(k,j)*x^j/(1-x)^(j+1)}. Row sums are A114281.
  Inverse has row sums 0^n (conjecture).

Definitions and reading choices.
* A114278 (`entry n k`, n >= k >= 0) is defined in its entry by: "Column k has g.f.
  x^k*sum{j=0..k, mod(C(k, j), 2)*x^j}/(1-x)^(k+1)", i.e.
  A114278(n,k) = Sum_{j=0..k} (C(k,j) mod 2) * C(n-j, k) (the same coefficient formula as in the
  merged statement of A114278 in this repository; C(n-j,k) = 0 when n-j < k).
* Gould's sequence A001316(j) (`gould j`) is the number of odd entries in row j of Pascal's
  triangle, Sum_{i=0..j} (C(j,i) mod 2).
* A114280 (`T k j`, k >= j >= 0, offset 0). The "square array associated to A114278" has as its
  k-th line the k-th column of A114278 without its leading zeros, m -> A114278(m+k, k), m >= 0.
  Its inverse binomial transform is b_k(j) = Sum_{i=0..j} (-1)^(j-i)*C(j,i)*A114278(i+k, k), and
  T(k,j) = b_k(j)/A001316(j) (multiplication by the reciprocal of Gould's number; the transposition
  makes k the row index). This is exactly the g.f. relation quoted above, since
  x^j/(1-x)^(j+1) = Sum_m C(m,j) x^m. `T` is rational valued; its values are the integers of the
  DATA. That the triangle is lower triangular with unit diagonal is not built into the definition.
* "Inverse has row sums 0^n" is stated as in the merged statement of A114278: `corner n` is the
  leading (n+1) x (n+1) block of the triangle, and the last row (row n) of its matrix inverse sums
  to 0^n, where 0^0 = 1. (For a lower triangular matrix with nonzero diagonal, row n of the
  inverse of the infinite triangle is the last row of the inverse of that block.)

Checks with `#eval`: `T` reproduces all 66 DATA terms of A114280 (rows 0..10: 1; 1, 1; 1, 1, 1;
1, 2, 3, 1; 1, 2, 3, 1, 1; 1, 3, 7, 4, 5, 1; ...); its row sums for rows 0..15 are
1, 2, 3, 7, 8, 21, 33, 90, 91, 249, 392, 1121, 1269, 3730, 6147, 18027, the DATA of A114281;
`entry` reproduces rows 0..6 of A114278 and `gould` the first 16 terms of A001316; and
A114278(m+k,k) = Sum_j A001316(j)*T(k,j)*C(m,j) for k < 9, m < 12.
-/

namespace OMA.S_oeis_a114280
open Finset Matrix

/-- A114278(n,k): the coefficient of `x^n` in `x^k * (Sum_{j=0..k} (C(k,j) mod 2) x^j) / (1-x)^(k+1)`. -/
def entry (n k : ℕ) : ℕ :=
  ∑ j ∈ range (k + 1), (Nat.choose k j % 2) * Nat.choose (n - j) k

/-- Gould's sequence A001316(j): the number of odd entries in row `j` of Pascal's triangle. -/
def gould (j : ℕ) : ℕ := ∑ i ∈ range (j + 1), Nat.choose j i % 2

/-- A114280(k,j): the j-th term of the inverse binomial transform of row `k` of the square array
`m ↦ A114278(m+k,k)`, divided by Gould's number A001316(j). -/
def T (k j : ℕ) : ℚ :=
  (∑ i ∈ range (j + 1), (-1 : ℚ) ^ (j - i) * (Nat.choose j i : ℚ) * (entry (i + k) k : ℚ)) /
    (gould j : ℚ)

/-- The leading `(n+1) × (n+1)` block of the triangle A114280. -/
def corner (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j => T i.val j.val

/-- The inverse of the triangle A114280 has row sums `0^n`. -/
theorem main : ∀ n : ℕ, ∑ j : Fin (n + 1), (corner n)⁻¹ (Fin.last n) j = (0 : ℚ) ^ n := by
  sorry

end OMA.S_oeis_a114280
