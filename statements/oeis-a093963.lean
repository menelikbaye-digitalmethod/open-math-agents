import Mathlib

/-!
# A093963: antidiagonal sums of the array A093966, Mathar's recurrence

Title (OEIS): "Antidiagonal sums of array in A093966."
Source: https://oeis.org/A093963

Conjecture quoted from the entry (R. J. Mathar, Nov 10 2013):
"Conjecture: 2*a(n) -5*a(n-1) -(n+2)*a(n-2) +2*(n+6)*a(n-3) +(n-13)*a(n-4)
 -4*(n-3)*a(n-5) +2*(n-3)*a(n-6) = 0."

Definitions and conventions.
* A093966 is the array "number of n-long k-ary words that simultaneously avoid the
  patterns 112 and 221". Here it is taken through the closed formula stated in the
  FORMULA section of A093966 and used by the programs of A093963 (G. C. Greubel,
  Dec 29 2021); in the argument order of the SageMath program,
  `A(n,k) = 1 if n == 1; n if k == 1;
     k!*binomial(n,k) + sum(j*j!*binomial(n,j) for j in 1..k-1) if 2 <= k < n+1;
     sum(j*j!*binomial(n,j) for j in 1..n) otherwise`,
  so `A n k` below is that formula, not a count of words.
* `a n = Sum_{k=1..n} A[k, n-k+1]`, offset 1 as in the OEIS; `a 0 = 0` (empty sum) is
  never used.
* The recurrence involves a(n-6), so it is stated for n >= 7, where every index is at
  least 1. It is an identity between integers, hence the casts to `ℤ`; the subtractions
  `n - i` in the indices are exact because n >= 7.
* Checked against the OEIS data: `a 1, ..., a 27` evaluate to
  1, 3, 8, 20, 49, 123, 312, 824, 2221, 6235, 17904, 53348, 162545, 511747, 1645776,
  5448600, 18404189, ..., 10973746015456, all 27 terms of the DATA section.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a093963

/-- The array of A093966 (argument order of the programs in A093963), by its closed formula. -/
def A (n k : ℕ) : ℕ :=
  if n = 1 then 1
  else if k = 1 then n
  else if 2 ≤ k ∧ k < n + 1 then
    k.factorial * n.choose k + ∑ j ∈ Finset.Icc 1 (k - 1), j * j.factorial * n.choose j
  else ∑ j ∈ Finset.Icc 1 n, j * j.factorial * n.choose j

/-- A093963, offset 1: the antidiagonal sums `Sum_{k=1..n} A[k, n-k+1]`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, A k (n - k + 1)

theorem main : ∀ n : ℕ, 7 ≤ n →
    2 * (a n : ℤ) - 5 * (a (n - 1) : ℤ) - ((n : ℤ) + 2) * (a (n - 2) : ℤ)
      + 2 * ((n : ℤ) + 6) * (a (n - 3) : ℤ) + ((n : ℤ) - 13) * (a (n - 4) : ℤ)
      - 4 * ((n : ℤ) - 3) * (a (n - 5) : ℤ) + 2 * ((n : ℤ) - 3) * (a (n - 6) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a093963
