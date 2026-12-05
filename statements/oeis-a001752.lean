import Mathlib

/-!
# A001752: Expansion of 1/((1+x)*(1-x)^5)

Source: https://oeis.org/A001752
Credit: @trnorga

The entry records (Stefano Spezia, Jan 12 2022):

  Conjecture: For n > 2, a(n-3) is the absolute value of the coefficient of the term
  [x^(n-2)] in the characteristic polynomial of an n X n square matrix M(n) defined as the
  n-th principal submatrix of the array A010751 whose general element is given by
  M[i,j] = floor((j - i + 1)/2).

`main` states exactly this, for every `n > 2`.

Translation notes.

* `a` is A001752 itself, the coefficient sequence of `1/((1+x)*(1-x)^5)`. It is defined here
  by the closed form recorded in the entry's FORMULA section (Paul Barry),
  `a(n) = Sum_{k=0..floor(n/2)} binomial(n-2*k+3, 3)`, which reproduces the data line
  `1, 4, 11, 24, 46, 80, 130, 200, ...` (checked against the b-file for n = 0..99).
* `M n` is the n-th principal submatrix of A010751, i.e. the top left n x n block of the
  infinite array with entries `floor((j - i + 1)/2)`. The entry formula depends only on
  `j - i`, so shifting both indices by one gives the same matrices; `Fin n` (0-based) is
  therefore faithful to the source. `Int.fdiv` is floor division, matching `floor` for the
  negative entries that occur below the diagonal.
* The characteristic polynomial is Mathlib's monic `Matrix.charpoly`, the determinant of
  `X • 1 - M`; its coefficient of `X^(n-2)` is the second elementary symmetric function of
  the eigenvalues, i.e. the sum of the 2 x 2 principal minors. The absolute value in the
  source is `Int.natAbs`.
-/

namespace OMA.S_oeis_a001752

/-- A001752: the coefficient of `x^n` in `1/((1+x)*(1-x)^5)`, via the closed form
`a(n) = Sum_{k=0..floor(n/2)} binomial(n-2*k+3, 3)` from the OEIS FORMULA section. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n / 2 + 1), (n - 2 * k + 3).choose 3

/-- The array A010751: `M i j = floor((j - i + 1)/2)`, as a matrix indexed by `Fin n`. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => Int.fdiv (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) + 1) 2

/-- Conjecture of Stefano Spezia (OEIS A001752, Jan 12 2022): for `n > 2`, `a(n-3)` is the
absolute value of the coefficient of `x^(n-2)` in the characteristic polynomial of `M n`. -/
theorem main : ∀ n : ℕ, 2 < n →
    ((M n).charpoly.coeff (n - 2)).natAbs = a (n - 3) := by
  sorry

end OMA.S_oeis_a001752
