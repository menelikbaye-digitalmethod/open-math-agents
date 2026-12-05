import Mathlib

/-!
# A095800: Triangle `T(n,k) = abs(k * ((2*n+1)*(-1)^(n+k) + 2*k - 1) / 4)`, `1 <= k <= n`

Source: https://oeis.org/A095800
Credit: @trnorga

Rows of the triangle (OEIS data, rows `n = 1, 2, 3, ...`):

`1`; `1, 4`; `2, 2, 9`; `2, 6, 3, 16`; `3, 4, 12, 4, 25`; ...

The entry's comment 2 is the conjecture formalised here:

> As a conjecture, each row of A095800 could be a distribution governing distinct subsets
> of types of triangles having the sum in the How Many Triangles series A002717.
> Thus 1 = 1; 5 = (1 + 4), 13 = (2 + 2 + 9)...etc.

The arithmetic content of that comment is the row sum: the sum of row `n` is the `n`-th term
of A002717, the number of triangles in the triangular matchstick arrangement of side `n`,
whose NAME in OEIS is `a(n) = floor(n*(n+2)*(2*n+1)/8)` (offset 0, so row `n` of the triangle
corresponds to `A002717 n` for `n >= 1`). The entry lists A002717 in its CROSSREFS as
`A002717 (row sums)`, and the three examples in the comment are exactly rows 1, 2, 3.

The finer reading of the comment, that the individual entries of a row enumerate distinct
types of triangles, needs a formal notion of triangle type that the entry does not define,
so it is not stated here; the sum identity below is the sharp claim that the entry makes.

`T` is transcribed from the NAME of the entry, with the division by 4 carried out in `Int`:
for every `n` and `k` the numerator is a multiple of 4, so the value of `T` is the exact
integer denoted by the OEIS formula.
-/

namespace OMA.S_oeis_a095800

/-- The entry of the triangle in row `n`, column `k`:
`T(n,k) = abs(k * ((2*n+1)*(-1)^(n+k) + 2*k - 1) / 4)`, for `1 <= k <= n`. -/
def T (n k : ℕ) : ℤ :=
  |(k : ℤ) * ((2 * (n : ℤ) + 1) * (-1 : ℤ) ^ (n + k) + 2 * (k : ℤ) - 1) / 4|

/-- The sum of row `n` of the triangle, i.e. `sum_{k=1..n} T(n,k)`. -/
def rowSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, T n k

/-- A002717 (`a(n) = floor(n*(n+2)*(2*n+1)/8)`): the number of triangles in the triangular
matchstick arrangement of side `n`. -/
def A002717 (n : ℕ) : ℕ :=
  n * (n + 2) * (2 * n + 1) / 8

/-- **A095800, comment 2** (conjecture of the entry): the sum of row `n` of the triangle
`T(n,k) = abs(k*((2*n+1)*(-1)^(n+k) + 2*k - 1)/4)`, `1 <= k <= n`, is the `n`-th term of
A002717, the number of triangles in the triangular matchstick arrangement of side `n`;
e.g. `1 = 1`, `5 = 1 + 4`, `13 = 2 + 2 + 9`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → rowSum n = (A002717 n : ℤ) := by
  sorry

end OMA.S_oeis_a095800
