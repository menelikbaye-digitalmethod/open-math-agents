import Mathlib

/-!
# OEIS A244475: 5th-largest term in the n-th row of Stern's diatomic triangle

Source: https://oeis.org/A244475
Credit: Sudharsan Rajendiran

A244475(n), for `n ≥ 3` (offset 3), is the 5th-largest distinct value in row `n` of Stern's diatomic
triangle A002487, whose row `n` is `T(n, k)` for `0 ≤ k ≤ 2^n - 1` (these are the Stern values
`s(2^n + k)`). Alois P. Heinz conjectured (Jun 20 2022) the g.f.
`-x^3 (x^14 + x^13 + x^12 + 2x^11 + 3x^10 + 5x^9 + 8x^8 + x^7 + 3x^6 + 3x^5 + 2x^4 + 4x^3 + 5x^2 + 2x + 1) / (x^2 + x - 1)`.
We state it as an identity of formal power series over `ℚ`, with the denominator `1 - x - x^2`
multiplied across (the signs of numerator and denominator both flipped); the coefficients of index
`n < 3` are set to `0`, matching the factor `x^3`.

Conventions: `T` follows the Maple program of the entry: `T(n, 0) = 1`, `T(n, 2^n - 1) = n + 1`,
`T(n, k) = T(n-1, k/2)` for even `k` and `T(n-1, (k-1)/2) + T(n-1, (k+1)/2)` for odd `k`; row `0` is `[1]`.
5th-largest means 5th-largest among the distinct values of the row (the Maple and Mathematica
programs take the set of the row values), i.e. the entry of index 4 of the sorted list of distinct
values in decreasing order; every row with `n ≥ 3` has at least 5 distinct values.
-/

namespace OMA.S_oeis_a244475

/-- Stern's diatomic triangle A002487 as in the Maple program: row `n`, position `k`, `0 ≤ k < 2^n`. -/
def T : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, k =>
    if k = 0 then 1
    else if k = 2 ^ (n + 1) - 1 then n + 2
    else if k % 2 = 0 then T n (k / 2)
    else T n (k / 2) + T n (k / 2 + 1)

/-- A244475(n): the 5th-largest distinct value in row `n` of Stern's diatomic triangle. -/
def a (n : ℕ) : ℕ :=
  ((((Finset.range (2 ^ n)).image (T n)).sort (· ≤ ·)).reverse).getD 4 0

open PowerSeries in
theorem main :
    (PowerSeries.mk fun n => if n < 3 then (0 : ℚ) else (a n : ℚ)) * (1 - X - X ^ 2) =
      X ^ 3 * (X ^ 14 + X ^ 13 + X ^ 12 + 2 * X ^ 11 + 3 * X ^ 10 + 5 * X ^ 9 + 8 * X ^ 8 + X ^ 7 +
        3 * X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 2 * X + 1) := by
  sorry

end OMA.S_oeis_a244475
