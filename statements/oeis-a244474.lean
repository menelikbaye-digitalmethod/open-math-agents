import Mathlib

/-!
# OEIS A244474: 4th-largest term in row n of Stern's diatomic triangle

Source: https://oeis.org/A244474
Credit: Sudharsan Rajendiran

A244474(n) (offset 3) is the 4th-largest term in the `n`-th row of Stern's diatomic triangle
(A002487). Jean-François Alcover conjectured (Mar 12 2023) the g.f.
`(-2-2x-4x^2-3x^3-2x^4-x^5-3x^6-2x^7-x^8-x^9-x^10)/(-1+x+x^2)`, whose coefficient of `x^k` is
`a(k+3)`. We state it as an identity of formal power series over `ℚ` with the denominator
multiplied across, using the shifted sequence `k ↦ a(k+3)`.

Conventions: Stern's diatomic series is `s(0) = 0, s(1) = 1, s(2m) = s(m), s(2m+1) = s(m) + s(m+1)`.
Row `n` of the triangle (rows counted from `0`: `1,1`, then `1,2,1`, then `1,3,2,3,1`, ...) consists of
`s(k)` for `2^n ≤ k ≤ 2^(n+1)`. The 4th-largest term means the 4th-largest distinct value in the row
(e.g. row 3 is `1,4,3,5,2,5,3,4,1` with distinct values `5 > 4 > 3 > 2`, giving `a(3) = 2`, as in the
OEIS data).
-/

namespace OMA.S_oeis_a244474

/-- Stern's diatomic series A002487. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
decreasing_by all_goals omega

/-- The set of distinct values in row `n` of Stern's diatomic triangle. -/
def rowValues (n : ℕ) : Finset ℕ := (Finset.Icc (2 ^ n) (2 ^ (n + 1))).image stern

/-- A244474(n): the 4th-largest distinct value in row `n` (meaningful for `n ≥ 3`). -/
def a (n : ℕ) : ℕ := ((rowValues n).sort (· ≤ ·)).reverse.getD 3 0

open PowerSeries in
theorem main :
    (PowerSeries.mk fun k => (a (k + 3) : ℚ)) * (-1 + X + X ^ 2) =
      -2 - 2 * X - 4 * X ^ 2 - 3 * X ^ 3 - 2 * X ^ 4 - X ^ 5 - 3 * X ^ 6 - 2 * X ^ 7 - X ^ 8 -
        X ^ 9 - X ^ 10 := by
  sorry

end OMA.S_oeis_a244474
