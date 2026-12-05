import Mathlib

/-!
# A026299: Number of (s(0), s(1), ..., s(n)) such that every s(i) is a nonnegative integer, s(0) = 0, s(1) = 1, |s(i) - s(i-1)| <= 1 for i >= 2, |s(2) - s(1)| = 1, |s(3) - s(2)| = 1 if s(2) = 1. Also sum of numbers in row n+1 of the array T in A026268.

Source: https://oeis.org/A026299
Credit: @timlantin

## Problem Statement
The entry defines `a(n)` (offset 0) as the sum of the numbers in row `n + 1` of the triangle `T` of
A026268, whose NAME reads: `T(n,k) = 1` for `n < 3`, `T(3,1) = T(3,2) = T(3,3) = 2`, `T(n,0) = 1`,
`T(n,1) = n-1`, `T(n,n) = T(n-1,n-2) + T(n-1,n-1)`, otherwise
`T(n,k) = T(n-1,k-2) + T(n-1,k-1) + T(n-1,k)` (rows `n ≥ 0`, columns `0 ≤ k ≤ n`).

Conjecture (R. J. Mathar, Jun 23 2013):
`(n+2)*a(n) + (-3*n-4)*a(n-1) + (-n+2)*a(n-2) + 3*(n-4)*a(n-3) = 0`.

## Conventions
* Offset 0. DATA: `1, 3, 7, 19, 53, 149, 422, 1202, ...`. The row sums of `T` are
  `2, 3, 7, 19, 53, ...` for rows `1, 2, 3, 4, 5, ...`, so the row-sum description reproduces the
  DATA for every `n ≥ 1`, while row 1 of `T` (which is `1, 1`) sums to `2 ≠ a(0) = 1`. We follow the
  DATA and set `a 0 = 1` explicitly; this value plays no role in `main` (see below).
* The lattice-string wording of the NAME does not reproduce the DATA as literally written (it gives
  `1, 1, 2, 5, ...`), so the definition used here is the explicit triangle description, which the
  NAME states as fact and which matches the DATA.
* The source gives no range for the recurrence. It needs `n ≥ 3` to make sense and it fails at
  `n = 3`: `5*19 - 13*7 - 1*3 + 3*(-1)*1 = -2`. It holds from `n = 4` on, which is the range stated
  here. At `n = 4` the coefficient `3*(n-4)` of `a(n-3)` vanishes, so only `a(2), a(3), ...` ever
  enter the statement.
* `T n k` is only meaningful for `k ≤ n`; the values of the Lean function outside the triangle are
  junk and are never used by `a`.
-/

namespace OMA.S_oeis_a026299

/-- The triangle `T(n,k)` of A026268 (meaningful for `0 ≤ k ≤ n`). -/
def T : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 1
  | 3, 0 => 1
  | 3, _ + 1 => 2
  | _ + 4, 0 => 1
  | n + 4, 1 => n + 3
  | n + 4, k + 2 =>
    if k + 2 = n + 4 then T (n + 3) k + T (n + 3) (k + 1)
    else T (n + 3) k + T (n + 3) (k + 1) + T (n + 3) (k + 2)

/-- A026299 (offset 0): `a(0) = 1`, and for `n ≥ 1`, `a(n)` is the sum of row `n + 1` of the
triangle `T` of A026268. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ k ∈ Finset.range (n + 2), T (n + 1) k

theorem main :
    ∀ n : ℕ, 4 ≤ n →
      ((n : ℤ) + 2) * (a n : ℤ) + (-3 * (n : ℤ) - 4) * (a (n - 1) : ℤ)
        + (-(n : ℤ) + 2) * (a (n - 2) : ℤ) + 3 * ((n : ℤ) - 4) * (a (n - 3) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a026299
