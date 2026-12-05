import Mathlib

/-!
# OEIS A062964: Pi in hexadecimal

Source: https://oeis.org/A062964
Credit: Sudharsan Rajendiran

A062964 (offset 1) lists the hexadecimal digits of `π = 3.243F6A88...` (base 16), so
`a(1) = 3` and `a(n)` is the `(n-1)`-th hexadecimal digit after the point. Bailey and Crandall
conjectured that the terms, apart from the first, are given by `floor(16 * frac(x(n)))`, where
`x(0) = 0` and `x(n) = 16 x(n-1) + (120n^2 - 89n + 16)/(512n^4 - 1024n^3 + 712n^2 - 206n + 21)`;
precisely (Bailey and Borwein, see A374334), `floor(16 * frac(x(n))) = a(n+1)` for all `n ≥ 1`.

Conventions: `a n = ⌊π * 16^(n-1)⌋ mod 16` (as an integer) for `n ≥ 1`; `x : ℕ → ℚ` is the
recurrence without reduction mod 1 (reducing mod 1 does not change `frac(x(n))`), and `frac` is
`Int.fract`.
-/

namespace OMA.S_oeis_a062964

/-- A062964(n): the `n`-th term of the hexadecimal expansion of `π`, i.e. `⌊π * 16^(n-1)⌋ mod 16`
(offset 1, so `a 1 = 3`). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌊Real.pi * 16 ^ (n - 1)⌋ % 16

/-- The Bailey-Crandall sequence: `x 0 = 0` and
`x n = 16 * x (n-1) + (120n^2 - 89n + 16)/(512n^4 - 1024n^3 + 712n^2 - 206n + 21)`. -/
def x : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    16 * x n + (120 * ((n : ℚ) + 1) ^ 2 - 89 * ((n : ℚ) + 1) + 16) /
      (512 * ((n : ℚ) + 1) ^ 4 - 1024 * ((n : ℚ) + 1) ^ 3 + 712 * ((n : ℚ) + 1) ^ 2 -
        206 * ((n : ℚ) + 1) + 21)

theorem main : ∀ n : ℕ, 1 ≤ n → ⌊16 * Int.fract (x n)⌋ = a (n + 1) := by
  sorry

end OMA.S_oeis_a062964
