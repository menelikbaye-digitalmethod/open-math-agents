import Mathlib

/-!
# OEIS A244432: E.g.f. exp(Sum_{n>=1} Pell(n) x^n/n)

Source: https://oeis.org/A244432
Credit: Sudharsan Rajendiran

A244432(n) is `n!` times the coefficient of `x^n` in `exp(Sum_{n>=1} Pell(n) x^n / n)`, where
`Pell(n) = A000129(n)` (`Pell(0) = 0`, `Pell(1) = 1`, `Pell(n+2) = 2 Pell(n+1) + Pell(n)`); offset 0.
The OEIS entry conjectures that `a(n) == 0 (mod 7^k)` for `n >= 7k`, for every `k >= 1`.

Conventions: the e.g.f. is the formal power series over `ℚ` obtained by substituting the series
`L = Sum_{n>=1} Pell(n) x^n / n` (constant coefficient `0`) into `PowerSeries.exp ℚ`, via
`PowerSeries.subst`. The values `a n` are taken in `ℚ`; divisibility by `7^k` is stated as
`a n = 7^k * z` for some integer `z` (which in particular says that `a n` is an integer).
-/

namespace OMA.S_oeis_a244432

/-- The Pell numbers A000129: `0, 1, 2, 5, 12, 29, ...`. -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- The series `Sum_{n>=1} Pell(n) x^n / n` over `ℚ`. -/
noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (pell n : ℚ) / n

/-- A244432(n): `n!` times the coefficient of `x^n` in `exp(L)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.subst L (PowerSeries.exp ℚ))

theorem main : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, 7 * k ≤ n → ∃ z : ℤ, a n = 7 ^ k * z := by
  sorry

end OMA.S_oeis_a244432
