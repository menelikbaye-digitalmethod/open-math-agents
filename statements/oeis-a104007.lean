import Mathlib

/-!
# OEIS A104007: denominators of coefficients of x^2 (1 - exp(-2x))^(-2)

Source: https://oeis.org/A104007
Credit: Sudharsan Rajendiran

A104007(n) is the denominator of the coefficient of `x^n` in the expansion of
`x^2 (1 - exp(-2x))^(-2)` (offset 0: 4, 2, 12, 6, 60, 90, ...). The OEIS entry states that it
appears that `a(2n+2) = A002432(n)`, the denominators of `zeta(2n)/Pi^(2n)` (2, 6, 90, 945, ...).
With the listed data (offset 0 here, offset 0 for A002432) the matching terms are
`a(1), a(3), a(5), ... = 2, 6, 90, ...`, i.e. the conjecture counts positions from 1; we therefore
state it as `A104007(2n+1) = A002432(n)` for all `n ≥ 0`, which is what the data show.

Conventions: `1 - exp(-2x) = x * u(x)` with `u = Sum_{n ≥ 0} -(-2)^(n+1)/(n+1)! x^n` (constant term
2), so the series is `u⁻¹ ^ 2` in `ℚ⟦X⟧`. By Euler's formula,
`zeta(2n)/Pi^(2n) = (-1)^(n-1) B_(2n) 2^(2n-1) / (2n)!` for `n ≥ 1`, and `zeta(0) = -1/2`;
`B_m` is Mathlib's `bernoulli m`. Denominators are `Rat.den`.
-/

namespace OMA.S_oeis_a104007

/-- `u(x) = (1 - exp(-2x))/x`. -/
noncomputable def u : PowerSeries ℚ :=
  PowerSeries.mk fun n => -((-2 : ℚ) ^ (n + 1)) / ((n + 1).factorial : ℚ)

/-- A104007(n): the denominator of `[x^n] x^2 (1 - exp(-2x))^(-2) = [x^n] u⁻¹ ^ 2`. -/
noncomputable def a (n : ℕ) : ℕ := (PowerSeries.coeff n (u⁻¹ ^ 2)).den

/-- `zeta(2n)/Pi^(2n)` as a rational number, via Euler's formula. -/
def zetaRatio (n : ℕ) : ℚ :=
  if n = 0 then -1 / 2
  else (-1) ^ (n - 1) * bernoulli (2 * n) * 2 ^ (2 * n - 1) / ((2 * n).factorial : ℚ)

/-- A002432(n): the denominator of `zeta(2n)/Pi^(2n)`. -/
def A002432 (n : ℕ) : ℕ := (zetaRatio n).den

theorem main : ∀ n : ℕ, a (2 * n + 1) = A002432 n := by
  sorry

end OMA.S_oeis_a104007
