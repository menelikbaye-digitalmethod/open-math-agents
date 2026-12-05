import Mathlib

/-!
# OEIS A318496

Scaled g.f. `T(v) = Sum_{n>=0} a(n)*(v/16)^n` satisfies
`15*(189*v - 80)*T + d/dv(4*v*(27*v - 5)*(27*v - 32)*T') = 0`, and `a(0) = 1`;
sequence gives `a(n)`.

Offset: `0, 2`
DATA: `1, 30, 1440, 85260, 5606100, 391231080, 28360117800, 2110794125400, ...`

Conjecture (OEIS A318496, formula):
For `n > 0`, `a(n) mod 30 = 0` (conjecture, tested up to `n = 10^6`).
-/

namespace OMA.S_oeis_a318496

open PowerSeries

/-- The formal power series differential operator of OEIS A318496 in the variable `v = X`:
`15*(189*v - 80)*T + d/dv(4*v*(27*v - 5)*(27*v - 32)*T')`. -/
noncomputable def odeA318496 (T : PowerSeries ℚ) : PowerSeries ℚ :=
  15 * (189 * X - 80) * T +
    derivative ℚ (4 * X * (27 * X - 5) * (27 * X - 32) * derivative ℚ T)

/-- Conjecture (OEIS A318496): if `T(v) = Sum_{n>=0} a(n)*(v/16)^n` satisfies `odeA318496 T = 0`
and `T(0) = 1`, then for all `n ≥ 1`, `a(n) = 16^n * [v^n] T(v)` is an integer divisible by `30`. -/
theorem main :
    ∀ T : PowerSeries ℚ,
      constantCoeff T = 1 →
      odeA318496 T = 0 →
      ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, coeff n T * 16 ^ n = 30 * (k : ℚ) := by
  sorry

end OMA.S_oeis_a318496
