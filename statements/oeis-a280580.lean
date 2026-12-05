import Mathlib

/-!
# A280580: `T(n,k) = binomial(2*n,2*k)*binomial(2*n-2*k,n-k)/(n+1-k)` for `0 ≤ k ≤ n`

Source: https://oeis.org/A280580 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

Triangle read by rows, data `1, 1, 1, 2, 6, 1, 5, 30, 15, 1, 14, 140, 140, 28, 1, ...`.

A238390 is defined by its e.g.f. `x / BesselJ(1, 2*x)` (even powers only):
`Sum_{k>=0} A238390(k) * x^(2*k) / (2*k)! = x / BesselJ(1, 2*x)`, data `1, 1, 4, 35, 546, 13482, ...`.
Since `BesselJ(1, 2*x) = Sum_{m>=0} (-1)^m * x^(2*m+1) / (m! * (m+1)!)`, we have
`x / BesselJ(1, 2*x) = 1 / B(x)` with `B(x) = Sum_{m>=0} (-1)^m * x^(2*m) / (m! * (m+1)!)`, a formal power
series with constant term `1`; below `A238390 k = (2*k)! * [x^(2*k)] B(x)⁻¹`.
A000007 is `0^n` (`1` at `n = 0`, else `0`).

Conjecture (1) (OEIS A280580): `Sum_{k=0..n} (-1)^k*T(n,k)*A238390(k) = A000007(n)`.
-/

namespace OMA.S_oeis_a280580

/-- `T(n,k) = binomial(2n,2k) * binomial(2n-2k,n-k) / (n+1-k)` (an integer for `k ≤ n`). -/
noncomputable def T (n k : ℕ) : ℚ :=
  (((2 * n).choose (2 * k) * (2 * n - 2 * k).choose (n - k) : ℕ) : ℚ) / ((n : ℚ) + 1 - k)

/-- `BesselJ(1, 2x) / x = Sum_{m>=0} (-1)^m x^(2m) / (m! (m+1)!)` as a formal power series. -/
noncomputable def besselJ1Div : PowerSeries ℚ :=
  PowerSeries.mk fun i =>
    if Even i then (-1 : ℚ) ^ (i / 2) / (((i / 2).factorial : ℚ) * ((i / 2 + 1).factorial : ℚ)) else 0

/-- A238390: `(2k)!` times the coefficient of `x^(2k)` in `x / BesselJ(1, 2x)`. -/
noncomputable def A238390 (k : ℕ) : ℚ :=
  ((2 * k).factorial : ℚ) * PowerSeries.coeff (2 * k) besselJ1Div⁻¹

/-- Conjecture (1) of A280580. -/
theorem main : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * T n k * A238390 k = if n = 0 then 1 else 0 := by
  sorry

end OMA.S_oeis_a280580
