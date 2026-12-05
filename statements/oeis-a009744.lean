import Mathlib

/-!
# A009744: Bala's o.g.f. for the even part of tan(x)*sin(x)

Source: https://oeis.org/A009744 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

`a(n) = (2n)! * [x^(2n)] tan(x)*sin(x)`, offset `0`: `0, 2, 4, 62, 1384, 50522, ...`.
We write `tan(x) = sin(x) / cos(x)` with Mathlib's formal power series `PowerSeries.sin` and
`PowerSeries.cos` over `ℚ`.

Conjecture (Peter Bala, Mar 03 2015): the o.g.f. of `a` is
`Sum_{n >= 0} 4*x/2^n * Sum_{k = 0..n} (-1)^k*(k+1)*binomial(n,k) /
  ((1 + x*(2*k+1)^2) * (1 + x*(2*k+3)^2))`.
Each summand is a formal power series, but the outer sum does not converge `x`-adically, so we
read it coefficientwise: the `x^m` coefficient of the partial sum over `n ≤ N` equals `a(m)` for
every `N ≥ 2m`. In particular the partial sums' coefficients stabilise, and the limit is `a(m)`.
-/

namespace OMA.S_oeis_a009744

open PowerSeries Nat

/-- `a(n) = (2n)! * [x^(2n)] tan(x) sin(x)`. -/
noncomputable def a (n : ℕ) : ℚ :=
  ((2 * n) ! : ℚ) * coeff (2 * n) (sin ℚ * (cos ℚ)⁻¹ * sin ℚ)

/-- The `n`-th summand of Bala's series. -/
noncomputable def term (n : ℕ) : PowerSeries ℚ :=
  C (4 / 2 ^ n : ℚ) * X * ∑ k ∈ Finset.range (n + 1),
    C ((-1) ^ k * (k + 1) * (n.choose k) : ℚ) *
      ((1 + C (((2 * k + 1) ^ 2 : ℕ) : ℚ) * X) * (1 + C (((2 * k + 3) ^ 2 : ℕ) : ℚ) * X))⁻¹

theorem main : ∀ m N : ℕ, 2 * m ≤ N →
    coeff m (∑ n ∈ Finset.range (N + 1), term n) = a m := by
  sorry

end OMA.S_oeis_a009744
