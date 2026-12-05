import Mathlib

/-!
# OEIS A354124: g.f. with 1 = Sum_{n>=0} x^n (1 + x^n A(x))^n / (1 + x^(n+1) A(x))^(n+1)

Source: https://oeis.org/A354124
Credit: Sudharsan Rajendiran

A354124 is the coefficient sequence of the power series `A(x)` satisfying
`1 = Sum_{n>=0} x^n (1 + x^n A(x))^n / (1 + x^(n+1) A(x))^(n+1)`. Paul D. Hanna (May 2022)
conjectures that the signs follow a cycle of period 14: `sign(a(7n+k)) = (-1)^n` for `k = 1..7`
and `n > 1`.

Conventions: we work in `PowerSeries ℚ`. The `n`-th summand is divisible by `x^n`, so the
identity says exactly that, for every `m`, the coefficient of `x^m` in the finite sum over
`n ≤ m` is `1` for `m = 0` and `0` otherwise; this determines `A` uniquely (the coefficient of
`x^(m+1)` fixes `a(m)`), and its coefficients reproduce the listed terms (checked numerically).
The sign claim `sign(a(7n+k)) = (-1)^n` is written `0 < (-1)^n a(7n+k)`.
-/

namespace OMA.S_oeis_a354124

open PowerSeries in
/-- `A` satisfies the defining functional equation of A354124. -/
def IsGF (A : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, PowerSeries.coeff m
      (∑ n ∈ Finset.range (m + 1),
        X ^ n * (1 + X ^ n * A) ^ n * ((1 + X ^ (n + 1) * A) ^ (n + 1))⁻¹) =
    if m = 0 then 1 else 0

theorem main : ∀ A : PowerSeries ℚ, IsGF A →
    ∀ n : ℕ, 1 < n → ∀ k : ℕ, 1 ≤ k → k ≤ 7 →
      0 < (-1 : ℚ) ^ n * PowerSeries.coeff (7 * n + k) A := by
  sorry

end OMA.S_oeis_a354124
