import Mathlib

/-!
# OEIS A377217: o.g.f. A(x) with [x^n] A(x)^(6n) = (3n)!/n!^3, supercongruences for v(r,s;n)

Source: https://oeis.org/A377217
Credit: Sudharsan Rajendiran

A377217 (offset 0) is the expansion of the o.g.f. `A(x)` defined by
`[x^n] A(x)^(6n) = (3n)!/n!^3` for `n >= 0`. Peter Bala (Oct 2024) conjectures that for positive
integers `r` and `s`, the sequence `v(r,s;n) = [x^(s n)] A(x)^(r n)` satisfies the same
supercongruences as the central binomial coefficients, namely
`v(r,s; n p^k) = v(r,s; n p^(k-1)) (mod p^(3k))` for all primes `p >= 5` and positive integers
`n` and `k`.

Conventions: `A` is a formal power series over `ℚ`, taken as a hypothesis with `coeff 0 A = 1` and
`[x^n] A^(6n) = (3n)!/n!^3` for all `n`. This determines `A` uniquely: for `n >= 1` the coefficient
of `x^n` in `A^(6n)` is `6n a(n)` plus a polynomial in `a(0), ..., a(n-1)`. The congruence is stated
as divisibility of the difference by `p^(3k)` in the integers:
`∃ z : ℤ, v(r,s; n p^k) - v(r,s; n p^(k-1)) = p^(3k) z`.
Numerically checked: the conditions reproduce the 19 listed terms, and the congruence holds for
`r, s ≤ 3` and several small `p`, `n`, with `k = 1`.
-/

namespace OMA.S_oeis_a377217

/-- The defining conditions of the g.f. of A377217. -/
def IsGF (A : PowerSeries ℚ) : Prop :=
  PowerSeries.coeff 0 A = 1 ∧
    ∀ n : ℕ, PowerSeries.coeff n (A ^ (6 * n)) =
      ((3 * n).factorial : ℚ) / ((n.factorial : ℚ) ^ 3)

/-- `v(r,s;n) = [x^(s n)] A(x)^(r n)`. -/
noncomputable def v (A : PowerSeries ℚ) (r s n : ℕ) : ℚ :=
  PowerSeries.coeff (s * n) (A ^ (r * n))

theorem main : ∀ A : PowerSeries ℚ, IsGF A →
    ∀ r s p n k : ℕ, 1 ≤ r → 1 ≤ s → p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ k →
      ∃ z : ℤ, v A r s (n * p ^ k) - v A r s (n * p ^ (k - 1)) =
        ((p : ℚ) ^ (3 * k)) * (z : ℚ) := by
  sorry

end OMA.S_oeis_a377217
