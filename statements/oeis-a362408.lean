import Mathlib

/-!
# OEIS A362408: a(n) = [x^n] (F(x)/F(-x))^n with F(x) = (1 + x)(1 + x^3)

Source: https://oeis.org/A362408
Credit: Sudharsan Rajendiran

A362408(n) (offset 0) is the coefficient of `x^n` in `(F(x)/F(-x))^n` where
`F(x) = (1 + x)(1 + x^3)`. Peter Bala conjectures (Apr 2023): 1) the supercongruence
`a(p) ≡ 2 (mod p^3)` holds for all primes `p ≥ 5`; 2) for `n ≥ 2`, the supercongruence
`a(n p) ≡ a(n) (mod p^2)` holds for all primes `p ≥ 5`. (The entry's more general conjecture for
arbitrary products of cyclotomic polynomials, with finitely many unspecified exceptions, is not
stated.)

Conventions: the series is computed in `ℚ⟦X⟧`, with `F(-x) = (1 - X)(1 - X^3)` inverted in the
power series ring (constant coefficient 1). Since `F(-x)` has constant term 1 and integer
coefficients, all `a(n)` are integers, so congruences are stated as `u - v = p^e * z` for some
integer `z`. Checked numerically: the data, and both congruences for all `p, n` with `n p < 130`.
-/

namespace OMA.S_oeis_a362408

open PowerSeries

/-- `F(x) / F(-x) = (1 + x)(1 + x^3) / ((1 - x)(1 - x^3))` in `ℚ⟦X⟧`. -/
noncomputable def ratio : PowerSeries ℚ :=
  (1 + X) * (1 + X ^ 3) * ((1 - X) * (1 - X ^ 3))⁻¹

/-- A362408(n) = `[x^n] (F(x)/F(-x))^n`. -/
noncomputable def a (n : ℕ) : ℚ := coeff n (ratio ^ n)

theorem main :
    (∀ p : ℕ, p.Prime → 5 ≤ p → ∃ z : ℤ, a p - 2 = (p : ℚ) ^ 3 * z) ∧
    (∀ n p : ℕ, 2 ≤ n → p.Prime → 5 ≤ p → ∃ z : ℤ, a (n * p) - a n = (p : ℚ) ^ 2 * z) := by
  sorry

end OMA.S_oeis_a362408
