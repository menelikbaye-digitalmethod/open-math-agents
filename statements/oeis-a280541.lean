import Mathlib

/-!
# OEIS A280541: asymptotics of the coefficients of Product (1 + x^(i*j))^(i*j)

Source: https://oeis.org/A280541
Credit: @max-otc

Claim (Kotesovec's conjecture): log(a(n)) ~ 3 * Zeta(3)^(1/3) * log(n)^(1/3) * n^(2/3) / 2^(4/3) as n → ∞.
Conventions: offset 0. a(n) is the coefficient of x^n in the product over i, j ≥ 1 of (1 + x^(i*j))^(i*j).
The product is truncated to i, j ≤ n, which does not change the coefficient of x^n.
Zeta(3) is taken as the real part of riemannZeta 3. The equivalence is Asymptotics.IsEquivalent at atTop.
-/

namespace OMA.S_oeis_a280541

/-- `a n` is the coefficient of `x^n` in `∏_{i,j ≥ 1} (1 + x^(i*j))^(i*j)`,
computed with the factors truncated to `i, j ≤ n` (exact for coefficient `n`). -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n,
      (1 + (PowerSeries.X : PowerSeries ℕ) ^ (i * j)) ^ (i * j))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => 3 * (riemannZeta 3).re ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) ^ ((1 : ℝ) / 3)
        * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((4 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a280541
