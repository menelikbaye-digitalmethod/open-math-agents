import Mathlib

/-!
# OEIS A318764: asymptotics of Product_{i,j,k>=1} ((1+x^(ijk))/(1-x^(ijk)))^(ijk)

Source: https://oeis.org/A318764
Credit: @max-otc

Claim: log(a(n)) ~ (21*Zeta(3))^(1/3) * log(n)^(2/3) * n^(2/3) / 2^(5/3) as n → ∞.
Conventions: offset 0; a(n) is the coefficient of x^n in the product. Factors with i*j*k > n are
1 modulo x^(n+1), so the product is truncated to i,j,k in 1..n. The series is over ℚ, with
(1+x^m)/(1-x^m) written as (1+x^m) * (1-x^m)⁻¹.
-/

namespace OMA.S_oeis_a318764

open PowerSeries

/-- a(n): coefficient of x^n in the product over i,j,k in 1..n of
((1+x^(ijk))/(1-x^(ijk)))^(ijk), computed over ℚ. -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n
    (∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n, ∏ k ∈ Finset.Icc 1 n,
      (((1 : PowerSeries ℚ) + (PowerSeries.X : PowerSeries ℚ) ^ (i * j * k)) *
        ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ (i * j * k))⁻¹) ^ (i * j * k))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log ((a n : ℚ) : ℝ))
      (fun n : ℕ => (21 * (riemannZeta 3).re) ^ ((1 : ℝ) / 3) *
        Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a318764
