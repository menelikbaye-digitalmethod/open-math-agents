import Mathlib

/-!
# OEIS A134972: 2/phi as a series in exp(-k*Pi) with A225701 coefficients

Source: https://oeis.org/A134972

Credit: @max-otc

Claim (Simon Plouffe's conjecture): 2/phi = Sum_{k>=0} A225701(k) / exp(k*Pi), where phi is the golden ratio.
A225701(k) is the coefficient of q^k in chi(q)^5 / chi(q^5), with chi(q) = Prod_{n>=1} (1 + q^(2n-1)).
Conventions: the coefficient of q^k is computed in PowerSeries over ℚ from the product truncated to the first k+1 factors, which is exact because higher factors are 1 + O(q^(2k+1)). The series is stated as HasSum, i.e. convergence is part of the claim.
-/

namespace OMA.S_oeis_a134972

open PowerSeries

/-- A225701(k): coefficient of q^k in chi(q)^5 / chi(q^5), using the product truncated to k+1 factors. -/
noncomputable def a (k : ℕ) : ℚ :=
  PowerSeries.coeff (R := ℚ) k
    ((∏ n ∈ Finset.range (k + 1), (1 + (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 1))) ^ 5 *
      (∏ n ∈ Finset.range (k + 1), (1 + (PowerSeries.X : PowerSeries ℚ) ^ (5 * (2 * n + 1))))⁻¹)

theorem main : HasSum (fun k : ℕ => ((a k : ℚ) : ℝ) * Real.exp (-((k : ℝ) * Real.pi)))
    (2 / Real.goldenRatio) := by
  sorry

end OMA.S_oeis_a134972
