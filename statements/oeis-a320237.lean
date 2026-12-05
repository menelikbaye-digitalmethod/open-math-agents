import Mathlib

/-!
# OEIS A320237: G.f. Product_{k,j>=1} ((1+x^(k*j))/(1-x^(k*j)))^2

Source: https://oeis.org/A320237

Credit: @max-otc

Claim: log(a(n)) ~ Pi * sqrt(n * log n) as n tends to infinity.
Conventions: offset 0. Grouping the factors by m = k*j gives multiplicity d(m), the number of divisors of m.
Only m ≤ n affects the coefficient of x^n, so the product is truncated to m in 1..n.
The coefficient is taken in power series over ℚ, where 1 - x^m is invertible, and cast to ℝ for the logarithm.
-/

namespace OMA.S_oeis_a320237

open PowerSeries

/-- The coefficient of x^n in the product over m = 1..n of ((1+x^m)/(1-x^m))^(2*d(m)). -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n
    (∏ m ∈ Finset.Icc 1 n,
      (((1 + (PowerSeries.X : PowerSeries ℚ) ^ m) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹)
        ^ (2 * (Nat.divisors m).card)))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log ((a n : ℚ) : ℝ))
      (fun n : ℕ => Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  sorry

end OMA.S_oeis_a320237
