import Mathlib

/-!
# OEIS A265840: Expansion of Product_{k>=1} (1 + k^3*x^k)

Source: https://oeis.org/A265840
Credit: @max-otc

Claim (Kotesovec's conjecture): log(a(n)) ~ 3*sqrt(n/2) * (log(2*n) - 2) as n tends to infinity.
Conventions: offset 0, a(0) = 1. a(n) is the sum, over sets of distinct positive integers with sum n, of the product of the cubes of the parts.
-/

namespace OMA.S_oeis_a265840

/-- a n is the coefficient of x^n in Product_{k>=1} (1 + k^3 x^k), computed as a sum over subsets of {1..n} with sum n of the product of k^3. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun s => s.sum id = n)).sum
    (fun s => s.prod (fun k => k ^ 3))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => 3 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)) := by
  sorry

end OMA.S_oeis_a265840
