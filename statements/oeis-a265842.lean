import Mathlib

/-!
# OEIS A265842: Expansion of Product_{k>=1} (1 + k^5*x^k)

Source: https://oeis.org/A265842
Credit: @max-otc

Claim (Kotesovec's conjecture): log(a(n)) ~ 5*sqrt(n/2) * (log(2*n) - 2) as n tends to infinity.
Conventions: offset 0. a(n) is the coefficient of x^n in the product, written as the sum over sets S of distinct positive integers with sum n of the product of k^5 over k in S. The real-valued functions use the natural cast of n.
-/

namespace OMA.S_oeis_a265842

/-- a n is the coefficient of x^n in Product_{k>=1} (1 + k^5 x^k): the sum over subsets S of {1..n} with sum n of the product of k^5 over S. -/
def a (n : ℕ) : ℕ :=
  ∑ S ∈ ((Finset.Icc 1 n).powerset.filter (fun S => ∑ k ∈ S, k = n)), ∏ k ∈ S, k ^ 5

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log (a n : ℝ))
    (fun n : ℕ => 5 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)) := by
  sorry

end OMA.S_oeis_a265842
