import Mathlib

/-!
# OEIS A265841: Expansion of Product_{k>=1} (1 + k^4*x^k)

Source: https://oeis.org/A265841
Credit: @max-otc

Conjecture (Vaclav Kotesovec): log(a(n)) ~ 4*sqrt(n/2) * (log(2*n) - 2) as n tends to infinity.
Conventions: offset 0. a n is the coefficient of x^n in the product, computed as the sum over
sets S of distinct parts in {1..n} with sum n of the product of k^4 over k in S.
The asymptotic is stated as Asymptotics.IsEquivalent at atTop on real-valued functions of n.
-/

namespace OMA.S_oeis_a265841

/-- a(n) = coefficient of x^n in Product_{k>=1} (1 + k^4 x^k): sum over subsets S of {1..n}
with sum n of the product of k^4 over k in S. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powerset.filter (fun S : Finset ℕ => S.sum id = n)).sum
    (fun S : Finset ℕ => S.prod (fun k : ℕ => k ^ 4)))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => 4 * Real.sqrt ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ)) - 2)) := by
  sorry

end OMA.S_oeis_a265841
