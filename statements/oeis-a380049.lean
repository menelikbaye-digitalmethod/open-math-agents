import Mathlib

/-!
# OEIS A380049: partial sums of A072203, asymptotic average

Source: https://oeis.org/A380049
Credit: @max-otc

Claim: a(n) = Sum_{k=1..n} A072203(k), where A072203(k) is (number of oddly factored j ≤ k) - (number of evenly factored j ≤ k). It is conjectured that a(n) ~ 2*n^(3/2)/(-3*zeta(1/2)).
Conventions: offset 1. 'Oddly/evenly factored' means Omega(j) (prime factors with multiplicity) is odd/even, counted over 2 ≤ j ≤ k (1 is excluded, which matches the data A072203(1)=0, A072203(2)=1, A072203(4)=1).
'Average value' is read as the asymptotic equivalence a(n) ~ 2*n^(3/2)/(-3*zeta(1/2)) as n tends to infinity.
Not stated here: any error term or other reading of 'average value'.
-/

namespace OMA.S_oeis_a380049

/-- A072203(k): number of j in [2,k] with Omega(j) odd minus number with Omega(j) even. -/
def A072203 (k : ℕ) : ℤ :=
  (((Finset.Icc 2 k).filter (fun j => Odd (ArithmeticFunction.cardFactors j))).card : ℤ)
  - (((Finset.Icc 2 k).filter (fun j => Even (ArithmeticFunction.cardFactors j))).card : ℤ)

/-- A380049(n) = sum of A072203(k) for k = 1..n. -/
def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Icc 1 n, A072203 k

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 2 * (n : ℝ) ^ ((3 : ℝ) / 2) / (-3 * (riemannZeta (1 / 2)).re)) := by
  sorry

end OMA.S_oeis_a380049
