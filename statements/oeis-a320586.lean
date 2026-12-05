import Mathlib

/-!
# OEIS A320586: asymptotic conjecture

Source: https://oeis.org/A320586

Credit: @max-otc

Conjecture (Vaclav Kotesovec, Jun 26 2019): a(n) ~ c * 2^n * n, where c = Pi^2/24.
Conventions: offset 1; a(n) = Sum_{k=1..n} binomial(n,k)*A000593(k), the binomial transform of A000593
(sum of odd divisors), which is the OEIS formula for the expansion of (1/(1-x)) * Sum_{k>=1} k*x^k/(x^k+(1-x)^k).
The asymptotic statement is as n tends to infinity, using IsEquivalent.
-/

namespace OMA.S_oeis_a320586

/-- A000593: sum of the odd divisors of k. -/
def oddDivSum (k : ℕ) : ℕ := ∑ d ∈ (Nat.divisors k).filter Odd, d

/-- A320586: a(n) = Sum_{k=1..n} binomial(n,k) * A000593(k), for n ≥ 1. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.choose n k * oddDivSum k

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => Real.pi ^ 2 / 24 * 2 ^ n * (n : ℝ)) := by
  sorry

end OMA.S_oeis_a320586
