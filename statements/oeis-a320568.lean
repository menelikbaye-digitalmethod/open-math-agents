import Mathlib

/-!
# OEIS A320568: asymptotics of the inverse binomial transform of sigma

Source: https://oeis.org/A320568 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = Sum_{k=1..n} (-1)^(n-k)*binomial(n,k)*sigma(k) (offset 1).

Conjecture (Vaclav Kotesovec, Oct 16 2018): a(n) ~ (-1)^n * Pi^2/48 * n * 2^n.

Formalization notes:
* sigma(k) is the sum of the divisors of k, `ArithmeticFunction.sigma 1 k`.
* `~` is `Asymptotics.IsEquivalent` as n → ∞ (the ratio tends to 1). The value
  at n = 0 (an empty sum) does not affect it.
-/

namespace OMA.S_oeis_a320568

open ArithmeticFunction Filter Asymptotics

/-- A320568(n) = Sum_{k=1..n} (-1)^(n-k) * binomial(n,k) * sigma(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (-1) ^ (n - k) * (n.choose k : ℤ) * (sigma 1 k : ℤ)

/-- Kotesovec's conjecture: a(n) ~ (-1)^n * π^2/48 * n * 2^n. -/
theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (-1) ^ n * Real.pi ^ 2 / 48 * n * 2 ^ n) := by
  sorry

end OMA.S_oeis_a320568
