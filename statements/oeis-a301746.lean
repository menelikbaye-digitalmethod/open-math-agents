import Mathlib

/-!
# OEIS A301746: expansion of Product_{k>=1} (1 + x^k)^(sigma_0(k)^2)

Source: https://oeis.org/A301746
Credit: @max-otc

Claim (Kotesovec's conjecture): log(a(n)) ~ sqrt(n) * log(n)^(3/2) / (2*sqrt(6)) as n tends to infinity.
Conventions: offset 0. a(n) is the coefficient of x^n in the product over k = 1..n of (1+x^k)^(sigma_0(k)^2).
Factors with k > n do not affect the coefficient of x^n, so truncating at n is exact.
The asymptotic claim is stated as IsEquivalent of real-valued functions.
-/

namespace OMA.S_oeis_a301746

/-- a(n) = coefficient of x^n in the product of (1+x^k)^(d(k)^2) over k from 1 to n. -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ k ∈ Finset.Icc 1 n,
      (1 + (PowerSeries.X : PowerSeries ℕ) ^ k) ^ ((Nat.divisors k).card ^ 2))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log (a n : ℝ))
      (fun n : ℕ => Real.sqrt n * (Real.log n) ^ ((3 : ℝ) / 2) / (2 * Real.sqrt 6)) := by
  sorry

end OMA.S_oeis_a301746
