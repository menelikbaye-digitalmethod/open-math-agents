import Mathlib

/-!
# OEIS A320235: G.f. Product_{k>=1, j>=1} (1 + x^(k*j))^2

Source: https://oeis.org/A320235
Credit: @max-otc

Claim: log(a(n)) ~ Pi*sqrt(n*log(n)/3) as n tends to infinity.
Conventions: offset 0. Since the number of pairs (k,j) with k*j = m is the divisor count d(m),
the g.f. equals Product_{m>=1} (1+x^m)^(2 d(m)). Only m <= n affects the coefficient of x^n,
so a(n) is the coefficient of x^n in the finite product over m in 1..n.
-/

namespace OMA.S_oeis_a320235

open Polynomial

/-- A320235: coefficient of x^n in the product over m from 1 to n of (1+x^m)^(2 d(m)). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((∏ m ∈ Finset.Icc 1 n, (1 + (X : Polynomial ℕ) ^ m) ^ (2 * (Nat.divisors m).card)).coeff n)

theorem main : Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log (a n : ℝ))
    (fun n : ℕ => Real.pi * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a320235
